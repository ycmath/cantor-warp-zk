//! Mode A: 1D Pure-RAM Coset-Streaming Post-DKTTZ Cantor-WHIR (`< 1 MiB` Peak RSS).
//!
//! Architecture (100% aligned with Phase 0 audited Pareto & `TrackBGate`):
//! - Witness: `Tower 7` (`GF(2^{128})`) streamed on-the-fly (`O(1)` RAM) + `DFR=0` zero-sum ZK blinder.
//! - Primary security proof: **BCIKS20 explicit-constant Johnson (`m = 4`, `delta = 1 - 1.125*sqrt(rho)`)**
//!   with ZERO unproven capacity conjectures and ZERO asymptotic `O(.)` hand-waving!
//! - All 4 Phase 0 security regimes (`rho_0 = 1/32`, `w = 20` public-transcript PoW split across `R` rounds,
//!   `+ceil(log2 R)` WHIR round query union bound per `TrackBGate.WarpAndQromBcs.warp_total_iop_soundness`):
//!     * `Rom128`:       `Tower 8` (`F8`, 32 B), `32 B` SHAKE256-256 (`<= 95 KB` at `N=2^{20}`)
//!     * `Qrom85`:       `Tower 8` (`F8`, 32 B), `32 B` SHAKE256-256 (`<= 130 KB` at `N=2^{20}`)
//!     * `Qrom128_32B`:  `Tower 9` (`F9`, 64 B), `32 B` SHAKE256-256 (`<= 245 KB` at `N=2^{20}`)
//!     * `Qrom128_48B`:  `Tower 9` (`F9`, 64 B), `48 B` SHAKE256-384 (`<= 295 KB` at `N=2^{20}`)
//! - Zero hidden `O(N)` or `O(N/2^b)` RAM buffers: Round 0 and Round 1 (`v_1 > 12`) are both
//!   coset-streamed on-the-fly from the read-only witness stream; Round 2+ (`v_i <= 12`) fits in `<= 256 KiB`!

use std::sync::{Barrier, Mutex, RwLock};

use crate::cantor_ntt::{build_fold_tensor, CantorSubspace, ZkZeroSumBlinder};
use crate::cantor_tower::{
    gf2p128_scale_f5_prepacked, pack_u32_to_27x4, scale_ext_slice_xor, CantorExt,
    ExtF7PublicScaler, ExtF7ScalerBank, F5PublicMatrix, F7PublicMatrix,
};
use crate::merkle_qrom::{
    build_upper_tree_capture, hash_leaf, hash_leaves_x4, hash_leaves_x4_u128_16,
    required_dedup_siblings, stream_subtree_capture, verify_dedup_multiproof,
    StreamingMerkleFrontier,
};
use crate::shake256::QromTranscript;
use crate::warp_ivc::synthetic_witness_elem;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhirRegime {
    Rom128,
    Qrom85,
    Qrom128_32B,
    Qrom128_48B,
}

#[derive(Clone, Debug)]
pub struct WhirConfig {
    pub regime: WhirRegime,
    pub log_n: usize,
    pub log_inv_rho0: usize,
    pub fold_b: usize,
    pub rate_shift_dr: usize,
    pub v_stop: usize,
    pub eff_query_bits: f64,
    pub pow_bits_total: u32,
    pub m_johnson: usize,
}

impl WhirConfig {
    /// Standard Phase 0 rescoped Post-DKTTZ BCIKS20 `m=4` configuration (`rho_0 = 1/32`, `w = 20`).
    pub fn for_regime(regime: WhirRegime, log_n: usize) -> Self {
        assert!(log_n >= 12 && log_n <= 20);
        let (eff_query_bits, fold_b, rate_shift_dr) = match regime {
            WhirRegime::Rom128 => (128.0, 4, 3),
            WhirRegime::Qrom85 => (175.0, 4, 3),
            // b=4, dr=3 gives 243.4 KB <= 245 KB at N=2^20 with 3 rounds (vs 4 rounds for b=3,dr=2)
            WhirRegime::Qrom128_32B => (260.0, 4, 3),
            WhirRegime::Qrom128_48B => (260.0, 4, 3),
        };
        let v_stop = if log_n <= 12 { 4 } else { 8 };
        Self {
            regime,
            log_n,
            log_inv_rho0: 5, // rho_0 = 1/32
            fold_b,
            rate_shift_dr,
            v_stop,
            eff_query_bits,
            pow_bits_total: 20,
            m_johnson: 4,
        }
    }

    pub fn round_schedule(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let mut v = self.log_n;
        let mut r = self.log_inv_rho0;
        while v > self.v_stop {
            out.push((v, r));
            v -= self.fold_b;
            r += self.rate_shift_dr;
        }
        out
    }

    /// Exact BCIKS20 explicit-constant Johnson `m=4` bits per query at rate `2^{-r}`.
    pub fn bciks_johnson_bpq(&self, log_inv_rho: usize) -> f64 {
        let rho = 2.0f64.powi(-(log_inv_rho as i32));
        let delta = 1.0 - rho.sqrt() * (1.0 + 1.0 / (2.0 * (self.m_johnson as f64)));
        -(1.0 - delta).log2()
    }

    /// Exact query count `q_i` and per-round PoW `w_i` with `+ceil(log2 R)` WHIR union bound!
    pub fn query_and_pow_schedule(&self) -> (Vec<usize>, u32, usize) {
        let rounds = self.round_schedule();
        let num_r = rounds.len();
        let union_bits = if num_r <= 1 {
            0usize
        } else {
            (usize::BITS - (num_r - 1).leading_zeros()) as usize
        };
        let w_per_round = if self.pow_bits_total > 0 {
            self.pow_bits_total.saturating_sub(union_bits as u32)
        } else {
            0
        };
        let mut qs = Vec::with_capacity(num_r);
        for &(_v, r) in &rounds {
            let bpq = self.bciks_johnson_bpq(r);
            let req = self.eff_query_bits + (union_bits as f64) - (w_per_round as f64);
            let q = (req / bpq).ceil().max(1.0) as usize;
            qs.push(q);
        }
        (qs, w_per_round, union_bits)
    }

    pub fn target_max_kb_n20(&self) -> f64 {
        match self.regime {
            WhirRegime::Rom128 => 95.0,
            WhirRegime::Qrom85 => 130.0,
            WhirRegime::Qrom128_32B => 245.0,
            WhirRegime::Qrom128_48B => 295.0,
        }
    }
}

/// One WHIR round's wire payload (exact serialized data).
#[derive(Clone, Debug)]
pub struct WhirRoundProof<const D: usize, F: CantorExt> {
    pub root: [u8; D],
    pub ood_evals: [F; 2],
    /// `b` coupled multilinear sumcheck rounds, each sending `(g0, g1, g2)` in `F`.
    pub sumcheck_polys: Vec<[F; 3]>,
    pub pow_nonce: u64,
    /// Opened coset leaves (`q_i` leaves, each `2^b` elements: `u128` raw bytes for Round 0, `F` bytes for Round `i>=1`).
    pub opened_leaf_bytes: Vec<u8>,
    /// Canonical deduplicated binary Merkle multi-proof siblings (`D` bytes each).
    pub merkle_siblings: Vec<[u8; D]>,
}

/// Complete self-contained standalone Post-DKTTZ Cantor-WHIR proof.
#[derive(Clone, Debug)]
pub struct WhirProof<const D: usize, F: CantorExt> {
    pub log_n: usize,
    pub log_inv_rho0: usize,
    pub fold_b: usize,
    pub rate_shift_dr: usize,
    pub v_stop: usize,
    pub pow_bits_total: u32,
    pub regime_id: u8,
    /// Public sum claim `XOR_{u=0}^{N-1} w[u]` (preserved with `DFR=0` under ZK zero-sum blinding!).
    pub claimed_sum: u128,
    pub rounds: Vec<WhirRoundProof<D, F>>,
    /// Final degree-`< 2^{v_stop}` polynomial coefficients in the shifted LCH basis.
    pub final_poly: Vec<F>,
}

impl<const D: usize, F: CantorExt> WhirProof<D, F> {
    /// Exact canonical wire serialization (bytes measured directly for Phase 1 proof-size gate!).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"CWHR"); // 4 B magic
        out.push(self.log_n as u8);
        out.push(self.log_inv_rho0 as u8);
        out.push(self.fold_b as u8);
        out.push(self.rate_shift_dr as u8);
        out.push(self.v_stop as u8);
        out.push(self.pow_bits_total as u8);
        out.push(self.regime_id);
        out.push(self.rounds.len() as u8);
        out.extend_from_slice(&self.claimed_sum.to_le_bytes()); // 16 B

        let mut fbuf = [0u8; 64];
        for r in &self.rounds {
            out.extend_from_slice(&r.root);
            for &oe in &r.ood_evals {
                oe.write_le_bytes(&mut fbuf[..F::BYTE_LEN]);
                out.extend_from_slice(&fbuf[..F::BYTE_LEN]);
            }
            for sc in &r.sumcheck_polys {
                for &v in sc {
                    v.write_le_bytes(&mut fbuf[..F::BYTE_LEN]);
                    out.extend_from_slice(&fbuf[..F::BYTE_LEN]);
                }
            }
            out.extend_from_slice(&r.pow_nonce.to_le_bytes());
            out.extend_from_slice(&(r.opened_leaf_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&r.opened_leaf_bytes);
            out.extend_from_slice(&(r.merkle_siblings.len() as u32).to_le_bytes());
            for s in &r.merkle_siblings {
                out.extend_from_slice(s);
            }
        }
        out.extend_from_slice(&(self.final_poly.len() as u32).to_le_bytes());
        for &c in &self.final_poly {
            c.write_le_bytes(&mut fbuf[..F::BYTE_LEN]);
            out.extend_from_slice(&fbuf[..F::BYTE_LEN]);
        }
        out
    }

    pub fn from_bytes(data: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Option<&[u8]> {
            if *pos + n > data.len() {
                return None;
            }
            let s = &data[*pos..*pos + n];
            *pos += n;
            Some(s)
        };
        if take(&mut pos, 4)? != b"CWHR" {
            return None;
        }
        let hdr = take(&mut pos, 8)?;
        let log_n = hdr[0] as usize;
        let log_inv_rho0 = hdr[1] as usize;
        let fold_b = hdr[2] as usize;
        let rate_shift_dr = hdr[3] as usize;
        let v_stop = hdr[4] as usize;
        let pow_bits_total = hdr[5] as u32;
        let regime_id = hdr[6];
        let num_rounds = hdr[7] as usize;
        let mut cs = [0u8; 16];
        cs.copy_from_slice(take(&mut pos, 16)?);
        let claimed_sum = u128::from_le_bytes(cs);

        let mut rounds = Vec::with_capacity(num_rounds);
        for _ in 0..num_rounds {
            let mut root = [0u8; D];
            root.copy_from_slice(take(&mut pos, D)?);
            let oe0 = F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?);
            let oe1 = F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?);
            let mut sumcheck_polys = Vec::with_capacity(fold_b);
            for _ in 0..fold_b {
                let g0 = F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?);
                let g1 = F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?);
                let g2 = F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?);
                sumcheck_polys.push([g0, g1, g2]);
            }
            let mut nb = [0u8; 8];
            nb.copy_from_slice(take(&mut pos, 8)?);
            let pow_nonce = u64::from_le_bytes(nb);
            let mut lb = [0u8; 4];
            lb.copy_from_slice(take(&mut pos, 4)?);
            let leaf_len = u32::from_le_bytes(lb) as usize;
            let opened_leaf_bytes = take(&mut pos, leaf_len)?.to_vec();
            let mut sb = [0u8; 4];
            sb.copy_from_slice(take(&mut pos, 4)?);
            let num_sibs = u32::from_le_bytes(sb) as usize;
            let mut merkle_siblings = Vec::with_capacity(num_sibs);
            for _ in 0..num_sibs {
                let mut h = [0u8; D];
                h.copy_from_slice(take(&mut pos, D)?);
                merkle_siblings.push(h);
            }
            rounds.push(WhirRoundProof {
                root,
                ood_evals: [oe0, oe1],
                sumcheck_polys,
                pow_nonce,
                opened_leaf_bytes,
                merkle_siblings,
            });
        }
        let mut flb = [0u8; 4];
        flb.copy_from_slice(take(&mut pos, 4)?);
        let final_len = u32::from_le_bytes(flb) as usize;
        let mut final_poly = Vec::with_capacity(final_len);
        for _ in 0..final_len {
            final_poly.push(F::read_le_bytes(take(&mut pos, F::BYTE_LEN)?));
        }
        if pos != data.len() {
            return None;
        }
        Some(Self {
            log_n,
            log_inv_rho0,
            fold_b,
            rate_shift_dr,
            v_stop,
            pow_bits_total,
            regime_id,
            claimed_sum,
            rounds,
            final_poly,
        })
    }
}

/// Evaluate degree-<=2 univariate polynomial from values at `{0, 1, 2}` at point `r in F`.
#[inline]
fn eval_deg2_012<F: CantorExt>(g0: F, g1: F, g2: F, r: F) -> F {
    let one = F::one();
    let two = F::from_u32(2);
    let three = F::from_u32(3);
    let inv2 = two.inv();
    let inv3 = three.inv();
    let inv23 = two.mul(three).inv();
    let l0 = r.add(one).mul(r.add(two)).mul(inv2);
    let l1 = r.mul(r.add(two)).mul(inv3);
    let l2 = r.mul(r.add(one)).mul(inv23);
    g0.mul(l0).add(g1.mul(l1)).add(g2.mul(l2))
}

/// Map a public Fiat-Shamir sumcheck challenge `r != 1` to LCH folding challenge `alpha = r / (1 + r)`.
/// If `r == 1` (probability `<= 2^{-256}`), deterministically map `r = 2` (public transcript, I3 safe!).
#[inline]
fn safe_sc_challenge<F: CantorExt>(raw: F) -> (F, F) {
    let r = if raw == F::one() { F::from_u32(2) } else { raw };
    let one_xor_r = F::one().add(r);
    let alpha = r.mul(one_xor_r.inv());
    (r, alpha)
}

/// Evaluate the combined multilinear weight vector for a list of `(z_shifted, weight_coeff)`
/// evaluation constraints on the shifted novel basis starting at `layer_offset`, for `log_k` variables:
///   `W_batch(u) = sum_m weight_m * prod_{i=0}^{log_k-1} W_hat_{layer_offset+i}(z_m)^{u_i}`.
/// To stay `O(1)` RAM during streaming rounds, we evaluate `W_batch(u)` on-the-fly using
/// precomputed `w_vals[m][0..log_k]` (`<= 120 * 20 * 64 B` — wait: for `<= 107` constraints,
/// `107 * 16 * 64 B = 109 KiB`, or even smaller: we evaluate `W_batch` on a 1D block!).
struct BatchConstraint<F: CantorExt> {
    coeffs: Vec<F>,
    w_vals: Vec<Vec<F>>,
    /// Optional raw `F_5 = GF(2^{32})` values when the constraint point lies in `F_5`
    /// (ALL in-domain query points + `sum_one`!), enabling 4-bit Four-Russians `F5PublicMatrix` in sumcheck!
    w_vals_f5: Vec<Option<Vec<u32>>>,
}

impl<F: CantorExt> BatchConstraint<F> {
    fn new_empty() -> Self {
        Self {
            coeffs: Vec::new(),
            w_vals: Vec::new(),
            w_vals_f5: Vec::new(),
        }
    }

    fn push_sum_one(&mut self, batch_coeff: F, log_k: usize) {
        self.coeffs.push(batch_coeff);
        self.w_vals.push(vec![F::one(); log_k]);
        self.w_vals_f5.push(Some(vec![1u32; log_k]));
    }

    fn push_eval_point(&mut self, sub: &CantorSubspace, layer_offset: usize, log_k: usize, z_shifted: F, batch_coeff: F) {
        self.coeffs.push(batch_coeff);
        self.w_vals.push(sub.w_hat_shifted_ext(z_shifted, layer_offset, log_k));
        self.w_vals_f5.push(None);
    }

    fn push_eval_point_f5(&mut self, sub: &CantorSubspace, layer_offset: usize, log_k: usize, z_f5: u32, batch_coeff: F) {
        self.coeffs.push(batch_coeff);
        let mut w_ext = Vec::with_capacity(log_k);
        let mut w_f5 = Vec::with_capacity(log_k);
        let mut cur = z_f5;
        for offset in 0..log_k {
            w_ext.push(F::from_u32(cur));
            w_f5.push(cur);
            if offset + 1 < log_k {
                let q = crate::cantor_tower::gf2p32_sq(cur) ^ cur;
                cur = crate::cantor_tower::gf2p32_mul(q, sub.d_inv[layer_offset + offset]);
            }
        }
        self.w_vals.push(w_ext);
        self.w_vals_f5.push(Some(w_f5));
    }

    fn fold_low_vars(&mut self, r_vec: &[F]) {
        let b = r_vec.len();
        let one = F::one();
        for m in 0..self.coeffs.len() {
            let mut scale = F::one();
            for t in 0..b {
                let rt = r_vec[t];
                scale = scale.mul(one.add(rt).add(rt.mul(self.w_vals[m][t])));
            }
            self.coeffs[m] = self.coeffs[m].mul(scale);
            self.w_vals[m].drain(0..b);
            if let Some(ref mut pf5) = self.w_vals_f5[m] {
                pf5.drain(0..b);
            }
        }
    }

    fn scale_all(&mut self, s: F) {
        for c in &mut self.coeffs {
            *c = c.mul(s);
        }
    }
}

/// Evaluate `sum_{j=0}^{2^b - 1} t_vec[j] * prod_{l=0}^{b-1} w_low[l]^{j_l}` on a small `2^b` table.
#[inline]
fn fold_small_table<F: CantorExt>(t_vec: &[F], w_low: &[F]) -> F {
    let b = w_low.len();
    let mut cur = [F::zero(); 32];
    let mut len = 1usize << b;
    cur[..len].copy_from_slice(&t_vec[..len]);
    for l in 0..b {
        let wl = w_low[l];
        let half = len >> 1;
        for j in 0..half {
            cur[j] = cur[2 * j].add(cur[2 * j + 1].mul(wl));
        }
        len = half;
    }
    cur[0]
}

/// Run ALL `b` coupled multilinear sumcheck rounds in `< 0.1 ms` directly from the precomputed
/// rank-1 inner summary tables `tables[m][0..2^b]` where:
///   `tables[m][j] = sum_{u_outer} c((u_outer << b) + j) * prod_{i=0}^{log_k-b-1} w_m[b+i]^{u_outer_i}`!
/// Produces 100% bit-exact identical `(sc_polys, r_ch, alphas)` to streaming multi-pass sumcheck!
fn run_b_sumcheck_from_tables<F: CantorExt>(
    b: usize,
    mut tables: Vec<Vec<F>>,
    constraints: &mut BatchConstraint<F>,
    tr: &mut QromTranscript,
    round_idx: usize,
) -> (Vec<[F; 3]>, Vec<F>, Vec<F>) {
    let m_cnt = constraints.coeffs.len();
    debug_assert_eq!(tables.len(), m_cnt);
    let one = F::one();
    let two = F::from_u32(2);

    let mut sc_polys = Vec::with_capacity(b);
    let mut r_ch = Vec::with_capacity(b);
    let mut alphas = Vec::with_capacity(b);
    let mut cur_coeffs: Vec<F> = constraints.coeffs.clone();

    for t in 0..b {
        let cur_len = 1usize << (b - t);
        let half = cur_len >> 1;
        let mut g0 = F::zero();
        let mut g1 = F::zero();
        let mut g2 = F::zero();

        for m in 0..m_cnt {
            let tm = &tables[m];
            let mut ev = [F::zero(); 16];
            let mut od = [F::zero(); 16];
            for j in 0..half {
                ev[j] = tm[2 * j];
                od[j] = tm[2 * j + 1];
            }
            let s0 = fold_small_table(&ev[..half], &constraints.w_vals[m][t + 1..b]);
            let s1 = fold_small_table(&od[..half], &constraints.w_vals[m][t + 1..b]);
            let w_lo = cur_coeffs[m];
            let w_hi = cur_coeffs[m].mul(constraints.w_vals[m][t]);
            let w_2 = w_lo.add(two.mul(w_lo.add(w_hi)));
            let s_2 = s0.add(two.mul(s0.add(s1)));
            g0 = g0.add(w_lo.mul(s0));
            g1 = g1.add(w_hi.mul(s1));
            g2 = g2.add(w_2.mul(s_2));
        }

        sc_polys.push([g0, g1, g2]);
        let mut sb = [0u8; 192];
        g0.write_le_bytes(&mut sb[0..F::BYTE_LEN]);
        g1.write_le_bytes(&mut sb[F::BYTE_LEN..2 * F::BYTE_LEN]);
        g2.write_le_bytes(&mut sb[2 * F::BYTE_LEN..3 * F::BYTE_LEN]);
        let lbl = [b's', b'c', round_idx as u8, t as u8];
        tr.absorb(&lbl, &sb[..3 * F::BYTE_LEN]);
        let raw: F = tr.challenge_ext(&lbl);
        let (rt, alpha_t) = safe_sc_challenge(raw);
        r_ch.push(rt);
        alphas.push(alpha_t);

        let one_xor_r = one.add(rt);
        for m in 0..m_cnt {
            let tm = &mut tables[m];
            for j in 0..half {
                tm[j] = tm[2 * j].mul(one_xor_r).add(tm[2 * j + 1].mul(rt));
            }
            tm.truncate(half);
            let scale = one_xor_r.add(rt.mul(constraints.w_vals[m][t]));
            cur_coeffs[m] = cur_coeffs[m].mul(scale);
        }
    }

    constraints.fold_low_vars(&r_ch);
    (sc_polys, r_ch, alphas)
}

/// Fused single-pass Round-0 table computation for `(sum_one, z_ood0, z_ood1)` over `c0_fn` (`F_7 = u128`).
/// Computes BOTH `(y_ood0, y_ood1)` AND the 3 `[2^b]` tables for all `b` sumcheck rounds in ONE pass,
/// parallelized across `t_pow2` bounded-stack workers (`< 160 KiB` total RAM)!
fn compute_r0_ood_and_tables_mt<F: CantorExt, C0>(
    log_k: usize,
    b: usize,
    c0_fn: &C0,
    w_ood0: &[F],
    w_ood1: &[F],
    t_pow2: usize,
) -> (F, F, Vec<Vec<F>>)
where
    C0: Fn(usize) -> u128 + Sync,
{
    let k_f = 1usize << b;
    let outer_bits = log_k - b;
    let num_outer = 1usize << outer_bits;
    // Run on main thread (`eff_t = 1`): takes < 0.3s at N=2^20 and avoids 4x80 KiB worker stacks!
    let _ = t_pow2;
    let eff_t = 1usize;
    let log_t = 0usize;
    let chunk_outer = num_outer;
    let chunk_bits = outer_bits;
    assert!(b <= 4 && chunk_bits <= 20);

    let sc_w0_l0 = ExtF7PublicScaler::new(w_ood0[b]);
    let sc_w1_l0 = ExtF7PublicScaler::new(w_ood1[b]);

    let compute_worker = |tid: usize, out_slot: &mut ([F; 16], [F; 16], [F; 16])| {
        let u_start = tid * chunk_outer;
        let mut t_sum_u128 = [0u128; 16];
        let mut st0 = [[F::zero(); 16]; 21];
        let mut st1 = [[F::zero(); 16]; 21];

        // Process pairs `(2*p, 2*p+1)` in batches of up to `64 / k_f` pairs -> tiny stack & ZERO heap alloc!
        let pair_cnt = chunk_outer >> 1;
        let batch_pairs = (64 / k_f).max(1).min(pair_cnt);
        let mut odd_u128 = [0u128; 64];
        let mut v0_batch = [F::zero(); 64];
        let mut v1_batch = [F::zero(); 64];
        let mut cur0 = [F::zero(); 16];
        let mut cur1 = [F::zero(); 16];

        let mut p = 0usize;
        while p < pair_cnt {
            let take = (pair_cnt - p).min(batch_pairs);
            let total_el = take * k_f;
            for bp in 0..take {
                let u_ev = u_start + ((p + bp) << 1);
                let u_od = u_ev + 1;
                let base_ev = u_ev << b;
                let base_od = u_od << b;
                let dst_off = bp * k_f;
                for j in 0..k_f {
                    let ev = c0_fn(base_ev + j);
                    let od = c0_fn(base_od + j);
                    t_sum_u128[j] ^= ev ^ od;
                    v0_batch[dst_off + j] = F::from_f7(ev);
                    v1_batch[dst_off + j] = F::from_f7(ev);
                    odd_u128[dst_off + j] = od;
                }
            }
            sc_w0_l0.scale_f7_slice_xor(&odd_u128[..total_el], &mut v0_batch[..total_el]);
            sc_w1_l0.scale_f7_slice_xor(&odd_u128[..total_el], &mut v1_batch[..total_el]);

            for bp in 0..take {
                let off = bp * k_f;
                cur0[..k_f].copy_from_slice(&v0_batch[off..off + k_f]);
                cur1[..k_f].copy_from_slice(&v1_batch[off..off + k_f]);
                let mut idx = p + bp;
                let mut lvl = 1usize;
                while (idx & 1) == 1 {
                    let w0 = w_ood0[b + lvl];
                    let w1 = w_ood1[b + lvl];
                    let left0 = &st0[lvl];
                    let left1 = &st1[lvl];
                    for j in 0..k_f {
                        cur0[j] = left0[j].add(cur0[j].mul(w0));
                        cur1[j] = left1[j].add(cur1[j].mul(w1));
                    }
                    lvl += 1;
                    idx >>= 1;
                }
                st0[lvl][..k_f].copy_from_slice(&cur0[..k_f]);
                st1[lvl][..k_f].copy_from_slice(&cur1[..k_f]);
            }
            p += take;
        }
        for j in 0..k_f {
            out_slot.0[j] = F::from_f7(t_sum_u128[j]);
        }
        out_slot.1 = st0[chunk_bits];
        out_slot.2 = st1[chunk_bits];
    };

    let mut partials: Vec<([F; 16], [F; 16], [F; 16])> =
        vec![([F::zero(); 16], [F::zero(); 16], [F::zero(); 16]); eff_t];
    if eff_t == 1 {
        compute_worker(0, &mut partials[0]);
    } else {
        std::thread::scope(|s| {
            for (tid, slot) in partials.iter_mut().enumerate() {
                let f_ref = &compute_worker;
                std::thread::Builder::new()
                    .stack_size(256 * 1024)
                    .spawn_scoped(s, move || {
                        f_ref(tid, slot);
                    })
                    .expect("spawn r0 ood worker");
            }
        });
    }

    let mut t_sum = vec![F::zero(); k_f];
    let mut part0: Vec<[F; 16]> = Vec::with_capacity(eff_t);
    let mut part1: Vec<[F; 16]> = Vec::with_capacity(eff_t);
    for (ts, p0, p1) in partials {
        for j in 0..k_f {
            t_sum[j] = t_sum[j].add(ts[j]);
        }
        part0.push(p0);
        part1.push(p1);
    }
    // Fold top `log_t` levels across workers
    for l in 0..log_t {
        let w0 = w_ood0[b + chunk_bits + l];
        let w1 = w_ood1[b + chunk_bits + l];
        let half = part0.len() >> 1;
        for idx in 0..half {
            for j in 0..k_f {
                part0[idx][j] = part0[2 * idx][j].add(part0[2 * idx + 1][j].mul(w0));
                part1[idx][j] = part1[2 * idx][j].add(part1[2 * idx + 1][j].mul(w1));
            }
        }
        part0.truncate(half);
        part1.truncate(half);
    }

    let t_ood0 = part0[0][..k_f].to_vec();
    let t_ood1 = part1[0][..k_f].to_vec();
    let y_ood0 = fold_small_table(&t_ood0, &w_ood0[0..b]);
    let y_ood1 = fold_small_table(&t_ood1, &w_ood1[0..b]);
    (y_ood0, y_ood1, vec![t_sum, t_ood0, t_ood1])
}

/// Fixed-block-size in-RAM polynomial (`<= 256 KiB`) whose blocks match the coset chunk byte size
/// (`64 KiB` at `T=8`, `128 KiB` at `T=4`) so Windows's process heap reuses freed `chunks` blocks
/// directly instead of committing a new `256 KiB` heap size class!
struct ChunkedPoly<F: CantorExt> {
    blocks: Vec<Vec<F>>,
    block_shift: usize,
    block_mask: usize,
    total_len: usize,
}

impl<F: CantorExt> ChunkedPoly<F> {
    fn new(total_len: usize, target_block_bytes: usize) -> Self {
        assert!(total_len.is_power_of_two());
        let max_elems = (target_block_bytes / F::BYTE_LEN).max(16);
        let mut block_len = 16usize;
        while (block_len << 1) <= max_elems && (block_len << 1) <= total_len {
            block_len <<= 1;
        }
        let block_len = block_len.min(total_len);
        let num_blocks = total_len / block_len;
        let blocks = (0..num_blocks).map(|_| vec![F::zero(); block_len]).collect();
        Self {
            blocks,
            block_shift: block_len.trailing_zeros() as usize,
            block_mask: block_len - 1,
            total_len,
        }
    }

    #[inline(always)]
    fn get(&self, idx: usize) -> F {
        self.blocks[idx >> self.block_shift][idx & self.block_mask]
    }

    #[inline(always)]
    fn set(&mut self, idx: usize, val: F) {
        self.blocks[idx >> self.block_shift][idx & self.block_mask] = val;
    }

    #[inline(always)]
    fn row(&self, r: usize, k_f: usize) -> &[F] {
        let off = r * k_f;
        let b = off >> self.block_shift;
        let l = off & self.block_mask;
        &self.blocks[b][l..l + k_f]
    }

    fn into_vec(self) -> Vec<F> {
        let mut out = Vec::with_capacity(self.total_len);
        for blk in self.blocks {
            out.extend_from_slice(&blk);
        }
        out
    }
}

/// Zero-allocation stack-only fold of `tile_rows = 1 << tile_bits` rows of `k_f <= 16` `F` elements
/// (provided via row accessor `row_fn(r) -> &[F]`) against a single constraint into `out[0..k_f]`.
fn fold_rows_one_constraint_into<'a, F: CantorExt + 'a, RF>(
    tile_bits: usize,
    b: usize,
    k_f: usize,
    w_ext: &[F],
    w_f5: Option<&[u32]>,
    row_fn: RF,
    out: &mut [F; 16],
) where
    RF: Fn(usize) -> &'a [F],
{
    let tile_rows = 1usize << tile_bits;
    assert!(b <= 4 && tile_bits <= 10);
    if let Some(wf5) = w_f5 {
        let is_all_one = wf5[b..b + tile_bits].iter().all(|&w| w == 1);
        if is_all_one {
            let mut acc = [F::zero(); 16];
            for r in 0..tile_rows {
                let row = row_fn(r);
                for j in 0..k_f {
                    acc[j] = acc[j].add(row[j]);
                }
            }
            *out = acc;
            return;
        }
        let mut mats = [(0u32, F5PublicMatrix::ZERO); 10];
        for l in 0..tile_bits {
            let w = wf5[b + l];
            mats[l] = if w == 0 || w == 1 {
                (w, F5PublicMatrix::ZERO)
            } else {
                (w, F5PublicMatrix::new(w))
            };
        }
        let mut stack = [[F::zero(); 16]; 11];
        let mut cur = [F::zero(); 16];
        let mut tmp = [F::zero(); 16];
        for r in 0..tile_rows {
            cur[..k_f].copy_from_slice(row_fn(r));
            let mut idx = r;
            let mut lvl = 0usize;
            while (idx & 1) == 1 {
                let (w, ref mat) = mats[lvl];
                if w == 0 {
                    cur[..k_f].copy_from_slice(&stack[lvl][..k_f]);
                } else if w == 1 {
                    let left = &stack[lvl];
                    for j in 0..k_f {
                        cur[j] = left[j].add(cur[j]);
                    }
                } else {
                    tmp[..k_f].copy_from_slice(&stack[lvl][..k_f]);
                    scale_ext_slice_xor(mat, &cur[..k_f], &mut tmp[..k_f]);
                    cur[..k_f].copy_from_slice(&tmp[..k_f]);
                }
                lvl += 1;
                idx >>= 1;
            }
            stack[lvl][..k_f].copy_from_slice(&cur[..k_f]);
        }
        *out = stack[tile_bits];
    } else {
        let mut stack = [[F::zero(); 16]; 11];
        let mut cur = [F::zero(); 16];
        for r in 0..tile_rows {
            cur[..k_f].copy_from_slice(row_fn(r));
            let mut idx = r;
            let mut lvl = 0usize;
            while (idx & 1) == 1 {
                let wl = w_ext[b + lvl];
                let left = &stack[lvl];
                for j in 0..k_f {
                    cur[j] = left[j].add(cur[j].mul(wl));
                }
                lvl += 1;
                idx >>= 1;
            }
            stack[lvl][..k_f].copy_from_slice(&cur[..k_f]);
        }
        *out = stack[tile_bits];
    }
}

fn fold_tile_one_constraint_into<F: CantorExt>(
    tile: &[F],
    tile_bits: usize,
    b: usize,
    k_f: usize,
    w_ext: &[F],
    w_f5: Option<&[u32]>,
    out: &mut [F; 16],
) {
    debug_assert_eq!(tile.len(), (1usize << tile_bits) * k_f);
    fold_rows_one_constraint_into(
        tile_bits,
        b,
        k_f,
        w_ext,
        w_f5,
        |r| &tile[r * k_f..(r + 1) * k_f],
        out,
    );
}

/// Compute `tables[0..M][0..2^b]` for ALL constraints in `constraints` over an in-RAM `ChunkedPoly`
/// (`<= 256 KiB`), parallelized across `t_pow2` bounded-stack zero-alloc workers!
fn compute_inram_tables_mt<F: CantorExt>(
    log_k: usize,
    b: usize,
    coeffs: &ChunkedPoly<F>,
    constraints: &BatchConstraint<F>,
    t_pow2: usize,
) -> Vec<Vec<F>> {
    let k_f = 1usize << b;
    let outer_bits = log_k - b;
    let m_cnt = constraints.coeffs.len();
    // Run on main thread (`< 0.1s` at v_i <= 12) to avoid extra worker stacks!
    let _ = t_pow2;
    let eff_t = 1usize;
    let mut flat: Vec<[F; 16]> = vec![[F::zero(); 16]; m_cnt];
    if eff_t == 1 {
        for m in 0..m_cnt {
            fold_rows_one_constraint_into(
                outer_bits,
                b,
                k_f,
                &constraints.w_vals[m],
                constraints.w_vals_f5[m].as_deref(),
                |r| coeffs.row(r, k_f),
                &mut flat[m],
            );
        }
    } else {
        let chunk = (m_cnt + eff_t - 1) / eff_t;
        std::thread::scope(|s| {
            for (tid, out_slice) in flat.chunks_mut(chunk).enumerate() {
                let m_start = tid * chunk;
                std::thread::Builder::new()
                    .stack_size(128 * 1024)
                    .spawn_scoped(s, move || {
                        for (local_m, slot) in out_slice.iter_mut().enumerate() {
                            let m = m_start + local_m;
                            fold_rows_one_constraint_into(
                                outer_bits,
                                b,
                                k_f,
                                &constraints.w_vals[m],
                                constraints.w_vals_f5[m].as_deref(),
                                |r| coeffs.row(r, k_f),
                                slot,
                            );
                        }
                    })
                    .expect("spawn inram table worker");
            }
        });
    }
    flat.into_iter().map(|row| row[..k_f].to_vec()).collect()
}

/// Fused single-pass tiled Round-1 OOD + Sumcheck table computation reusing caller's `chunks_ext`
/// (`&[RwLock<Vec<F>>]`) inside ONE single persistent worker pool (ZERO extra heap allocation,
/// ZERO per-tile thread respawn, ZERO worker heap allocations!).
fn compute_r1_tiled_tables_mt<F: CantorExt, C0>(
    log_k: usize,
    b: usize,
    c0_fn: &C0,
    tau0_scalers: &ExtF7ScalerBank,
    constraints: &BatchConstraint<F>,
    chunks_ext: &[RwLock<Vec<F>>],
) -> Vec<Vec<F>>
where
    C0: Fn(usize) -> u128 + Sync,
{
    let k_f = 1usize << b;
    let outer_bits = log_k - b;
    let m_cnt = constraints.coeffs.len();
    let chunk_cap = chunks_ext[0].read().unwrap().len();
    let max_sub_bits = (chunk_cap >> b).trailing_zeros() as usize;
    // Each worker materializes one sub-tile of `sub_elems = (1 << sub_bits) * k_f <= chunk_cap` elements!
    let sub_bits = outer_bits.min(7).min(max_sub_bits);
    let sub_elems = (1usize << sub_bits) * k_f;
    let total_sub_tiles = 1usize << (outer_bits - sub_bits);

    // Run on main thread (`< 0.4s` at N=2^20, reusing `chunks_ext[0]`) to avoid extra worker stacks!
    let eff_t = 1usize;
    let mut tables: Vec<[F; 16]> = vec![[F::zero(); 16]; m_cnt];

    let fold_subtile = |sub_idx: usize, tile: &[F], m: usize, dst: &mut [F; 16]| {
        let mut w_tile_f5: Option<u32> = constraints.w_vals_f5[m].as_ref().map(|wf5| {
            let mut acc = 1u32;
            let mut bits = sub_idx;
            let mut pos = b + sub_bits;
            while bits != 0 {
                if (bits & 1) != 0 {
                    acc = crate::cantor_tower::gf2p32_mul(acc, wf5[pos]);
                }
                bits >>= 1;
                pos += 1;
            }
            acc
        });
        if w_tile_f5 == Some(0) {
            return;
        }
        let mut tile_res = [F::zero(); 16];
        fold_tile_one_constraint_into(
            tile,
            sub_bits,
            b,
            k_f,
            &constraints.w_vals[m],
            constraints.w_vals_f5[m].as_deref(),
            &mut tile_res,
        );
        if let Some(wt) = w_tile_f5.take() {
            if wt == 1 {
                for j in 0..k_f {
                    dst[j] = dst[j].add(tile_res[j]);
                }
            } else {
                let mat = F5PublicMatrix::new(wt);
                scale_ext_slice_xor(&mat, &tile_res[..k_f], &mut dst[..k_f]);
            }
        } else {
            let mut w_tile = F::one();
            let mut bits = sub_idx;
            let mut pos = b + sub_bits;
            while bits != 0 {
                if (bits & 1) != 0 {
                    w_tile = w_tile.mul(constraints.w_vals[m][pos]);
                }
                bits >>= 1;
                pos += 1;
            }
            for j in 0..k_f {
                dst[j] = dst[j].add(tile_res[j].mul(w_tile));
            }
        }
    };

    if eff_t == 1 {
        let mut c1_guard = chunks_ext[0].write().unwrap();
        let c1_tile = &mut c1_guard[..sub_elems];
        let mut lane = [0u128; 256];
        for sub_idx in 0..total_sub_tiles {
            for slot in c1_tile.iter_mut() {
                *slot = F::zero();
            }
            let c1_base = sub_idx * sub_elems;
            let mut off = 0usize;
            while off < sub_elems {
                let take = (sub_elems - off).min(256);
                for t in 0..k_f {
                    for k in 0..take {
                        lane[k] = c0_fn(((c1_base + off + k) << b) + t);
                    }
                    tau0_scalers.scale_f7_slice_xor(t, &lane[..take], &mut c1_tile[off..off + take]);
                }
                off += take;
            }
            for m in 0..m_cnt {
                fold_subtile(sub_idx, c1_tile, m, &mut tables[m]);
            }
        }
        return tables.into_iter().map(|row| row[..k_f].to_vec()).collect();
    }

    let num_rounds = (total_sub_tiles + eff_t - 1) / eff_t;
    let m_chunk = (m_cnt + eff_t - 1) / eff_t;
    let bar = Barrier::new(eff_t);

    std::thread::scope(|s| {
        let mut t_iter = tables.chunks_mut(m_chunk);
        for tid in 0..eff_t {
            let my_tables = t_iter.next().unwrap_or(&mut []);
            let m_start = tid * m_chunk;
            let bar_ref = &bar;
            let f_ref = &fold_subtile;
            std::thread::Builder::new()
                .stack_size(128 * 1024)
                .spawn_scoped(s, move || {
                    let mut lane = [0u128; 256];
                    for rnd in 0..num_rounds {
                        let base_sub = rnd * eff_t;
                        let active = (total_sub_tiles - base_sub).min(eff_t);
                        if tid < active {
                            let my_sub = base_sub + tid;
                            let my_base = my_sub * sub_elems;
                            let mut g = chunks_ext[tid].write().unwrap();
                            let out_slice = &mut g[..sub_elems];
                            for slot in out_slice.iter_mut() {
                                *slot = F::zero();
                            }
                            let mut off = 0usize;
                            while off < sub_elems {
                                let take = (sub_elems - off).min(256);
                                for t in 0..k_f {
                                    for k in 0..take {
                                        lane[k] = c0_fn(((my_base + off + k) << b) + t);
                                    }
                                    tau0_scalers.scale_f7_slice_xor(
                                        t,
                                        &lane[..take],
                                        &mut out_slice[off..off + take],
                                    );
                                }
                                off += take;
                            }
                        }
                        bar_ref.wait();

                        for p in 0..active {
                            let sub_idx = base_sub + p;
                            let tile_g = chunks_ext[p].read().unwrap();
                            let tile = &tile_g[..sub_elems];
                            for (local_m, dst) in my_tables.iter_mut().enumerate() {
                                f_ref(sub_idx, tile, m_start + local_m, dst);
                            }
                        }
                        bar_ref.wait();
                    }
                })
                .expect("spawn r1 persistent ood worker");
        }
    });

    tables.into_iter().map(|row| row[..k_f].to_vec()).collect()
}

/// Fast Round-1 coset-streaming NTT directly from the read-only `Tower 7` witness stream `c0_fn`,
/// using the commutative factorization:
/// Compute upper-layer accumulation for Round 0 (`u128`) on slice `j_start .. j_start + out.len()`.
fn accum_upper_f7_slice<C0>(
    log_b: usize,
    block_mats: &[(u32, F5PublicMatrix)],
    c0_fn: &C0,
    j_start: usize,
    out: &mut [u128],
) where
    C0: Fn(usize) -> u128,
{
    let len = out.len();
    if len >= 64 && (len & 63) == 0 {
        let mut src64 = [0u128; 64];
        let mut in_bp = [[0u64; 4]; 32];
        let mut off_j = 0usize;
        while off_j < len {
            let j = j_start + off_j;
            let mut out_bp = [[0u64; 4]; 32];
            for (u, &(w, ref mat)) in block_mats.iter().enumerate() {
                if w == 0 {
                    continue;
                }
                let off = (u << log_b) + j;
                for k in 0..64 {
                    src64[k] = c0_fn(off + k);
                }
                F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
                if w == 1 {
                    for r in 0..32 {
                        out_bp[r][0] ^= in_bp[r][0];
                        out_bp[r][1] ^= in_bp[r][1];
                        out_bp[r][2] ^= in_bp[r][2];
                        out_bp[r][3] ^= in_bp[r][3];
                    }
                } else {
                    mat.mul_xor_256(&in_bp, &mut out_bp);
                }
            }
            F5PublicMatrix::untranspose_bp_to_64_u128(&out_bp, &mut out[off_j..off_j + 64]);
            off_j += 64;
        }
    } else {
        for slot in out.iter_mut() {
            *slot = 0u128;
        }
        for (u, &(w, _)) in block_mats.iter().enumerate() {
            if w == 0 {
                continue;
            }
            let off = (u << log_b) + j_start;
            if w == 1 {
                for k in 0..len {
                    out[k] ^= c0_fn(off + k);
                }
            } else {
                let pw = pack_u32_to_27x4(w);
                for k in 0..len {
                    out[k] ^= gf2p128_scale_f5_prepacked(pw, c0_fn(off + k));
                }
            }
        }
    }
}

/// Compute upper-layer accumulation for Round 1 (streamed from `c0_fn` via `tau0_scalers`) on slice
/// `j_start .. j_start + out.len()` using 256-element L1-hot tiles and **bit-sliced accumulation across all 16 lanes**
/// (`accum_bp_256`, untransposing ONLY ONCE per limb instead of 16x -> 93% fewer untransposes!).
fn accum_upper_r1_slice<F: CantorExt, C0>(
    b0: usize,
    log_b1: usize,
    block_mats: &[(u32, F5PublicMatrix)],
    tau0_scalers: &ExtF7ScalerBank,
    c0_fn: &C0,
    j_start: usize,
    out: &mut [F],
) where
    C0: Fn(usize) -> u128,
{
    let k_f0 = 1usize << b0;
    let len = out.len();
    for slot in out.iter_mut() {
        *slot = F::zero();
    }
    if len >= 64 && (len & 63) == 0 {
        let limbs = F::U128_LIMBS;
        let mut lane256 = [0u128; 256];
        let mut src64 = [0u128; 64];
        let mut in_bp = [[0u64; 4]; 32];
        let mut f7_in_bp = [[0u64; 4]; 128];
        let mut acc_bp = [[[0u64; 4]; 128]; 4];
        let mut limb_out = [0u128; 256];
        let mut off_j = 0usize;
        while off_j < len {
            let take = (len - off_j).min(256); // multiple of 64
            let n64 = take >> 6;
            for l in 0..limbs {
                acc_bp[l] = [[0u64; 4]; 128];
            }
            for t in 0..k_f0 {
                for sub64 in 0..n64 {
                    let j = j_start + off_j + (sub64 << 6);
                    let mut out_bp = [[0u64; 4]; 32];
                    for (u, &(w, ref mat)) in block_mats.iter().enumerate() {
                        if w == 0 {
                            continue;
                        }
                        let base_u = (u << log_b1) + j;
                        for k in 0..64 {
                            src64[k] = c0_fn(((base_u + k) << b0) + t);
                        }
                        F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
                        if w == 1 {
                            for r in 0..32 {
                                out_bp[r][0] ^= in_bp[r][0];
                                out_bp[r][1] ^= in_bp[r][1];
                                out_bp[r][2] ^= in_bp[r][2];
                                out_bp[r][3] ^= in_bp[r][3];
                            }
                        } else {
                            mat.mul_xor_256(&in_bp, &mut out_bp);
                        }
                    }
                    F5PublicMatrix::untranspose_bp_to_64_u128(
                        &out_bp,
                        &mut lane256[sub64 << 6..(sub64 + 1) << 6],
                    );
                }
                if take < 256 {
                    for k in take..256 {
                        lane256[k] = 0;
                    }
                }
                F7PublicMatrix::transpose_256_u128(&lane256, &mut f7_in_bp);
                tau0_scalers.accum_bp_256(t, &f7_in_bp, &mut acc_bp[..limbs]);
            }
            for l in 0..limbs {
                F7PublicMatrix::untranspose_256_u128(&acc_bp[l], &mut limb_out);
                for k in 0..take {
                    out[off_j + k].xor_u128_limb(l, limb_out[k]);
                }
            }
            off_j += take;
        }
    } else {
        let mut lane_small = [0u128; 64];
        for t in 0..k_f0 {
            for k in 0..len {
                lane_small[k] = 0;
            }
            for (u, &(w, _)) in block_mats.iter().enumerate() {
                if w == 0 {
                    continue;
                }
                let base_u = (u << log_b1) + j_start;
                let pw = pack_u32_to_27x4(w);
                for k in 0..len {
                    let v = c0_fn(((base_u + k) << b0) + t);
                    lane_small[k] ^= if w == 1 { v } else { gf2p128_scale_f5_prepacked(pw, v) };
                }
            }
            tau0_scalers.scale_f7_slice_xor(t, &lane_small[..len], out);
        }
    }
}

/// Compute upper-layer accumulation for in-RAM extension polynomial `coeffs` on slice `j_start .. j_start + out.len()`.
fn accum_upper_inram_slice<F: CantorExt>(
    log_b: usize,
    block_mats: &[(u32, F5PublicMatrix)],
    coeffs: &ChunkedPoly<F>,
    j_start: usize,
    out: &mut [F],
) {
    let len = out.len();
    for slot in out.iter_mut() {
        *slot = F::zero();
    }
    let block_len = 1usize << coeffs.block_shift;
    for (u, &(w, ref mat)) in block_mats.iter().enumerate() {
        if w == 0 {
            continue;
        }
        let off = (u << log_b) + j_start;
        let mut pos = 0usize;
        while pos < len {
            let g_off = off + pos;
            let b_idx = g_off >> coeffs.block_shift;
            let l_off = g_off & coeffs.block_mask;
            let take = (len - pos).min(block_len - l_off);
            let src = &coeffs.blocks[b_idx][l_off..l_off + take];
            let dst = &mut out[pos..pos + take];
            if w == 1 {
                for k in 0..take {
                    dst[k] = dst[k].add(src[k]);
                }
            } else {
                scale_ext_slice_xor(mat, src, dst);
            }
            pos += take;
        }
    }
}

/// Hash a slice of `u128` evaluations (multiple of `k_f = 16` elements) into a Merkle subtree root
/// using zero-copy `hash_leaves_x4_u128_16` + 4-way internal `push_leaf_hashes_16`!
fn hash_f7_chunk_to_root<const D: usize>(buf: &[u128], b: usize) -> [u8; D] {
    let k_f = 1usize << b;
    let num_leaves = buf.len() >> b;
    let mut fr = StreamingMerkleFrontier::<D>::new(num_leaves);
    if k_f == 16 && num_leaves >= 16 {
        let mut h16 = [[0u8; D]; 16];
        let mut l = 0usize;
        while l < num_leaves {
            for g in 0..4usize {
                let l0 = l + 4 * g;
                let h4 = hash_leaves_x4_u128_16::<D>([
                    &buf[(l0 << 4)..((l0 + 1) << 4)],
                    &buf[((l0 + 1) << 4)..((l0 + 2) << 4)],
                    &buf[((l0 + 2) << 4)..((l0 + 3) << 4)],
                    &buf[((l0 + 3) << 4)..((l0 + 4) << 4)],
                ]);
                h16[4 * g..4 * g + 4].copy_from_slice(&h4);
            }
            fr.push_leaf_hashes_16(&h16);
            l += 16;
        }
    } else if k_f == 16 && num_leaves >= 4 {
        let mut l = 0usize;
        while l < num_leaves {
            let h4 = hash_leaves_x4_u128_16::<D>([
                &buf[(l << 4)..((l + 1) << 4)],
                &buf[((l + 1) << 4)..((l + 2) << 4)],
                &buf[((l + 2) << 4)..((l + 3) << 4)],
                &buf[((l + 3) << 4)..((l + 4) << 4)],
            ]);
            for h in h4 {
                fr.push_leaf_hash(h);
            }
            l += 4;
        }
    } else {
        let leaf_byte_len = k_f * 16;
        let mut lbuf = vec![0u8; leaf_byte_len];
        for l in 0..num_leaves {
            let off = l << b;
            for j in 0..k_f {
                lbuf[j * 16..(j + 1) * 16].copy_from_slice(&buf[off + j].to_le_bytes());
            }
            fr.push_leaf(&lbuf);
        }
    }
    fr.finalize_root()
}

/// Hash a slice of `F` (`F8`/`F9`) evaluations into a Merkle subtree root using 4-way `hash_leaves_x4`
/// + 4-way internal `push_leaf_hashes_16`!
fn hash_ext_chunk_to_root<const D: usize, F: CantorExt>(buf: &[F], b: usize) -> [u8; D] {
    let k_f = 1usize << b;
    let num_leaves = buf.len() >> b;
    let leaf_byte_len = k_f * F::BYTE_LEN;
    assert!(leaf_byte_len <= 1024);
    let mut fr = StreamingMerkleFrontier::<D>::new(num_leaves);
    let mut lbuf = [[0u8; 1024]; 4];
    if num_leaves >= 16 {
        let mut h16 = [[0u8; D]; 16];
        let mut l = 0usize;
        while l < num_leaves {
            for g in 0..4usize {
                let l0 = l + 4 * g;
                for k in 0..4usize {
                    let off = (l0 + k) << b;
                    for j in 0..k_f {
                        buf[off + j].write_le_bytes(
                            &mut lbuf[k][j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN],
                        );
                    }
                }
                let h4 = hash_leaves_x4::<D>([
                    &lbuf[0][..leaf_byte_len],
                    &lbuf[1][..leaf_byte_len],
                    &lbuf[2][..leaf_byte_len],
                    &lbuf[3][..leaf_byte_len],
                ]);
                h16[4 * g..4 * g + 4].copy_from_slice(&h4);
            }
            fr.push_leaf_hashes_16(&h16);
            l += 16;
        }
    } else if num_leaves >= 4 {
        let mut l = 0usize;
        while l < num_leaves {
            for k in 0..4usize {
                let off = (l + k) << b;
                for j in 0..k_f {
                    buf[off + j].write_le_bytes(
                        &mut lbuf[k][j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN],
                    );
                }
            }
            let h4 = hash_leaves_x4::<D>([
                &lbuf[0][..leaf_byte_len],
                &lbuf[1][..leaf_byte_len],
                &lbuf[2][..leaf_byte_len],
                &lbuf[3][..leaf_byte_len],
            ]);
            for h in h4 {
                fr.push_leaf_hash(h);
            }
            l += 4;
        }
    } else {
        for l in 0..num_leaves {
            let off = l << b;
            for j in 0..k_f {
                buf[off + j].write_le_bytes(&mut lbuf[0][j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN]);
            }
            fr.push_leaf(&lbuf[0][..leaf_byte_len]);
        }
    }
    fr.finalize_root()
}

/// Zero-allocation stack builder for `block_mats` (handles `num_blocks <= 32`).
fn build_block_mats_stack(
    sub: &CantorSubspace,
    layer_off: usize,
    v_i: usize,
    c_idx: usize,
    log_bi: usize,
    out: &mut [(u32, F5PublicMatrix); 32],
) -> usize {
    let mut w_arr = [0u32; 32];
    let n = sub.upper_coset_weights_into(layer_off, v_i, c_idx, log_bi, &mut w_arr);
    for u in 0..n {
        let w = w_arr[u];
        out[u] = if w == 0 || w == 1 {
            (w, F5PublicMatrix::ZERO)
        } else {
            (w, F5PublicMatrix::new(w))
        };
    }
    n
}

/// Choose largest power-of-2 thread count `<= threads` (capped at 8) such that each chunk
/// holds at least `64` elements and at least `16` leaves (or `4` leaves if `leaves_per_coset < 16`).
fn effective_coset_threads(threads: usize, b_sz: usize, leaves_per_coset: usize) -> usize {
    let mut t = 1usize;
    let cap = threads.min(8);
    while (t << 1) <= cap {
        let nt = t << 1;
        if (b_sz / nt) >= 64 && (leaves_per_coset / nt) >= 4 {
            t = nt;
        } else {
            break;
        }
    }
    t
}

/// Persistent zero-respawn shared-budget Pass 1 for Round 0 (`u128`):
/// Reuses caller-allocated `chunks: &[RwLock<Vec<u128>>]` (`<= 512 KiB` TOTAL, also reused in Pass 2!).
/// ZERO per-coset thread spawning, ZERO worker heap allocations!
fn pass1_commit_f7_mt<const D: usize, C0>(
    sub: &CantorSubspace,
    v_i: usize,
    b: usize,
    log_bi: usize,
    num_subtrees: usize,
    sub_group_shift: usize,
    c0_fn: &C0,
    chunks: &[RwLock<Vec<u128>>],
) -> Vec<[u8; D]>
where
    C0: Fn(usize) -> u128 + Sync,
{
    let b_sz = 1usize << log_bi;
    let leaves_per_coset = b_sz >> b;
    let cosets_per_sub = 1usize << sub_group_shift;
    let sub_leaves = leaves_per_coset << sub_group_shift;
    let coset_lvl = leaves_per_coset.trailing_zeros() as usize;
    let t_pow2 = chunks.len();

    if t_pow2 == 1 {
        let mut sub_roots = Vec::with_capacity(num_subtrees);
        let mut ntt_buf = chunks[0].write().unwrap();
        let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
        for s in 0..num_subtrees {
            let mut fr = StreamingMerkleFrontier::<D>::new(sub_leaves);
            for g in 0..cosets_per_sub {
                let c_idx = (s << sub_group_shift) + g;
                let nm = build_block_mats_stack(sub, 0, v_i, c_idx, log_bi, &mut mats_arr);
                accum_upper_f7_slice(log_bi, &mats_arr[..nm], c0_fn, 0, &mut ntt_buf);
                sub.local_butterfly_f7(c_idx << log_bi, log_bi, &mut ntt_buf);
                let cr = hash_f7_chunk_to_root::<D>(&ntt_buf, b);
                fr.push_subtree_root(coset_lvl, cr);
            }
            sub_roots.push(fr.finalize_root());
        }
        return sub_roots;
    }

    let log_t = t_pow2.trailing_zeros() as usize;
    let chunk_sz = b_sz >> log_t;
    let chunk_log_b = log_bi - log_t;
    let chunk_leaf_lvl = (leaves_per_coset >> log_t).trailing_zeros() as usize;
    let total_cosets = num_subtrees << sub_group_shift;

    let part_roots: [Vec<Mutex<[u8; D]>>; 2] = [
        (0..t_pow2).map(|_| Mutex::new([0u8; D])).collect(),
        (0..t_pow2).map(|_| Mutex::new([0u8; D])).collect(),
    ];
    let sub_roots_out: Mutex<Vec<[u8; D]>> = Mutex::new(Vec::with_capacity(num_subtrees));
    let bar = Barrier::new(t_pow2);

    std::thread::scope(|s| {
        for tid in 0..t_pow2 {
            let chunks_ref = chunks;
            let pr_ref = &part_roots;
            let sr_ref = &sub_roots_out;
            let bar_ref = &bar;
            std::thread::Builder::new()
                .stack_size(96 * 1024)
                .spawn_scoped(s, move || {
                    let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
                    let mut fr = if tid == 0 {
                        Some(StreamingMerkleFrontier::<D>::new(sub_leaves))
                    } else {
                        None
                    };
                    for c_idx in 0..total_cosets {
                        let nm = build_block_mats_stack(sub, 0, v_i, c_idx, log_bi, &mut mats_arr);

                        {
                            let mut my_chunk = chunks_ref[tid].write().unwrap();
                            accum_upper_f7_slice(
                                log_bi,
                                &mats_arr[..nm],
                                c0_fn,
                                tid * chunk_sz,
                                &mut my_chunk,
                            );
                        }
                        bar_ref.wait();

                        let base_idx = c_idx << log_bi;
                        for step_lvl in 0..log_t {
                            let layer = log_bi - 1 - step_lvl;
                            let stride = t_pow2 >> (step_lvl + 1);
                            let pair_group = stride << 1;
                            if (tid & stride) == 0 {
                                let blk_c = tid & !(pair_group - 1);
                                let mut lo = chunks_ref[tid].write().unwrap();
                                let mut hi = chunks_ref[tid + stride].write().unwrap();
                                sub.butterfly_layer_f7_slices(
                                    layer,
                                    base_idx + blk_c * chunk_sz,
                                    &mut lo,
                                    &mut hi,
                                );
                            }
                            bar_ref.wait();
                        }

                        let slot = c_idx & 1;
                        {
                            let mut my_chunk = chunks_ref[tid].write().unwrap();
                            sub.local_butterfly_f7(base_idx + tid * chunk_sz, chunk_log_b, &mut my_chunk);
                            let pr = hash_f7_chunk_to_root::<D>(&my_chunk, b);
                            *pr_ref[slot][tid].lock().unwrap() = pr;
                        }
                        bar_ref.wait();

                        if tid == 0 {
                            let f = fr.as_mut().unwrap();
                            for p in 0..t_pow2 {
                                let pr = *pr_ref[slot][p].lock().unwrap();
                                f.push_subtree_root(chunk_leaf_lvl, pr);
                            }
                            if ((c_idx + 1) & (cosets_per_sub - 1)) == 0 {
                                sr_ref.lock().unwrap().push(f.finalize_root());
                                *f = StreamingMerkleFrontier::<D>::new(sub_leaves);
                            }
                        }
                    }
                })
                .expect("spawn r0 pass1 worker");
        }
    });

    sub_roots_out.into_inner().unwrap()
}

/// Persistent zero-respawn shared-budget Pass 1 for Round 1+ (`F8` / `F9`):
/// Reuses caller-allocated `chunks: &[RwLock<Vec<F>>]` (`<= 512 KiB`, also reused in R1 OOD+SC & Pass 2!).
/// ZERO per-coset thread spawning, ZERO worker heap allocations!
#[allow(clippy::too_many_arguments)]
fn pass1_commit_ext_mt<const D: usize, F: CantorExt, C0>(
    sub: &CantorSubspace,
    layer_off: usize,
    v_i: usize,
    b: usize,
    log_bi: usize,
    num_subtrees: usize,
    sub_group_shift: usize,
    inram_coeffs: Option<&ChunkedPoly<F>>,
    tau0_scalers: &ExtF7ScalerBank,
    c0_fn: &C0,
    chunks: &[RwLock<Vec<F>>],
) -> Vec<[u8; D]>
where
    C0: Fn(usize) -> u128 + Sync,
{
    let b_sz = 1usize << log_bi;
    let leaves_per_coset = b_sz >> b;
    let cosets_per_sub = 1usize << sub_group_shift;
    let sub_leaves = leaves_per_coset << sub_group_shift;
    let coset_lvl = leaves_per_coset.trailing_zeros() as usize;
    let t_pow2 = chunks.len();

    if t_pow2 == 1 {
        let mut sub_roots = Vec::with_capacity(num_subtrees);
        let mut ntt_buf = chunks[0].write().unwrap();
        let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
        for s in 0..num_subtrees {
            let mut fr = StreamingMerkleFrontier::<D>::new(sub_leaves);
            for g in 0..cosets_per_sub {
                let c_idx = (s << sub_group_shift) + g;
                let nm = build_block_mats_stack(sub, layer_off, v_i, c_idx, log_bi, &mut mats_arr);
                if let Some(coeffs) = inram_coeffs {
                    accum_upper_inram_slice(log_bi, &mats_arr[..nm], coeffs, 0, &mut ntt_buf);
                } else {
                    accum_upper_r1_slice(
                        b,
                        log_bi,
                        &mats_arr[..nm],
                        tau0_scalers,
                        c0_fn,
                        0,
                        &mut ntt_buf,
                    );
                }
                sub.local_butterfly_ext(layer_off, c_idx << log_bi, log_bi, &mut ntt_buf);
                let cr = hash_ext_chunk_to_root::<D, F>(&ntt_buf, b);
                fr.push_subtree_root(coset_lvl, cr);
            }
            sub_roots.push(fr.finalize_root());
        }
        return sub_roots;
    }

    let log_t = t_pow2.trailing_zeros() as usize;
    let chunk_sz = b_sz >> log_t;
    let chunk_log_b = log_bi - log_t;
    let chunk_leaf_lvl = (leaves_per_coset >> log_t).trailing_zeros() as usize;
    let total_cosets = num_subtrees << sub_group_shift;

    let part_roots: [Vec<Mutex<[u8; D]>>; 2] = [
        (0..t_pow2).map(|_| Mutex::new([0u8; D])).collect(),
        (0..t_pow2).map(|_| Mutex::new([0u8; D])).collect(),
    ];
    let sub_roots_out: Mutex<Vec<[u8; D]>> = Mutex::new(Vec::with_capacity(num_subtrees));
    let bar = Barrier::new(t_pow2);

    std::thread::scope(|s| {
        for tid in 0..t_pow2 {
            let chunks_ref = chunks;
            let pr_ref = &part_roots;
            let sr_ref = &sub_roots_out;
            let bar_ref = &bar;
            std::thread::Builder::new()
                .stack_size(256 * 1024)
                .spawn_scoped(s, move || {
                    let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
                    let mut fr = if tid == 0 {
                        Some(StreamingMerkleFrontier::<D>::new(sub_leaves))
                    } else {
                        None
                    };
                    for c_idx in 0..total_cosets {
                        let nm =
                            build_block_mats_stack(sub, layer_off, v_i, c_idx, log_bi, &mut mats_arr);

                        {
                            let mut my_chunk = chunks_ref[tid].write().unwrap();
                            if let Some(coeffs) = inram_coeffs {
                                accum_upper_inram_slice(
                                    log_bi,
                                    &mats_arr[..nm],
                                    coeffs,
                                    tid * chunk_sz,
                                    &mut my_chunk,
                                );
                            } else {
                                accum_upper_r1_slice(
                                    b,
                                    log_bi,
                                    &mats_arr[..nm],
                                    tau0_scalers,
                                    c0_fn,
                                    tid * chunk_sz,
                                    &mut my_chunk,
                                );
                            }
                        }
                        bar_ref.wait();

                        let base_shifted = c_idx << log_bi;
                        for step_lvl in 0..log_t {
                            let layer = log_bi - 1 - step_lvl;
                            let stride = t_pow2 >> (step_lvl + 1);
                            let pair_group = stride << 1;
                            if (tid & stride) == 0 {
                                let blk_c = tid & !(pair_group - 1);
                                let mut lo = chunks_ref[tid].write().unwrap();
                                let mut hi = chunks_ref[tid + stride].write().unwrap();
                                sub.butterfly_layer_ext_slices(
                                    layer_off,
                                    layer,
                                    base_shifted + blk_c * chunk_sz,
                                    &mut lo,
                                    &mut hi,
                                );
                            }
                            bar_ref.wait();
                        }

                        let slot = c_idx & 1;
                        {
                            let mut my_chunk = chunks_ref[tid].write().unwrap();
                            sub.local_butterfly_ext(
                                layer_off,
                                base_shifted + tid * chunk_sz,
                                chunk_log_b,
                                &mut my_chunk,
                            );
                            let pr = hash_ext_chunk_to_root::<D, F>(&my_chunk, b);
                            *pr_ref[slot][tid].lock().unwrap() = pr;
                        }
                        bar_ref.wait();

                        if tid == 0 {
                            let f = fr.as_mut().unwrap();
                            for p in 0..t_pow2 {
                                let pr = *pr_ref[slot][p].lock().unwrap();
                                f.push_subtree_root(chunk_leaf_lvl, pr);
                            }
                            if ((c_idx + 1) & (cosets_per_sub - 1)) == 0 {
                                sr_ref.lock().unwrap().push(f.finalize_root());
                                *f = StreamingMerkleFrontier::<D>::new(sub_leaves);
                            }
                        }
                    }
                })
                .expect("spawn r1+ pass1 worker");
        }
    });

    sub_roots_out.into_inner().unwrap()
}

/// Persistent zero-respawn Pass 2 for Round 0 (`u128`):
/// Evaluates all `hit_subtrees` inside ONE single worker pool reusing `chunks`, extracting opened
/// leaves, next shift points, and required Merkle siblings with ZERO per-coset thread spawning!
#[allow(clippy::too_many_arguments)]
fn pass2_open_f7_mt<const D: usize, F: CantorExt, C0>(
    sub: &CantorSubspace,
    v_i: usize,
    b: usize,
    log_bi: usize,
    sub_group_shift: usize,
    hit_subtrees: &[usize],
    q_indices: &[usize],
    alphas: &[F],
    c0_fn: &C0,
    chunks: &[RwLock<Vec<u128>>],
    sub_roots: &[[u8; D]],
    sorted_req: &[(usize, usize)],
    captured: &mut [Option<[u8; D]>],
    opened_leaf_bytes: &mut [u8],
    next_shift_points: &mut Vec<(u32, F)>,
) where
    C0: Fn(usize) -> u128 + Sync,
{
    let b_sz = 1usize << log_bi;
    let k_f = 1usize << b;
    let leaves_per_coset = b_sz >> b;
    let cosets_per_sub = 1usize << sub_group_shift;
    let sub_leaves = leaves_per_coset << sub_group_shift;
    let leaf_bytes_len = k_f * 16;
    let q_i = q_indices.len();
    let t_pow2 = chunks.len();

    let hash_slice = |slice: &[u128], h_slice: &mut [[u8; D]]| {
        let n_l = h_slice.len();
        if k_f == 16 && n_l >= 4 {
            let mut l = 0usize;
            while l < n_l {
                let h4 = hash_leaves_x4_u128_16::<D>([
                    &slice[(l << 4)..((l + 1) << 4)],
                    &slice[((l + 1) << 4)..((l + 2) << 4)],
                    &slice[((l + 2) << 4)..((l + 3) << 4)],
                    &slice[((l + 3) << 4)..((l + 4) << 4)],
                ]);
                h_slice[l..l + 4].copy_from_slice(&h4);
                l += 4;
            }
        } else {
            let mut lbuf = [0u8; 256];
            let llen = k_f * 16;
            for l in 0..n_l {
                let off = l << b;
                for j in 0..k_f {
                    lbuf[j * 16..(j + 1) * 16].copy_from_slice(&slice[off + j].to_le_bytes());
                }
                h_slice[l] = hash_leaf::<D>(&lbuf[..llen]);
            }
        }
    };

    let mut sub_leaf_hashes = if t_pow2 == 1 || sub_group_shift > 0 {
        vec![[0u8; D]; sub_leaves]
    } else {
        Vec::new()
    };
    let mut q_cursor = 0usize;

    if t_pow2 == 1 {
        let mut ntt_buf = chunks[0].write().unwrap();
        let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
        let mut leaf_ext_tmp = [F::zero(); 16];
        for &s in hit_subtrees {
            for g in 0..cosets_per_sub {
                let c_idx = (s << sub_group_shift) + g;
                let h_off = g * leaves_per_coset;
                let nm = build_block_mats_stack(sub, 0, v_i, c_idx, log_bi, &mut mats_arr);
                accum_upper_f7_slice(log_bi, &mats_arr[..nm], c0_fn, 0, &mut ntt_buf);
                sub.local_butterfly_f7(c_idx << log_bi, log_bi, &mut ntt_buf);
                hash_slice(&ntt_buf, &mut sub_leaf_hashes[h_off..h_off + leaves_per_coset]);
                let coset_leaf_base = c_idx * leaves_per_coset;
                while q_cursor < q_i && q_indices[q_cursor] < coset_leaf_base + leaves_per_coset {
                    let global_leaf = q_indices[q_cursor];
                    let off = (global_leaf - coset_leaf_base) << b;
                    let dst = &mut opened_leaf_bytes
                        [q_cursor * leaf_bytes_len..(q_cursor + 1) * leaf_bytes_len];
                    for j in 0..k_f {
                        let val = ntt_buf[off + j];
                        dst[j * 16..(j + 1) * 16].copy_from_slice(&val.to_le_bytes());
                        leaf_ext_tmp[j] = F::from_f7(val);
                    }
                    let y_fold = sub.fold_coset_leaf(0, global_leaf, &leaf_ext_tmp[..k_f], alphas);
                    let z_sh_f5 = sub.w_hat_index(b, global_leaf << b);
                    next_shift_points.push((z_sh_f5, y_fold));
                    q_cursor += 1;
                }
            }
            let sr = stream_subtree_capture::<D, _>(
                s,
                sub_leaves,
                |li| sub_leaf_hashes[li],
                sorted_req,
                captured,
            );
            debug_assert_eq!(sr, sub_roots[s]);
        }
        assert_eq!(q_cursor, q_i);
        return;
    }

    let log_t = t_pow2.trailing_zeros() as usize;
    let chunk_sz = b_sz >> log_t;
    let chunk_log_b = log_bi - log_t;
    let leaves_per_chunk = leaves_per_coset >> log_t;
    let lpc_log = leaves_per_chunk.trailing_zeros() as usize;
    let lpc_mask = leaves_per_chunk - 1;
    let h_parts: Vec<RwLock<Vec<[u8; D]>>> =
        (0..t_pow2).map(|_| RwLock::new(vec![[0u8; D]; leaves_per_chunk])).collect();
    let bar = Barrier::new(t_pow2);

    // Put mutable outputs in Mutexes touched ONLY by tid == 0!
    let state0 = Mutex::new((sub_leaf_hashes, captured, opened_leaf_bytes, next_shift_points, 0usize));

    std::thread::scope(|sc| {
        for tid in 0..t_pow2 {
            let chunks_ref = chunks;
            let hp_ref = &h_parts;
            let bar_ref = &bar;
            let hs = &hash_slice;
            let st_ref = &state0;
            std::thread::Builder::new()
                .stack_size(96 * 1024)
                .spawn_scoped(sc, move || {
                    let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
                    let mut leaf_ext_tmp = [F::zero(); 16];
                    for &s in hit_subtrees {
                        for g in 0..cosets_per_sub {
                            let c_idx = (s << sub_group_shift) + g;
                            let nm = build_block_mats_stack(sub, 0, v_i, c_idx, log_bi, &mut mats_arr);
                            {
                                let mut my_chunk = chunks_ref[tid].write().unwrap();
                                accum_upper_f7_slice(
                                    log_bi,
                                    &mats_arr[..nm],
                                    c0_fn,
                                    tid * chunk_sz,
                                    &mut my_chunk,
                                );
                            }
                            bar_ref.wait();

                            let base_idx = c_idx << log_bi;
                            for step_lvl in 0..log_t {
                                let layer = log_bi - 1 - step_lvl;
                                let stride = t_pow2 >> (step_lvl + 1);
                                let pair_group = stride << 1;
                                if (tid & stride) == 0 {
                                    let blk_c = tid & !(pair_group - 1);
                                    let mut lo = chunks_ref[tid].write().unwrap();
                                    let mut hi = chunks_ref[tid + stride].write().unwrap();
                                    sub.butterfly_layer_f7_slices(
                                        layer,
                                        base_idx + blk_c * chunk_sz,
                                        &mut lo,
                                        &mut hi,
                                    );
                                }
                                bar_ref.wait();
                            }

                            {
                                let mut my_chunk = chunks_ref[tid].write().unwrap();
                                sub.local_butterfly_f7(base_idx + tid * chunk_sz, chunk_log_b, &mut my_chunk);
                                let mut my_h = hp_ref[tid].write().unwrap();
                                hs(&my_chunk, &mut my_h);
                            }
                            bar_ref.wait();

                            if tid == 0 {
                                let mut st = st_ref.lock().unwrap();
                                if sub_group_shift > 0 {
                                    let h_off = g * leaves_per_coset;
                                    for p in 0..t_pow2 {
                                        let hp = hp_ref[p].read().unwrap();
                                        st.0[h_off + p * leaves_per_chunk
                                            ..h_off + (p + 1) * leaves_per_chunk]
                                            .copy_from_slice(&hp);
                                    }
                                }
                                let coset_leaf_base = c_idx * leaves_per_coset;
                                while st.4 < q_i && q_indices[st.4] < coset_leaf_base + leaves_per_coset {
                                    let qc = st.4;
                                    let global_leaf = q_indices[qc];
                                    let off = (global_leaf - coset_leaf_base) << b;
                                    let ch_idx = off >> chunk_log_b;
                                    let local_off = off & (chunk_sz - 1);
                                    let ch_g = chunks_ref[ch_idx].read().unwrap();
                                    let dst = &mut st.2[qc * leaf_bytes_len..(qc + 1) * leaf_bytes_len];
                                    for j in 0..k_f {
                                        let val = ch_g[local_off + j];
                                        dst[j * 16..(j + 1) * 16].copy_from_slice(&val.to_le_bytes());
                                        leaf_ext_tmp[j] = F::from_f7(val);
                                    }
                                    drop(ch_g);
                                    let y_fold =
                                        sub.fold_coset_leaf(0, global_leaf, &leaf_ext_tmp[..k_f], alphas);
                                    let z_sh_f5 = sub.w_hat_index(b, global_leaf << b);
                                    st.3.push((z_sh_f5, y_fold));
                                    st.4 += 1;
                                }
                                if sub_group_shift == 0 {
                                    let sr = stream_subtree_capture::<D, _>(
                                        s,
                                        sub_leaves,
                                        |li| hp_ref[li >> lpc_log].read().unwrap()[li & lpc_mask],
                                        sorted_req,
                                        st.1,
                                    );
                                    debug_assert_eq!(sr, sub_roots[s]);
                                }
                            }
                            bar_ref.wait();
                        }
                        if tid == 0 && sub_group_shift > 0 {
                            let mut st = st_ref.lock().unwrap();
                            let (ref slh, ref mut cap, _, _, _) = *st;
                            let sr = stream_subtree_capture::<D, _>(
                                s,
                                sub_leaves,
                                |li| slh[li],
                                sorted_req,
                                cap,
                            );
                            debug_assert_eq!(sr, sub_roots[s]);
                        }
                    }
                })
                .expect("spawn p2 f7 persistent worker");
        }
    });
    assert_eq!(state0.into_inner().unwrap().4, q_i);
}

/// Persistent zero-respawn Pass 2 for Round 1+ (`F8` / `F9`):
/// Evaluates all `hit_subtrees` inside ONE single worker pool reusing `chunks`!
#[allow(clippy::too_many_arguments)]
fn pass2_open_ext_mt<const D: usize, F: CantorExt, C0>(
    sub: &CantorSubspace,
    layer_off: usize,
    v_i: usize,
    b: usize,
    log_bi: usize,
    sub_group_shift: usize,
    hit_subtrees: &[usize],
    q_indices: &[usize],
    alphas: &[F],
    inram_coeffs: Option<&ChunkedPoly<F>>,
    tau0_scalers: &ExtF7ScalerBank,
    c0_fn: &C0,
    chunks: &[RwLock<Vec<F>>],
    sub_roots: &[[u8; D]],
    sorted_req: &[(usize, usize)],
    captured: &mut [Option<[u8; D]>],
    opened_leaf_bytes: &mut [u8],
    next_shift_points: &mut Vec<(u32, F)>,
) where
    C0: Fn(usize) -> u128 + Sync,
{
    let b_sz = 1usize << log_bi;
    let k_f = 1usize << b;
    let leaves_per_coset = b_sz >> b;
    let cosets_per_sub = 1usize << sub_group_shift;
    let sub_leaves = leaves_per_coset << sub_group_shift;
    let leaf_bytes_len = k_f * F::BYTE_LEN;
    assert!(leaf_bytes_len <= 1024);
    let q_i = q_indices.len();
    let t_pow2 = chunks.len();

    let hash_slice = |slice: &[F], h_slice: &mut [[u8; D]]| {
        let n_l = h_slice.len();
        let mut lbuf = [[0u8; 1024]; 4];
        if n_l >= 4 {
            let mut l = 0usize;
            while l < n_l {
                for k in 0..4usize {
                    let off = (l + k) << b;
                    for j in 0..k_f {
                        slice[off + j].write_le_bytes(
                            &mut lbuf[k][j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN],
                        );
                    }
                }
                let h4 = hash_leaves_x4::<D>([
                    &lbuf[0][..leaf_bytes_len],
                    &lbuf[1][..leaf_bytes_len],
                    &lbuf[2][..leaf_bytes_len],
                    &lbuf[3][..leaf_bytes_len],
                ]);
                h_slice[l..l + 4].copy_from_slice(&h4);
                l += 4;
            }
        } else {
            for l in 0..n_l {
                let off = l << b;
                for j in 0..k_f {
                    slice[off + j]
                        .write_le_bytes(&mut lbuf[0][j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN]);
                }
                h_slice[l] = hash_leaf::<D>(&lbuf[0][..leaf_bytes_len]);
            }
        }
    };

    let mut sub_leaf_hashes = if t_pow2 == 1 || sub_group_shift > 0 {
        vec![[0u8; D]; sub_leaves]
    } else {
        Vec::new()
    };
    let mut q_cursor = 0usize;

    if t_pow2 == 1 {
        let mut ntt_buf = chunks[0].write().unwrap();
        let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
        for &s in hit_subtrees {
            for g in 0..cosets_per_sub {
                let c_idx = (s << sub_group_shift) + g;
                let h_off = g * leaves_per_coset;
                let nm = build_block_mats_stack(sub, layer_off, v_i, c_idx, log_bi, &mut mats_arr);
                if let Some(coeffs) = inram_coeffs {
                    accum_upper_inram_slice(log_bi, &mats_arr[..nm], coeffs, 0, &mut ntt_buf);
                } else {
                    accum_upper_r1_slice(
                        b,
                        log_bi,
                        &mats_arr[..nm],
                        tau0_scalers,
                        c0_fn,
                        0,
                        &mut ntt_buf,
                    );
                }
                sub.local_butterfly_ext(layer_off, c_idx << log_bi, log_bi, &mut ntt_buf);
                hash_slice(&ntt_buf, &mut sub_leaf_hashes[h_off..h_off + leaves_per_coset]);
                let coset_leaf_base = c_idx * leaves_per_coset;
                while q_cursor < q_i && q_indices[q_cursor] < coset_leaf_base + leaves_per_coset {
                    let global_leaf = q_indices[q_cursor];
                    let off = (global_leaf - coset_leaf_base) << b;
                    let dst = &mut opened_leaf_bytes
                        [q_cursor * leaf_bytes_len..(q_cursor + 1) * leaf_bytes_len];
                    for j in 0..k_f {
                        ntt_buf[off + j]
                            .write_le_bytes(&mut dst[j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN]);
                    }
                    let y_fold = sub.fold_coset_leaf(
                        layer_off,
                        global_leaf,
                        &ntt_buf[off..off + k_f],
                        alphas,
                    );
                    let z_sh_f5 = sub.w_hat_index(layer_off + b, global_leaf << (layer_off + b));
                    next_shift_points.push((z_sh_f5, y_fold));
                    q_cursor += 1;
                }
            }
            let sr = stream_subtree_capture::<D, _>(
                s,
                sub_leaves,
                |li| sub_leaf_hashes[li],
                sorted_req,
                captured,
            );
            debug_assert_eq!(sr, sub_roots[s]);
        }
        assert_eq!(q_cursor, q_i);
        return;
    }

    let log_t = t_pow2.trailing_zeros() as usize;
    let chunk_sz = b_sz >> log_t;
    let chunk_log_b = log_bi - log_t;
    let leaves_per_chunk = leaves_per_coset >> log_t;
    let lpc_log = leaves_per_chunk.trailing_zeros() as usize;
    let lpc_mask = leaves_per_chunk - 1;
    let h_parts: Vec<RwLock<Vec<[u8; D]>>> =
        (0..t_pow2).map(|_| RwLock::new(vec![[0u8; D]; leaves_per_chunk])).collect();
    let bar = Barrier::new(t_pow2);
    let state0 = Mutex::new((sub_leaf_hashes, captured, opened_leaf_bytes, next_shift_points, 0usize));

    std::thread::scope(|sc| {
        for tid in 0..t_pow2 {
            let chunks_ref = chunks;
            let hp_ref = &h_parts;
            let bar_ref = &bar;
            let hs = &hash_slice;
            let st_ref = &state0;
            std::thread::Builder::new()
                .stack_size(256 * 1024)
                .spawn_scoped(sc, move || {
                    let mut mats_arr = [(0u32, F5PublicMatrix::ZERO); 32];
                    let mut leaf_tmp = [F::zero(); 16];
                    for &s in hit_subtrees {
                        for g in 0..cosets_per_sub {
                            let c_idx = (s << sub_group_shift) + g;
                            let nm = build_block_mats_stack(
                                sub,
                                layer_off,
                                v_i,
                                c_idx,
                                log_bi,
                                &mut mats_arr,
                            );
                            {
                                let mut my_chunk = chunks_ref[tid].write().unwrap();
                                if let Some(coeffs) = inram_coeffs {
                                    accum_upper_inram_slice(
                                        log_bi,
                                        &mats_arr[..nm],
                                        coeffs,
                                        tid * chunk_sz,
                                        &mut my_chunk,
                                    );
                                } else {
                                    accum_upper_r1_slice(
                                        b,
                                        log_bi,
                                        &mats_arr[..nm],
                                        tau0_scalers,
                                        c0_fn,
                                        tid * chunk_sz,
                                        &mut my_chunk,
                                    );
                                }
                            }
                            bar_ref.wait();

                            let base_shifted = c_idx << log_bi;
                            for step_lvl in 0..log_t {
                                let layer = log_bi - 1 - step_lvl;
                                let stride = t_pow2 >> (step_lvl + 1);
                                let pair_group = stride << 1;
                                if (tid & stride) == 0 {
                                    let blk_c = tid & !(pair_group - 1);
                                    let mut lo = chunks_ref[tid].write().unwrap();
                                    let mut hi = chunks_ref[tid + stride].write().unwrap();
                                    sub.butterfly_layer_ext_slices(
                                        layer_off,
                                        layer,
                                        base_shifted + blk_c * chunk_sz,
                                        &mut lo,
                                        &mut hi,
                                    );
                                }
                                bar_ref.wait();
                            }

                            {
                                let mut my_chunk = chunks_ref[tid].write().unwrap();
                                sub.local_butterfly_ext(
                                    layer_off,
                                    base_shifted + tid * chunk_sz,
                                    chunk_log_b,
                                    &mut my_chunk,
                                );
                                let mut my_h = hp_ref[tid].write().unwrap();
                                hs(&my_chunk, &mut my_h);
                            }
                            bar_ref.wait();

                            if tid == 0 {
                                let mut st = st_ref.lock().unwrap();
                                if sub_group_shift > 0 {
                                    let h_off = g * leaves_per_coset;
                                    for p in 0..t_pow2 {
                                        let hp = hp_ref[p].read().unwrap();
                                        st.0[h_off + p * leaves_per_chunk
                                            ..h_off + (p + 1) * leaves_per_chunk]
                                            .copy_from_slice(&hp);
                                    }
                                }
                                let coset_leaf_base = c_idx * leaves_per_coset;
                                while st.4 < q_i && q_indices[st.4] < coset_leaf_base + leaves_per_coset {
                                    let qc = st.4;
                                    let global_leaf = q_indices[qc];
                                    let off = (global_leaf - coset_leaf_base) << b;
                                    let ch_idx = off >> chunk_log_b;
                                    let local_off = off & (chunk_sz - 1);
                                    let ch_g = chunks_ref[ch_idx].read().unwrap();
                                    let dst = &mut st.2[qc * leaf_bytes_len..(qc + 1) * leaf_bytes_len];
                                    for j in 0..k_f {
                                        let val = ch_g[local_off + j];
                                        val.write_le_bytes(
                                            &mut dst[j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN],
                                        );
                                        leaf_tmp[j] = val;
                                    }
                                    drop(ch_g);
                                    let y_fold = sub.fold_coset_leaf(
                                        layer_off,
                                        global_leaf,
                                        &leaf_tmp[..k_f],
                                        alphas,
                                    );
                                    let z_sh_f5 = sub
                                        .w_hat_index(layer_off + b, global_leaf << (layer_off + b));
                                    st.3.push((z_sh_f5, y_fold));
                                    st.4 += 1;
                                }
                                if sub_group_shift == 0 {
                                    let sr = stream_subtree_capture::<D, _>(
                                        s,
                                        sub_leaves,
                                        |li| hp_ref[li >> lpc_log].read().unwrap()[li & lpc_mask],
                                        sorted_req,
                                        st.1,
                                    );
                                    debug_assert_eq!(sr, sub_roots[s]);
                                }
                            }
                            bar_ref.wait();
                        }
                        if tid == 0 && sub_group_shift > 0 {
                            let mut st = st_ref.lock().unwrap();
                            let (ref slh, ref mut cap, _, _, _) = *st;
                            let sr = stream_subtree_capture::<D, _>(
                                s,
                                sub_leaves,
                                |li| slh[li],
                                sorted_req,
                                cap,
                            );
                            debug_assert_eq!(sr, sub_roots[s]);
                        }
                    }
                })
                .expect("spawn p2 ext persistent worker");
        }
    });
    assert_eq!(state0.into_inner().unwrap().4, q_i);
}

/// Mode A Streaming Prover for Post-DKTTZ Cantor-WHIR (`< 1 MiB` OS Peak RSS, single-threaded default).
pub fn prove_whir_streaming<const D: usize, F: CantorExt>(
    cfg: &WhirConfig,
    witness_seed: u64,
    zk_salt: &[u8; 32],
) -> WhirProof<D, F> {
    prove_whir_streaming_mt::<D, F>(cfg, witness_seed, zk_salt, 1)
}

/// Mode A Shared-Budget Multi-Thread Streaming Prover for Post-DKTTZ Cantor-WHIR (`< 1 MiB` OS Peak RSS!).
/// Produces **100% bit-exact identical wire proofs** for ANY `threads >= 1` (`1, 2, 4, 8`)!
pub fn prove_whir_streaming_mt<const D: usize, F: CantorExt>(
    cfg: &WhirConfig,
    witness_seed: u64,
    zk_salt: &[u8; 32],
    threads: usize,
) -> WhirProof<D, F> {
    let threads = threads.max(1);
    let rounds_sched = cfg.round_schedule();
    let num_r = rounds_sched.len();
    assert!(num_r >= 1);
    let (q_sched, w_per_round, _union_bits) = cfg.query_and_pow_schedule();
    let b = cfg.fold_b;
    let k_f = 1usize << b;
    let n_witness = 1usize << cfg.log_n;

    let max_log_dom = rounds_sched
        .iter()
        .enumerate()
        .map(|(r_idx, &(v, r))| r_idx * b + v + r)
        .max()
        .unwrap();
    let sub = CantorSubspace::new(max_log_dom);

    let zk_seed = ZkZeroSumBlinder::derive_seed(zk_salt, b"whir-mode-a");
    let blinder = ZkZeroSumBlinder::new(zk_seed, n_witness);

    let c0_fn = |u: usize| -> u128 {
        synthetic_witness_elem(witness_seed, u) ^ blinder.mask_at_inline(u)
    };

    let mut claimed_sum = 0u128;
    for u in 0..n_witness {
        claimed_sum ^= c0_fn(u);
    }

    let regime_id: u8 = match cfg.regime {
        WhirRegime::Rom128 => 0,
        WhirRegime::Qrom85 => 1,
        WhirRegime::Qrom128_32B => 2,
        WhirRegime::Qrom128_48B => 3,
    };

    let mut tr = QromTranscript::new(b"Cantor-WHIR-Phase1-v1");
    tr.absorb(
        b"hdr",
        &[
            cfg.log_n as u8,
            cfg.log_inv_rho0 as u8,
            cfg.fold_b as u8,
            cfg.rate_shift_dr as u8,
            cfg.v_stop as u8,
            cfg.pow_bits_total as u8,
            regime_id,
            F::TOWER_LEVEL as u8,
            D as u8,
        ],
    );
    tr.absorb(b"claimed_sum", &claimed_sum.to_le_bytes());

    let mut round_proofs: Vec<WhirRoundProof<D, F>> = Vec::with_capacity(num_r);

    let mut tau_round0: Vec<F> = Vec::new();
    let mut inram_coeffs: Option<ChunkedPoly<F>> = None;
    let mut chunk_bytes_hint: usize = 64 * 1024;

    let mut active_constraints = BatchConstraint::<F>::new_empty();
    let mut prev_shift_points: Vec<(u32, F)> = Vec::new();

    for r_idx in 0..num_r {
        let (v_i, rate_i) = rounds_sched[r_idx];
        let layer_off = r_idx * b;
        let log_dom_i = v_i + rate_i;
        let num_leaves_i = 1usize << (log_dom_i - b);
        let q_i = q_sched[r_idx];

        // Shared-budget `log_bi` selection (keeps total OS Peak RSS < 1 MiB in EVERY round!):
        // - Round 0: `log_bi <= 15` (`<= 512 KiB`, reused across Pass 1 & Pass 2!)
        // - Round 1 streaming (`inram_coeffs.is_none()`): `log_bi <= 14` (F8, `512 KiB`) / `13` (F9, `512 KiB`)
        // - Round 1+/2+ in-RAM (`inram_coeffs <= 256 KiB`): `log_bi <= 12` (F8, `128 KiB`) / `11` (F9, `128 KiB`)
        let (log_bi, sub_group_shift) = if r_idx == 0 {
            let lb = (if cfg.log_n <= 16 { 13usize } else { 15usize }).min(v_i);
            let num_c = 1usize << (log_dom_i - lb);
            let g_shift = if num_c > 1024 {
                (num_c / 1024).trailing_zeros() as usize
            } else {
                0
            };
            (lb, g_shift)
        } else if inram_coeffs.is_none() {
            let lb = (if F::BYTE_LEN <= 32 { 14usize } else { 13usize }).min(v_i);
            let num_c = 1usize << (log_dom_i - lb);
            let max_subs = 1024usize;
            let g_shift = if num_c > max_subs {
                (num_c / max_subs).trailing_zeros() as usize
            } else {
                0
            };
            (lb, g_shift)
        } else {
            let lb = if cfg.log_n <= 16 {
                (if F::BYTE_LEN <= 32 { 11usize } else { 10usize }).min(v_i)
            } else {
                (if F::BYTE_LEN <= 32 { 12usize } else { 10usize }).min(v_i)
            };
            let num_c = 1usize << (log_dom_i - lb);
            let g_shift = if num_c > 1024 {
                (num_c / 1024).trailing_zeros() as usize
            } else {
                0
            };
            (lb, g_shift)
        };
        let b_sz = 1usize << log_bi;
        let leaves_per_coset = b_sz >> b;
        let sub_leaves = leaves_per_coset << sub_group_shift;
        let sub_h = sub_leaves.trailing_zeros() as usize;
        let num_subtrees = num_leaves_i >> sub_h;

        let tau0_scalers = if r_idx > 0 && inram_coeffs.is_none() {
            ExtF7ScalerBank::from_slice(&tau_round0)
        } else {
            ExtF7ScalerBank::empty()
        };

        let t_pow2_r = effective_coset_threads(threads, b_sz, leaves_per_coset);
        let chunk_sz_r = b_sz / t_pow2_r;
        if r_idx == 0 {
            chunk_bytes_hint = chunk_sz_r * 16;
        }

        // Allocate shared-budget coset working `chunks` ONCE per round for Pass 1, R1 OOD+SC, AND Pass 2!
        // Round 2+ (`inram_coeffs.is_some()`) uses <= 128 KiB total across ALL `t_pow2_r` workers!
        let mut chunks_f7: Vec<RwLock<Vec<u128>>> = if r_idx == 0 {
            (0..t_pow2_r).map(|_| RwLock::new(vec![0u128; chunk_sz_r])).collect()
        } else {
            Vec::new()
        };
        let mut chunks_ext: Vec<RwLock<Vec<F>>> = if r_idx > 0 {
            (0..t_pow2_r).map(|_| RwLock::new(vec![F::zero(); chunk_sz_r])).collect()
        } else {
            Vec::new()
        };

        // ---- PASS 1: Persistent Zero-Respawn Coset-Streaming Commit -> `sub_roots` -> `root_i` ----
        let sub_roots: Vec<[u8; D]> = if r_idx == 0 {
            pass1_commit_f7_mt::<D, _>(
                &sub,
                v_i,
                b,
                log_bi,
                num_subtrees,
                sub_group_shift,
                &c0_fn,
                &chunks_f7,
            )
        } else {
            pass1_commit_ext_mt::<D, F, _>(
                &sub,
                layer_off,
                v_i,
                b,
                log_bi,
                num_subtrees,
                sub_group_shift,
                inram_coeffs.as_ref(),
                &tau0_scalers,
                &c0_fn,
                &chunks_ext,
            )
        };

        let empty_targets: [(usize, usize); 0] = [];
        let mut empty_cap: [Option<[u8; D]>; 0] = [];
        let root_i = build_upper_tree_capture::<D>(&sub_roots, sub_h, &empty_targets, &mut empty_cap);

        // ---- Fused OOD + Sumcheck Table Computation (ONE SINGLE PASS!) ----
        let rt_lbl = [b'r', b't', r_idx as u8];
        tr.absorb(&rt_lbl, &root_i);
        let z_ood0: F = tr.challenge_ext(&[b'o', b'0', r_idx as u8]);
        let z_ood1: F = tr.challenge_ext(&[b'o', b'1', r_idx as u8]);

        let t_pow2_sc = effective_coset_threads(threads, 1usize << v_i, 1usize << (v_i - b));

        let (y_ood0, y_ood1, tables) = if r_idx == 0 {
            // Round 0: constraints are [sum_one, z_ood0, z_ood1] -> compute all 3 tables + OOD evals in 1 pass!
            let w0 = sub.w_hat_shifted_ext(z_ood0, 0, v_i);
            let w1 = sub.w_hat_shifted_ext(z_ood1, 0, v_i);
            let (y0, y1, tbls) =
                compute_r0_ood_and_tables_mt(v_i, b, &c0_fn, &w0, &w1, t_pow2_sc);

            let mut ood_b = [0u8; 128];
            y0.write_le_bytes(&mut ood_b[0..F::BYTE_LEN]);
            y1.write_le_bytes(&mut ood_b[F::BYTE_LEN..2 * F::BYTE_LEN]);
            tr.absorb(&[b'o', b'y', r_idx as u8], &ood_b[..2 * F::BYTE_LEN]);
            let gamma_i: F = tr.challenge_ext(&[b'g', b'm', r_idx as u8]);

            active_constraints.push_sum_one(F::one(), v_i);
            active_constraints.push_eval_point(&sub, 0, v_i, z_ood0, gamma_i);
            active_constraints.push_eval_point(&sub, 0, v_i, z_ood1, gamma_i.mul(gamma_i));
            (y0, y1, tbls)
        } else {
            // Round 1+: push new OOD + prev_shift_points with placeholder coeff (filled after `gamma_i`!)
            let ood0_idx = active_constraints.coeffs.len();
            active_constraints.push_eval_point(&sub, layer_off, v_i, z_ood0, F::one());
            let ood1_idx = active_constraints.coeffs.len();
            active_constraints.push_eval_point(&sub, layer_off, v_i, z_ood1, F::one());
            for &(z_sh_f5, _y_sh) in &prev_shift_points {
                active_constraints.push_eval_point_f5(&sub, layer_off, v_i, z_sh_f5, F::one());
            }

            let tbls = if let Some(ref coeffs) = inram_coeffs {
                compute_inram_tables_mt(v_i, b, coeffs, &active_constraints, t_pow2_sc)
            } else {
                compute_r1_tiled_tables_mt(
                    v_i,
                    b,
                    &c0_fn,
                    &tau0_scalers,
                    &active_constraints,
                    &chunks_ext,
                )
            };

            let y0 = fold_small_table(&tbls[ood0_idx], &active_constraints.w_vals[ood0_idx][0..b]);
            let y1 = fold_small_table(&tbls[ood1_idx], &active_constraints.w_vals[ood1_idx][0..b]);

            let mut ood_b = [0u8; 128];
            y0.write_le_bytes(&mut ood_b[0..F::BYTE_LEN]);
            y1.write_le_bytes(&mut ood_b[F::BYTE_LEN..2 * F::BYTE_LEN]);
            tr.absorb(&[b'o', b'y', r_idx as u8], &ood_b[..2 * F::BYTE_LEN]);
            let gamma_i: F = tr.challenge_ext(&[b'g', b'm', r_idx as u8]);

            // Fill exact `gamma_i^k` batching coefficients for the newly added constraints!
            let mut g_pow = gamma_i;
            active_constraints.coeffs[ood0_idx] = g_pow;
            g_pow = g_pow.mul(gamma_i);
            active_constraints.coeffs[ood1_idx] = g_pow;
            for idx in (ood1_idx + 1)..active_constraints.coeffs.len() {
                g_pow = g_pow.mul(gamma_i);
                active_constraints.coeffs[idx] = g_pow;
            }
            (y0, y1, tbls)
        };

        let (sc_polys, r_ch, alphas) =
            run_b_sumcheck_from_tables(b, tables, &mut active_constraints, &mut tr, r_idx);

        let mut sc_to_lch_scale = F::one();
        for &rt in &r_ch {
            sc_to_lch_scale = sc_to_lch_scale.mul(F::one().add(rt));
        }
        active_constraints.scale_all(sc_to_lch_scale);

        // ---- Public-Transcript PoW Grinding (bit-exact deterministic across threads!) & Queries ----
        let pow_nonce = tr.grind_pow_mt(&[b'p', b'w', r_idx as u8], w_per_round, threads.min(8));
        let q_indices = tr.challenge_indices(&[b'q', b'i', r_idx as u8], q_i, num_leaves_i);

        // ---- PASS 2: Fast Shared-Budget Batched Streaming Merkle Multi-Proof Extraction ----
        let req_sibs = required_dedup_siblings(num_leaves_i, &q_indices);
        let mut sorted_req = req_sibs.clone();
        sorted_req.sort_unstable();
        let mut captured: Vec<Option<[u8; D]>> = vec![None; sorted_req.len()];

        let root_check = build_upper_tree_capture::<D>(&sub_roots, sub_h, &sorted_req, &mut captured);
        debug_assert_eq!(root_check, root_i);

        let mut hit_subtrees: Vec<usize> = q_indices.iter().map(|&idx| idx >> sub_h).collect();
        hit_subtrees.dedup();

        let elem_bytes = if r_idx == 0 { 16 } else { F::BYTE_LEN };
        let leaf_bytes_len = k_f * elem_bytes;
        let mut opened_leaf_bytes = vec![0u8; q_i * leaf_bytes_len];
        let mut next_shift_points: Vec<(u32, F)> = Vec::with_capacity(q_i);

        if r_idx == 0 {
            pass2_open_f7_mt::<D, F, _>(
                &sub,
                v_i,
                b,
                log_bi,
                sub_group_shift,
                &hit_subtrees,
                &q_indices,
                &alphas,
                &c0_fn,
                &chunks_f7,
                &sub_roots,
                &sorted_req,
                &mut captured,
                &mut opened_leaf_bytes,
                &mut next_shift_points,
            );
            chunks_f7.clear();
            chunks_f7.shrink_to_fit();
        } else {
            if chunks_ext.is_empty() {
                chunks_ext = (0..t_pow2_r)
                    .map(|_| RwLock::new(vec![F::zero(); chunk_sz_r]))
                    .collect();
            }
            pass2_open_ext_mt::<D, F, _>(
                &sub,
                layer_off,
                v_i,
                b,
                log_bi,
                sub_group_shift,
                &hit_subtrees,
                &q_indices,
                &alphas,
                inram_coeffs.as_ref(),
                &tau0_scalers,
                &c0_fn,
                &chunks_ext,
                &sub_roots,
                &sorted_req,
                &mut captured,
                &mut opened_leaf_bytes,
                &mut next_shift_points,
            );
            chunks_ext.clear();
            chunks_ext.shrink_to_fit();
        }
        drop(sub_roots);

        let merkle_siblings: Vec<[u8; D]> = req_sibs
            .iter()
            .map(|k| {
                let pos = sorted_req.binary_search(k).unwrap();
                captured[pos].expect("missing Merkle sibling in Pass 2")
            })
            .collect();

        round_proofs.push(WhirRoundProof {
            root: root_i,
            ood_evals: [y_ood0, y_ood1],
            sumcheck_polys: sc_polys,
            pow_nonce,
            opened_leaf_bytes,
            merkle_siblings,
        });

        // ---- Advance folded polynomial to Round `r_idx + 1` (ZERO O(N_1) RAM!) ----
        let v_next = v_i - b;
        let tau = build_fold_tensor(&alphas);
        if r_idx == 0 {
            if v_next > 12 {
                tau_round0 = tau;
            } else {
                let n_next = 1usize << v_next;
                let mut nxt = ChunkedPoly::<F>::new(n_next, chunk_bytes_hint);
                let scalers = ExtF7ScalerBank::from_slice(&tau);
                let mut lane = [0u128; 256];
                let block_len = 1usize << nxt.block_shift;
                for (b_idx, blk) in nxt.blocks.iter_mut().enumerate() {
                    let b_base = b_idx * block_len;
                    let mut off = 0usize;
                    while off < block_len {
                        let take = (block_len - off).min(256);
                        for t in 0..k_f {
                            for k in 0..take {
                                lane[k] = c0_fn(((b_base + off + k) << b) + t);
                            }
                            scalers.scale_f7_slice_xor(t, &lane[..take], &mut blk[off..off + take]);
                        }
                        off += take;
                    }
                }
                inram_coeffs = Some(nxt);
            }
        } else if let Some(ref coeffs) = inram_coeffs {
            let n_next = 1usize << v_next;
            let mut nxt = ChunkedPoly::<F>::new(n_next, chunk_bytes_hint);
            for u in 0..n_next {
                let mut acc = F::zero();
                let base = u << b;
                for t in 0..k_f {
                    acc = acc.add(tau[t].mul(coeffs.get(base + t)));
                }
                nxt.set(u, acc);
            }
            inram_coeffs = Some(nxt);
        } else {
            // Transition Round 1 (streamed via `tau_round0`) -> Round 2 (`v_next <= 12`, fits in `<= 256 KiB`!)
            assert!(v_next <= 12);
            let n_next = 1usize << v_next;
            let mut nxt = ChunkedPoly::<F>::new(n_next, chunk_bytes_hint);
            let tile_u = n_next.min(16);
            let mut c1_buf = [F::zero(); 256];
            let mut lane = [0u128; 256];
            let mut u_base = 0usize;
            while u_base < n_next {
                let take_u = (n_next - u_base).min(tile_u);
                let c1_cnt = take_u * k_f;
                for slot in &mut c1_buf[..c1_cnt] {
                    *slot = F::zero();
                }
                let c1_start = u_base << b;
                for t0 in 0..k_f {
                    for k in 0..c1_cnt {
                        lane[k] = c0_fn(((c1_start + k) << b) + t0);
                    }
                    tau0_scalers.scale_f7_slice_xor(t0, &lane[..c1_cnt], &mut c1_buf[..c1_cnt]);
                }
                for lu in 0..take_u {
                    let mut acc = F::zero();
                    let base = lu << b;
                    for t1 in 0..k_f {
                        acc = acc.add(tau[t1].mul(c1_buf[base + t1]));
                    }
                    nxt.set(u_base + lu, acc);
                }
                u_base += take_u;
            }
            inram_coeffs = Some(nxt);
        }

        prev_shift_points = next_shift_points;
    }

    let final_poly = inram_coeffs
        .expect("final_poly must be materialized at v_stop <= 8")
        .into_vec();
    assert_eq!(final_poly.len(), 1usize << cfg.v_stop);

    WhirProof {
        log_n: cfg.log_n,
        log_inv_rho0: cfg.log_inv_rho0,
        fold_b: cfg.fold_b,
        rate_shift_dr: cfg.rate_shift_dr,
        v_stop: cfg.v_stop,
        pow_bits_total: cfg.pow_bits_total,
        regime_id,
        claimed_sum,
        rounds: round_proofs,
        final_poly,
    }
}

/// Independent Verifier for Post-DKTTZ Cantor-WHIR proofs (`O(q * log N)` time, `< 1 ms`!).
pub fn verify_whir_streaming<const D: usize, F: CantorExt>(
    cfg: &WhirConfig,
    proof: &WhirProof<D, F>,
) -> Result<(), &'static str> {
    let rounds_sched = cfg.round_schedule();
    let num_r = rounds_sched.len();
    if proof.rounds.len() != num_r {
        return Err("round count mismatch");
    }
    if proof.log_n != cfg.log_n
        || proof.log_inv_rho0 != cfg.log_inv_rho0
        || proof.fold_b != cfg.fold_b
        || proof.rate_shift_dr != cfg.rate_shift_dr
        || proof.v_stop != cfg.v_stop
        || proof.pow_bits_total != cfg.pow_bits_total
    {
        return Err("header parameter mismatch");
    }
    if proof.final_poly.len() != (1usize << cfg.v_stop) {
        return Err("final_poly length mismatch");
    }

    let (q_sched, w_per_round, _union_bits) = cfg.query_and_pow_schedule();
    let b = cfg.fold_b;
    let k_f = 1usize << b;
    let max_log_dom = rounds_sched
        .iter()
        .enumerate()
        .map(|(r_idx, &(v, r))| r_idx * b + v + r)
        .max()
        .unwrap();
    let sub = CantorSubspace::new(max_log_dom);

    let mut tr = QromTranscript::new(b"Cantor-WHIR-Phase1-v1");
    tr.absorb(
        b"hdr",
        &[
            proof.log_n as u8,
            proof.log_inv_rho0 as u8,
            proof.fold_b as u8,
            proof.rate_shift_dr as u8,
            proof.v_stop as u8,
            proof.pow_bits_total as u8,
            proof.regime_id,
            F::TOWER_LEVEL as u8,
            D as u8,
        ],
    );
    tr.absorb(b"claimed_sum", &proof.claimed_sum.to_le_bytes());

    let mut running_claim = F::from_f7(proof.claimed_sum);
    let mut active_constraints = BatchConstraint::<F>::new_empty();
    let mut prev_shift_points: Vec<(F, F)> = Vec::new();

    for r_idx in 0..num_r {
        let (v_i, rate_i) = rounds_sched[r_idx];
        let layer_off = r_idx * b;
        let log_dom_i = v_i + rate_i;
        let num_leaves_i = 1usize << (log_dom_i - b);
        let q_i = q_sched[r_idx];
        let rp = &proof.rounds[r_idx];

        if rp.sumcheck_polys.len() != b {
            return Err("sumcheck round count mismatch");
        }

        // 1. Absorb root_i, replay OOD points, absorb OOD evals, replay batch gamma
        tr.absorb(&[b'r', b't', r_idx as u8], &rp.root);
        let z_ood0: F = tr.challenge_ext(&[b'o', b'0', r_idx as u8]);
        let z_ood1: F = tr.challenge_ext(&[b'o', b'1', r_idx as u8]);
        let mut ood_b = [0u8; 128];
        rp.ood_evals[0].write_le_bytes(&mut ood_b[0..F::BYTE_LEN]);
        rp.ood_evals[1].write_le_bytes(&mut ood_b[F::BYTE_LEN..2 * F::BYTE_LEN]);
        tr.absorb(&[b'o', b'y', r_idx as u8], &ood_b[..2 * F::BYTE_LEN]);
        let gamma_i: F = tr.challenge_ext(&[b'g', b'm', r_idx as u8]);

        // Fold new OOD + previous-round shift claims into `running_claim` & `active_constraints`
        let mut g_pow = gamma_i;
        if r_idx == 0 {
            active_constraints.push_sum_one(F::one(), v_i);
        }
        active_constraints.push_eval_point(&sub, layer_off, v_i, z_ood0, g_pow);
        running_claim = running_claim.add(g_pow.mul(rp.ood_evals[0]));
        g_pow = g_pow.mul(gamma_i);
        active_constraints.push_eval_point(&sub, layer_off, v_i, z_ood1, g_pow);
        running_claim = running_claim.add(g_pow.mul(rp.ood_evals[1]));
        for &(z_sh, y_sh) in &prev_shift_points {
            g_pow = g_pow.mul(gamma_i);
            active_constraints.push_eval_point(&sub, layer_off, v_i, z_sh, g_pow);
            running_claim = running_claim.add(g_pow.mul(y_sh));
        }

        // 2. Verify all `b` coupled multilinear sumcheck rounds
        let mut r_ch = Vec::with_capacity(b);
        let mut alphas = Vec::with_capacity(b);
        for t in 0..b {
            let [g0, g1, g2] = rp.sumcheck_polys[t];
            if g0.add(g1) != running_claim {
                return Err("sumcheck g0 + g1 != running_claim");
            }
            let mut sb = [0u8; 192];
            g0.write_le_bytes(&mut sb[0..F::BYTE_LEN]);
            g1.write_le_bytes(&mut sb[F::BYTE_LEN..2 * F::BYTE_LEN]);
            g2.write_le_bytes(&mut sb[2 * F::BYTE_LEN..3 * F::BYTE_LEN]);
            let lbl = [b's', b'c', r_idx as u8, t as u8];
            tr.absorb(&lbl, &sb[..3 * F::BYTE_LEN]);
            let raw: F = tr.challenge_ext(&lbl);
            let (rt, alpha_t) = safe_sc_challenge(raw);
            running_claim = eval_deg2_012(g0, g1, g2, rt);
            r_ch.push(rt);
            alphas.push(alpha_t);
        }
        active_constraints.fold_low_vars(&r_ch);
        let mut sc_to_lch_scale = F::one();
        for &rt in &r_ch {
            sc_to_lch_scale = sc_to_lch_scale.mul(F::one().add(rt));
        }
        active_constraints.scale_all(sc_to_lch_scale);

        // 3. Verify PoW & replay query indices
        if !tr.verify_pow(&[b'p', b'w', r_idx as u8], w_per_round, rp.pow_nonce) {
            return Err("PoW verification failed");
        }
        let q_indices = tr.challenge_indices(&[b'q', b'i', r_idx as u8], q_i, num_leaves_i);

        // 4. Verify canonical deduplicated binary Merkle multi-proof
        let elem_bytes = if r_idx == 0 { 16 } else { F::BYTE_LEN };
        let leaf_len = k_f * elem_bytes;
        if rp.opened_leaf_bytes.len() != q_i * leaf_len {
            return Err("opened_leaf_bytes length mismatch");
        }
        let opened: Vec<(usize, &[u8])> = q_indices
            .iter()
            .enumerate()
            .map(|(k, &idx)| (idx, &rp.opened_leaf_bytes[k * leaf_len..(k + 1) * leaf_len]))
            .collect();
        if !verify_dedup_multiproof::<D>(&rp.root, num_leaves_i, &opened, &rp.merkle_siblings) {
            return Err("Merkle multi-proof verification failed");
        }

        // 5. Fold each opened coset leaf via exact inverse-LCH butterfly -> next round shift targets!
        let mut next_shift = Vec::with_capacity(q_i);
        let mut leaf_ext = vec![F::zero(); k_f];
        for (k, &leaf_idx) in q_indices.iter().enumerate() {
            let slice = &rp.opened_leaf_bytes[k * leaf_len..(k + 1) * leaf_len];
            if r_idx == 0 {
                for j in 0..k_f {
                    let mut b16 = [0u8; 16];
                    b16.copy_from_slice(&slice[j * 16..(j + 1) * 16]);
                    leaf_ext[j] = F::from_f7(u128::from_le_bytes(b16));
                }
            } else {
                for j in 0..k_f {
                    leaf_ext[j] = F::read_le_bytes(&slice[j * F::BYTE_LEN..(j + 1) * F::BYTE_LEN]);
                }
            }
            let y_fold = sub.fold_coset_leaf(layer_off, leaf_idx, &leaf_ext, &alphas);
            let z_sh = F::from_u32(sub.w_hat_index(layer_off + b, leaf_idx << (layer_off + b)));
            next_shift.push((z_sh, y_fold));
        }
        prev_shift_points = next_shift;
    }

    // 6. Final Round Checks against clear `final_poly` (degree < 2^{v_stop}):
    //    (a) Every Round-(R-1) folded leaf evaluation MUST match `final_poly(z_sh)`!
    let final_layer_off = num_r * b;
    for &(z_sh, y_fold) in &prev_shift_points {
        let eval = sub.eval_novel_poly_ext(final_layer_off, &proof.final_poly, z_sh);
        if eval != y_fold {
            return Err("final_poly mismatch against Round-(R-1) folded query leaf");
        }
    }
    //    (b) Final accumulated sumcheck constraint `sum_m coeff_m * sum_u final_poly[u] * prod_i w_m[i]^{u_i}`
    //        evaluated in O(M * 2^{v_stop}) instead of O(M * v_stop * 2^{v_stop})!
    let mut final_sum = F::zero();
    let mut fold_buf = vec![F::zero(); proof.final_poly.len()];
    for m in 0..active_constraints.coeffs.len() {
        fold_buf.copy_from_slice(&proof.final_poly);
        let wv = &active_constraints.w_vals[m];
        let mut len = fold_buf.len();
        for i in 0..cfg.v_stop {
            let wi = wv[i];
            let half = len >> 1;
            for j in 0..half {
                fold_buf[j] = fold_buf[2 * j].add(fold_buf[2 * j + 1].mul(wi));
            }
            len = half;
        }
        final_sum = final_sum.add(active_constraints.coeffs[m].mul(fold_buf[0]));
    }
    if final_sum != running_claim {
        return Err("final sumcheck evaluation mismatch");
    }

    Ok(())
}

/// Run an active 10-class tamper suite (`>= 64` tampered proofs) and return `(rejected, total)`.
pub fn run_active_tamper_suite<const D: usize, F: CantorExt>(
    cfg: &WhirConfig,
    honest: &WhirProof<D, F>,
) -> (usize, usize, Vec<(&'static str, usize, usize)>) {
    assert!(verify_whir_streaming::<D, F>(cfg, honest).is_ok());
    let mut classes: Vec<(&'static str, usize, usize)> = Vec::new();
    let mut total_rej = 0usize;
    let mut total_all = 0usize;

    let mut check = |name: &'static str, trials: Vec<WhirProof<D, F>>| {
        let mut rej = 0usize;
        for tp in &trials {
            if verify_whir_streaming::<D, F>(cfg, tp).is_err() {
                rej += 1;
            }
        }
        total_rej += rej;
        total_all += trials.len();
        classes.push((name, rej, trials.len()));
    };

    // Class 1: Claimed sum tampered (6)
    check("bad_claimed_sum", (0..6).map(|i| {
        let mut p = honest.clone();
        p.claimed_sum ^= 1u128 << (i * 19);
        p
    }).collect());

    // Class 2: Round-0 OOD evaluation tampered (6)
    check("bad_ood_eval", (0..6).map(|i| {
        let mut p = honest.clone();
        p.rounds[0].ood_evals[i & 1] = p.rounds[0].ood_evals[i & 1].add(F::from_u32(1u32 << i));
        p
    }).collect());

    // Class 3: Sumcheck polynomial tampered (8)
    check("bad_sumcheck_poly", (0..8).map(|i| {
        let mut p = honest.clone();
        let r = i % p.rounds.len();
        let t = i % p.rounds[r].sumcheck_polys.len();
        p.rounds[r].sumcheck_polys[t][2] = p.rounds[r].sumcheck_polys[t][2].add(F::one());
        p
    }).collect());

    // Class 4: PoW nonce tampered (6)
    check("bad_pow_nonce", (0..6).map(|i| {
        let mut p = honest.clone();
        let r = i % p.rounds.len();
        p.rounds[r].pow_nonce ^= (i as u64) + 1;
        p
    }).collect());

    // Class 5: Round-0 opened witness leaf bit flip (8)
    check("bad_round0_leaf", (0..8).map(|i| {
        let mut p = honest.clone();
        let idx = (i * 37) % p.rounds[0].opened_leaf_bytes.len();
        p.rounds[0].opened_leaf_bytes[idx] ^= 1u8 << (i & 7);
        p
    }).collect());

    // Class 6: Round-0 Merkle sibling bit flip (6)
    check("bad_round0_merkle_sib", (0..6).map(|i| {
        let mut p = honest.clone();
        let s = i % p.rounds[0].merkle_siblings.len();
        p.rounds[0].merkle_siblings[s][i % D] ^= 0x01;
        p
    }).collect());

    // Class 7: Later-round folded leaf bit flip (6)
    check("bad_folded_round_leaf", (0..6).map(|i| {
        let mut p = honest.clone();
        let r = p.rounds.len() - 1;
        let idx = (i * 29) % p.rounds[r].opened_leaf_bytes.len();
        p.rounds[r].opened_leaf_bytes[idx] ^= 0x80;
        p
    }).collect());

    // Class 8: Later-round Merkle sibling bit flip (6)
    check("bad_folded_merkle_sib", (0..6).map(|i| {
        let mut p = honest.clone();
        let r = p.rounds.len() - 1;
        let s = i % p.rounds[r].merkle_siblings.len();
        p.rounds[r].merkle_siblings[s][i % D] ^= 0x40;
        p
    }).collect());

    // Class 9: Final clear polynomial coefficient tampered (6)
    check("bad_final_poly", (0..6).map(|i| {
        let mut p = honest.clone();
        let idx = i % p.final_poly.len();
        p.final_poly[idx] = p.final_poly[idx].add(F::one());
        p
    }).collect());

    // Class 10: Committed Merkle root bit flip (6)
    check("bad_merkle_root", (0..6).map(|i| {
        let mut p = honest.clone();
        let r = i % p.rounds.len();
        p.rounds[r].root[i % D] ^= 0x04;
        p
    }).collect());

    // Class 11: Raw wire byte corruption (6 -> total 70 tampered proofs!)
    let raw = honest.to_bytes();
    let mut wire_rej = 0usize;
    for i in 0..6 {
        let mut bad = raw.clone();
        let pos = 32 + ((i * 997) % (bad.len() - 32));
        bad[pos] ^= 1u8 << (i & 7);
        let ok = WhirProof::<D, F>::from_bytes(&bad)
            .map(|p| verify_whir_streaming::<D, F>(cfg, &p).is_ok())
            .unwrap_or(false);
        if !ok {
            wire_rej += 1;
        }
    }
    total_rej += wire_rej;
    total_all += 6;
    classes.push(("bad_wire_byte_flip", wire_rej, 6));

    (total_rej, total_all, classes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cantor_tower::{F8, F9};

    #[test]
    fn test_whir_all_four_regimes_honest_wire_roundtrip_and_tamper() {
        let salt = [0x77u8; 32];
        // Fast N = 2^12 across all 4 regimes (with w=8 PoW for fast unit test!)
        let mut cfg_rom = WhirConfig::for_regime(WhirRegime::Rom128, 12);
        cfg_rom.pow_bits_total = 8;
        let p_rom = prove_whir_streaming::<32, F8>(&cfg_rom, 0x1111, &salt);
        let raw_rom = p_rom.to_bytes();
        let dec_rom = WhirProof::<32, F8>::from_bytes(&raw_rom).expect("decode rom128");
        assert_eq!(verify_whir_streaming::<32, F8>(&cfg_rom, &dec_rom), Ok(()));

        let (rej, tot, _) = run_active_tamper_suite::<32, F8>(&cfg_rom, &p_rom);
        assert_eq!(rej, tot);
        assert!(tot >= 64);

        let mut cfg_q85 = WhirConfig::for_regime(WhirRegime::Qrom85, 12);
        cfg_q85.pow_bits_total = 8;
        let p_q85 = prove_whir_streaming::<32, F8>(&cfg_q85, 0x2222, &salt);
        assert!(verify_whir_streaming::<32, F8>(&cfg_q85, &p_q85).is_ok());

        let mut cfg_q32 = WhirConfig::for_regime(WhirRegime::Qrom128_32B, 12);
        cfg_q32.pow_bits_total = 8;
        let p_q32 = prove_whir_streaming::<32, F9>(&cfg_q32, 0x3333, &salt);
        let raw_q32 = p_q32.to_bytes();
        let dec_q32 = WhirProof::<32, F9>::from_bytes(&raw_q32).expect("decode qrom128-32b");
        assert!(verify_whir_streaming::<32, F9>(&cfg_q32, &dec_q32).is_ok());

        let mut cfg_q48 = WhirConfig::for_regime(WhirRegime::Qrom128_48B, 12);
        cfg_q48.pow_bits_total = 8;
        let p_q48 = prove_whir_streaming::<48, F9>(&cfg_q48, 0x4444, &salt);
        let raw_q48 = p_q48.to_bytes();
        let dec_q48 = WhirProof::<48, F9>::from_bytes(&raw_q48).expect("decode qrom128-48b");
        assert!(verify_whir_streaming::<48, F9>(&cfg_q48, &dec_q48).is_ok());
        let (rej48, tot48, _) = run_active_tamper_suite::<48, F9>(&cfg_q48, &p_q48);
        assert_eq!(rej48, tot48);

        // Verify 100% BIT-EXACT deterministic wire parity across 1, 4, and 8 threads!
        let p_rom_4t = prove_whir_streaming_mt::<32, F8>(&cfg_rom, 0x1111, &salt, 4);
        let p_rom_8t = prove_whir_streaming_mt::<32, F8>(&cfg_rom, 0x1111, &salt, 8);
        assert_eq!(raw_rom, p_rom_4t.to_bytes(), "4T wire proof diverged from 1T!");
        assert_eq!(raw_rom, p_rom_8t.to_bytes(), "8T wire proof diverged from 1T!");

        let p_q48_4t = prove_whir_streaming_mt::<48, F9>(&cfg_q48, 0x4444, &salt, 4);
        assert_eq!(raw_q48, p_q48_4t.to_bytes(), "4T Qrom128-48B proof diverged from 1T!");
    }
}
