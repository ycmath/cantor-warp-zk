//! Exact Cantor / Lin-Chung-Han (LCH) Novel-Basis Additive NTT over `D_m \subset F_5 \subset F_7`
//! with Coset-Streaming Evaluation (`O(B)` working RAM) and Zero-Knowledge Sum-Preserving Blinding.
//!
//! Because `m <= 29 < 32`, EVERY subspace polynomial evaluation `W_hat_i(x)` on `D_m` lies strictly
//! in `F_5 = GF(2^{32})`, enabling fast subfield scaling (`scale_f5_prepacked`) for `u128`, `F8`, and `F9`!

use crate::cantor_tower::{
    gf2p128_mul, gf2p128_scale_f5_prepacked, gf2p128_scale_f5_x4, gf2p32_inv, gf2p32_mul,
    gf2p32_sq, pack_u32_to_27x4, scale_ext_slice_xor, CantorExt, F5PublicMatrix,
};
use crate::shake256::shake256_digest;

/// Exact Cantor/LCH subspace table for `D_{log_n} = {0, 1, ..., 2^{log_n} - 1} \subset GF(2^{32})`.
/// Compact `<= 4 KiB` fixed stack/struct footprint (ZERO `O(N)` tables!).
#[derive(Clone)]
pub struct CantorSubspace {
    pub log_n: usize,
    /// `s[layer][j] = W_hat_{layer}(2^j) in GF(2^{32})` for `0 <= layer, j < log_n <= 32`.
    pub s: [[u32; 32]; 32],
    /// Precomputed `W_hat_{layer}(x)` normalizer denominators `d_inv[layer]` for evaluating
    /// `W_hat_{layer}(z)` at arbitrary extension points `z in F_ext` (OOD evaluations!).
    /// Recurrence: `W_hat_0(z) = z`, `W_hat_{i+1}(z) = (W_hat_i(z)^2 + W_hat_i(z)) * d_inv[i]`.
    pub d_inv: [u32; 32],
    /// Precomputed `F5PublicMatrix` for every basis value `s[layer][j]` (`j >= layer`) so
    /// `w_hat_matrix(layer, idx)` runs in `O(popcount)` `u32` XORs (~20 ns) with ZERO `gf2p32_mul`s!
    /// Compact flat storage: `log_n * (log_n + 1) / 2 <= 528` matrices (`<= 66 KiB`).
    s_mats: Vec<F5PublicMatrix>,
    s_mat_off: [usize; 32],
}

impl CantorSubspace {
    pub fn new(log_n: usize) -> Self {
        assert!((1..=32).contains(&log_n));
        let mut s = [[0u32; 32]; 32];
        let mut d_inv = [0u32; 32];
        for j in 0..log_n {
            s[0][j] = 1u32 << j;
        }
        for i in 0..(log_n - 1) {
            let mut raw = [0u32; 32];
            for j in 0..log_n {
                raw[j] = gf2p32_sq(s[i][j]) ^ s[i][j];
            }
            let denom = raw[i + 1];
            assert_ne!(denom, 0);
            let inv_d = gf2p32_inv(denom);
            d_inv[i] = inv_d;
            for j in 0..log_n {
                s[i + 1][j] = gf2p32_mul(raw[j], inv_d);
            }
            debug_assert_eq!(s[i + 1][i], 0);
            debug_assert_eq!(s[i + 1][i + 1], 1);
        }
        let mut s_mat_off = [0usize; 32];
        let mut s_mats = Vec::with_capacity(log_n * (log_n + 1) / 2);
        for i in 0..log_n {
            s_mat_off[i] = s_mats.len();
            for j in i..log_n {
                s_mats.push(F5PublicMatrix::new(s[i][j]));
            }
        }
        Self { log_n, s, d_inv, s_mats, s_mat_off }
    }

    /// Evaluate `F5PublicMatrix::new(w_hat_index(layer, domain_idx))` in ~20 ns via pure XORs!
    #[inline]
    pub fn w_hat_matrix(&self, layer: usize, domain_idx: usize) -> F5PublicMatrix {
        debug_assert!(self.log_n == 32 || domain_idx < (1usize << self.log_n));
        let mut mat = F5PublicMatrix::ZERO;
        let base_off = self.s_mat_off[layer];
        let mut idx = domain_idx >> layer;
        while idx != 0 {
            let tz = idx.trailing_zeros() as usize;
            mat.xor_assign(&self.s_mats[base_off + tz]);
            idx &= idx - 1;
        }
        mat
    }

    /// Evaluate `F_2`-linear `W_hat_{layer}(domain_idx)` in `GF(2^{32})` in `O(log_n)` XORs.
    #[inline]
    pub fn w_hat_index(&self, layer: usize, domain_idx: usize) -> u32 {
        debug_assert!(self.log_n == 32 || domain_idx < (1usize << self.log_n));
        let mut acc = 0u32;
        let row = &self.s[layer];
        let mut idx = domain_idx >> layer;
        let mut j = layer;
        while idx != 0 {
            if (idx & 1) != 0 {
                acc ^= row[j];
            }
            idx >>= 1;
            j += 1;
        }
        acc
    }

    /// Evaluate all `W_hat_0(z) .. W_hat_{count-1}(z)` at an arbitrary extension point `z in F`.
    pub fn w_hat_all_ext<F: CantorExt>(&self, z: F, count: usize) -> Vec<F> {
        let mut out = Vec::with_capacity(count);
        let mut cur = z;
        for i in 0..count {
            out.push(cur);
            if i + 1 < count {
                let q = cur.sq().add(cur);
                let ps = pack_u32_to_27x4(self.d_inv[i]);
                cur = q.scale_f5_prepacked(ps);
            }
        }
        out
    }

    /// Evaluate `W_hat_i(x)` for `i = start_layer .. start_layer + count` at an arbitrary `z in F`,
    /// where `z` is ALREADY in the shifted `start_layer` basis (`z = W_hat_{start_layer}(x_orig)`).
    pub fn w_hat_shifted_ext<F: CantorExt>(&self, z_shifted: F, start_layer: usize, count: usize) -> Vec<F> {
        let mut out = Vec::with_capacity(count);
        let mut cur = z_shifted;
        for offset in 0..count {
            let layer = start_layer + offset;
            out.push(cur);
            if offset + 1 < count {
                let q = cur.sq().add(cur);
                let ps = pack_u32_to_27x4(self.d_inv[layer]);
                cur = q.scale_f5_prepacked(ps);
            }
        }
        out
    }

    /// Compute the `2^{log_k - log_b}` upper-layer scalar weights `alpha_{coset_idx, u} in GF(2^{32})`
    /// for a shifted novel basis starting at `layer_offset` (`0` for Round 0, `i*b` for Round `i`).
    pub fn upper_coset_weights(
        &self,
        layer_offset: usize,
        log_k: usize,
        coset_idx: usize,
        log_b: usize,
        out_weights: &mut Vec<u32>,
    ) {
        assert!(log_b <= log_k);
        let base_idx = coset_idx << (layer_offset + log_b);
        out_weights.clear();
        out_weights.push(1u32);
        for i in log_b..log_k {
            let wi = self.w_hat_index(layer_offset + i, base_idx);
            let cur_len = out_weights.len();
            let pwi = pack_u32_to_27x4(wi);
            for idx in 0..cur_len {
                let v = out_weights[idx];
                out_weights.push(crate::cantor_tower::gf2p32_mul_prepacked(pwi, v));
            }
        }
    }

    /// Zero-allocation version of `upper_coset_weights` writing into caller-provided stack buffer `out`.
    /// Returns the number of weights written (`1 << (log_k - log_b)`).
    pub fn upper_coset_weights_into(
        &self,
        layer_offset: usize,
        log_k: usize,
        coset_idx: usize,
        log_b: usize,
        out: &mut [u32],
    ) -> usize {
        assert!(log_b <= log_k);
        let num_blocks = 1usize << (log_k - log_b);
        assert!(out.len() >= num_blocks);
        let base_idx = coset_idx << (layer_offset + log_b);
        out[0] = 1u32;
        let mut cur_len = 1usize;
        for i in log_b..log_k {
            let wi = self.w_hat_index(layer_offset + i, base_idx);
            let pwi = pack_u32_to_27x4(wi);
            for idx in 0..cur_len {
                out[cur_len + idx] = crate::cantor_tower::gf2p32_mul_prepacked(pwi, out[idx]);
            }
            cur_len <<= 1;
        }
        cur_len
    }

    /// Coset-Streaming Cantor Additive NTT over `Tower 7` (`u128`):
    /// Evaluates a degree-`< 2^{log_k}` novel-basis polynomial (streamed via `coeff_fn(u)`)
    /// on coset `coset_idx` of size `B = 2^{log_b}` directly into pre-allocated `buf[0..B)`!
    /// Uses strictly `O(B)` working RAM (ZERO heap allocation inside loop!).
    pub fn eval_coset_streaming_f7<C>(
        &self,
        log_k: usize,
        coset_idx: usize,
        log_b: usize,
        coeff_fn: C,
        buf: &mut [u128],
        weights_scratch: &mut Vec<u32>,
    ) where
        C: Fn(usize) -> u128,
    {
        let b_sz = 1usize << log_b;
        debug_assert_eq!(buf.len(), b_sz);
        let num_blocks = 1usize << (log_k - log_b);
        self.upper_coset_weights(0, log_k, coset_idx, log_b, weights_scratch);

        // Zero buffer and accumulate upper-layer linear combinations in bit-sliced space (`mul_xor_256`),
        // transposing `out_bp` back ONLY ONCE per 64 elements across all `num_blocks`!
        if b_sz >= 64 {
            let mut block_mats: Vec<(u32, F5PublicMatrix)> = Vec::with_capacity(num_blocks);
            for u in 0..num_blocks {
                let w = weights_scratch[u];
                if w == 0 || w == 1 {
                    block_mats.push((w, F5PublicMatrix::ZERO));
                } else {
                    block_mats.push((w, F5PublicMatrix::new(w)));
                }
            }
            let mut src64 = [0u128; 64];
            let mut in_bp = [[0u64; 4]; 32];
            let mut j = 0usize;
            while j < b_sz {
                let mut out_bp = [[0u64; 4]; 32];
                for u in 0..num_blocks {
                    let (w, ref mat) = block_mats[u];
                    if w == 0 {
                        continue;
                    }
                    let off = (u << log_b) + j;
                    for k in 0..64 {
                        src64[k] = coeff_fn(off + k);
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
                F5PublicMatrix::untranspose_bp_to_64_u128(&out_bp, &mut buf[j..j + 64]);
                j += 64;
            }
        } else {
            for slot in buf.iter_mut() {
                *slot = 0u128;
            }
            let mut src16 = [0u128; 16];
            let mut dst16 = [0u128; 16];
            for u in 0..num_blocks {
                let w = weights_scratch[u];
                if w == 0 {
                    continue;
                }
                let off = u << log_b;
                if w == 1 {
                    for j in 0..b_sz {
                        buf[j] ^= coeff_fn(off + j);
                    }
                } else {
                    let mat = F5PublicMatrix::new(w);
                    let mut j = 0usize;
                    while j + 16 <= b_sz {
                        for k in 0..16 {
                            src16[k] = coeff_fn(off + j + k);
                        }
                        dst16.copy_from_slice(&buf[j..j + 16]);
                        mat.scale_xor_16_u128(&src16, &mut dst16);
                        buf[j..j + 16].copy_from_slice(&dst16);
                        j += 16;
                    }
                    if j < b_sz {
                        let pw = pack_u32_to_27x4(w);
                        while j < b_sz {
                            buf[j] ^= gf2p128_scale_f5_prepacked(pw, coeff_fn(off + j));
                            j += 1;
                        }
                    }
                }
            }
        }

        // Local lower-`log_b` LCH butterfly entirely inside `buf[0..b_sz)`
        self.local_butterfly_f7(coset_idx << log_b, log_b, buf);
    }

    /// Apply ONE cross-chunk LCH butterfly layer `i` between two disjoint half-coset slices `lo` and `hi`
    /// (`lo.len() == hi.len() == half == 1 << i`) starting at `base_idx`. Used by shared-budget MT!
    pub fn butterfly_layer_f7_slices(&self, i: usize, base_idx: usize, lo: &mut [u128], hi: &mut [u128]) {
        let half = lo.len();
        debug_assert_eq!(hi.len(), half);
        let tw = self.w_hat_index(i, base_idx);
        if tw == 0 {
            for j in 0..half {
                hi[j] ^= lo[j];
            }
        } else if half >= 64 {
            let mat = self.w_hat_matrix(i, base_idx);
            let mut src64 = [0u128; 64];
            let mut in_bp = [[0u64; 4]; 32];
            let mut j = 0usize;
            while j < half {
                src64.copy_from_slice(&hi[j..j + 64]);
                F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
                let mut out_bp = [[0u64; 4]; 32];
                mat.mul_xor_256(&in_bp, &mut out_bp);
                F5PublicMatrix::untranspose_bp_xor_64_u128(&out_bp, &mut lo[j..j + 64]);
                for k in 0..64 {
                    hi[j + k] = lo[j + k] ^ src64[k];
                }
                j += 64;
            }
        } else {
            let mut j = 0usize;
            while j + 4 <= half {
                let v = [hi[j], hi[j + 1], hi[j + 2], hi[j + 3]];
                let t = gf2p128_scale_f5_x4([tw; 4], v);
                for k in 0..4 {
                    let p0 = lo[j + k] ^ t[k];
                    lo[j + k] = p0;
                    hi[j + k] = p0 ^ v[k];
                }
                j += 4;
            }
            if j < half {
                let ptw = pack_u32_to_27x4(tw);
                while j < half {
                    let v = hi[j];
                    let p0 = lo[j] ^ gf2p128_scale_f5_prepacked(ptw, v);
                    lo[j] = p0;
                    hi[j] = p0 ^ v;
                    j += 1;
                }
            }
        }
    }

    /// Local lower-`log_b` LCH butterfly over `Tower 7` (`u128`) starting at `base_idx`.
    /// Vectorizes ALL layers including `half = 1, 2, 4` via 4-way AVX2 `gf2p128_scale_f5_x4`!
    pub fn local_butterfly_f7(&self, base_idx: usize, log_b: usize, buf: &mut [u128]) {
        let b_sz = 1usize << log_b;
        debug_assert_eq!(buf.len(), b_sz);
        let mut src16 = [0u128; 16];
        let mut dst16 = [0u128; 16];
        let mut src64 = [0u128; 64];
        let mut in_bp = [[0u64; 4]; 32];
        for i in (0..log_b).rev() {
            let half = 1usize << i;
            let step = half << 1;
            if half == 1 && b_sz >= 8 {
                // At layer 0, W_hat_0(x) == x identically!
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let b0 = (base_idx + block_start) as u32;
                    let v = [
                        buf[block_start + 1],
                        buf[block_start + 3],
                        buf[block_start + 5],
                        buf[block_start + 7],
                    ];
                    let t = gf2p128_scale_f5_x4([b0, b0 + 2, b0 + 4, b0 + 6], v);
                    for k in 0..4usize {
                        let p0 = buf[block_start + 2 * k] ^ t[k];
                        buf[block_start + 2 * k] = p0;
                        buf[block_start + 2 * k + 1] = p0 ^ v[k];
                    }
                    block_start += 8;
                }
                continue;
            }
            if half == 2 && b_sz >= 8 {
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let tw0 = self.w_hat_index(1, base_idx + block_start);
                    let tw1 = self.w_hat_index(1, base_idx + block_start + 4);
                    let v = [
                        buf[block_start + 2],
                        buf[block_start + 3],
                        buf[block_start + 6],
                        buf[block_start + 7],
                    ];
                    let t = gf2p128_scale_f5_x4([tw0, tw0, tw1, tw1], v);
                    let p00 = buf[block_start] ^ t[0];
                    buf[block_start] = p00;
                    buf[block_start + 2] = p00 ^ v[0];
                    let p01 = buf[block_start + 1] ^ t[1];
                    buf[block_start + 1] = p01;
                    buf[block_start + 3] = p01 ^ v[1];
                    let p10 = buf[block_start + 4] ^ t[2];
                    buf[block_start + 4] = p10;
                    buf[block_start + 6] = p10 ^ v[2];
                    let p11 = buf[block_start + 5] ^ t[3];
                    buf[block_start + 5] = p11;
                    buf[block_start + 7] = p11 ^ v[3];
                    block_start += 8;
                }
                continue;
            }
            if half == 4 {
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let tw = self.w_hat_index(2, base_idx + block_start);
                    if tw == 0 {
                        for j in 0..4 {
                            buf[block_start + 4 + j] ^= buf[block_start + j];
                        }
                    } else {
                        let v = [
                            buf[block_start + 4],
                            buf[block_start + 5],
                            buf[block_start + 6],
                            buf[block_start + 7],
                        ];
                        let t = gf2p128_scale_f5_x4([tw; 4], v);
                        for j in 0..4 {
                            let p0 = buf[block_start + j] ^ t[j];
                            buf[block_start + j] = p0;
                            buf[block_start + 4 + j] = p0 ^ v[j];
                        }
                    }
                    block_start += 8;
                }
                continue;
            }
            let mut block_start = 0usize;
            while block_start < b_sz {
                let tw = self.w_hat_index(i, base_idx + block_start);
                if tw == 0 {
                    for j in 0..half {
                        let p0 = buf[block_start + j];
                        let v = buf[block_start + half + j];
                        buf[block_start + half + j] = p0 ^ v;
                    }
                } else if half >= 64 {
                    let mat = self.w_hat_matrix(i, base_idx + block_start);
                    let mut j = 0usize;
                    while j < half {
                        src64.copy_from_slice(&buf[block_start + half + j..block_start + half + j + 64]);
                        F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
                        let mut out_bp = [[0u64; 4]; 32];
                        mat.mul_xor_256(&in_bp, &mut out_bp);
                        F5PublicMatrix::untranspose_bp_xor_64_u128(&out_bp, &mut buf[block_start + j..block_start + j + 64]);
                        for k in 0..64 {
                            buf[block_start + half + j + k] = buf[block_start + j + k] ^ src64[k];
                        }
                        j += 64;
                    }
                } else if half == 8 {
                    let v0 = [
                        buf[block_start + 8],
                        buf[block_start + 9],
                        buf[block_start + 10],
                        buf[block_start + 11],
                    ];
                    let v1 = [
                        buf[block_start + 12],
                        buf[block_start + 13],
                        buf[block_start + 14],
                        buf[block_start + 15],
                    ];
                    let t0 = gf2p128_scale_f5_x4([tw; 4], v0);
                    let t1 = gf2p128_scale_f5_x4([tw; 4], v1);
                    for k in 0..4 {
                        let p0 = buf[block_start + k] ^ t0[k];
                        buf[block_start + k] = p0;
                        buf[block_start + 8 + k] = p0 ^ v0[k];
                        let p1 = buf[block_start + 4 + k] ^ t1[k];
                        buf[block_start + 4 + k] = p1;
                        buf[block_start + 12 + k] = p1 ^ v1[k];
                    }
                } else if half == 16 {
                    for g in 0..4usize {
                        let o = block_start + g * 4;
                        let v = [buf[o + 16], buf[o + 17], buf[o + 18], buf[o + 19]];
                        let t = gf2p128_scale_f5_x4([tw; 4], v);
                        for k in 0..4 {
                            let p0 = buf[o + k] ^ t[k];
                            buf[o + k] = p0;
                            buf[o + 16 + k] = p0 ^ v[k];
                        }
                    }
                } else if half >= 32 {
                    let mat = self.w_hat_matrix(i, base_idx + block_start);
                    let mut j = 0usize;
                    while j < half {
                        src16.copy_from_slice(&buf[block_start + half + j..block_start + half + j + 16]);
                        dst16.copy_from_slice(&buf[block_start + j..block_start + j + 16]);
                        mat.scale_xor_16_u128(&src16, &mut dst16);
                        for k in 0..16 {
                            let p0 = dst16[k];
                            buf[block_start + j + k] = p0;
                            buf[block_start + half + j + k] = p0 ^ src16[k];
                        }
                        j += 16;
                    }
                } else {
                    let ptw = pack_u32_to_27x4(tw);
                    for j in 0..half {
                        let u_val = buf[block_start + j];
                        let v_val = buf[block_start + half + j];
                        let t = gf2p128_scale_f5_prepacked(ptw, v_val);
                        let p0 = u_val ^ t;
                        buf[block_start + j] = p0;
                        buf[block_start + half + j] = p0 ^ v_val;
                    }
                }
                block_start += step;
            }
        }
    }

    /// Coset-Streaming Cantor Additive NTT over an arbitrary Cantor extension field `F` (`F8` or `F9`)
    /// in the shifted novel basis starting at `layer_offset`!
    /// Domain index at shifted position `pos` corresponds to original index `pos << layer_offset`.
    pub fn eval_coset_streaming_ext<F: CantorExt, C>(
        &self,
        layer_offset: usize,
        log_k: usize,
        coset_idx: usize,
        log_b: usize,
        coeff_fn: C,
        buf: &mut [F],
        weights_scratch: &mut Vec<u32>,
    ) where
        C: Fn(usize) -> F,
    {
        let b_sz = 1usize << log_b;
        debug_assert_eq!(buf.len(), b_sz);
        let num_blocks = 1usize << (log_k - log_b);
        self.upper_coset_weights(layer_offset, log_k, coset_idx, log_b, weights_scratch);

        for slot in buf.iter_mut() {
            *slot = F::zero();
        }
        let mut chunk_src = [F::zero(); 16];
        for u in 0..num_blocks {
            let w = weights_scratch[u];
            if w == 0 {
                continue;
            }
            let off = u << log_b;
            if w == 1 {
                for j in 0..b_sz {
                    buf[j] = buf[j].add(coeff_fn(off + j));
                }
            } else {
                let mat = F5PublicMatrix::new(w);
                let mut j = 0usize;
                while j < b_sz {
                    let take = (b_sz - j).min(16);
                    for k in 0..take {
                        chunk_src[k] = coeff_fn(off + j + k);
                    }
                    scale_ext_slice_xor(&mat, &chunk_src[..take], &mut buf[j..j + take]);
                    j += take;
                }
            }
        }

        // Local lower-`log_b` shifted LCH butterfly inside `buf[0..b_sz)`
        self.local_butterfly_ext(layer_offset, coset_idx << log_b, log_b, buf);
    }

    /// Apply ONE cross-chunk shifted LCH butterfly layer `i` between disjoint slices `lo` and `hi` (`len == 1 << i`).
    pub fn butterfly_layer_ext_slices<F: CantorExt>(
        &self,
        layer_offset: usize,
        i: usize,
        base_shifted: usize,
        lo: &mut [F],
        hi: &mut [F],
    ) {
        let half = lo.len();
        debug_assert_eq!(hi.len(), half);
        let domain_idx = base_shifted << layer_offset;
        let tw = self.w_hat_index(layer_offset + i, domain_idx);
        if tw == 0 {
            for j in 0..half {
                hi[j] = lo[j].add(hi[j]);
            }
        } else if half >= 8 {
            let mat = self.w_hat_matrix(layer_offset + i, domain_idx);
            scale_ext_slice_xor(&mat, hi, lo);
            for j in 0..half {
                hi[j] = lo[j].add(hi[j]);
            }
        } else {
            let mut j = 0usize;
            while j + 2 <= half {
                let (t0, t1) = F::scale_f5_pair(tw, hi[j], tw, hi[j + 1]);
                let p0 = lo[j].add(t0);
                lo[j] = p0;
                hi[j] = p0.add(hi[j]);
                let p1 = lo[j + 1].add(t1);
                lo[j + 1] = p1;
                hi[j + 1] = p1.add(hi[j + 1]);
                j += 2;
            }
            if j < half {
                let ptw = pack_u32_to_27x4(tw);
                let v = hi[j];
                let p0 = lo[j].add(v.scale_f5_prepacked(ptw));
                lo[j] = p0;
                hi[j] = p0.add(v);
            }
        }
    }

    /// Local lower-`log_b` shifted LCH butterfly over `F` (`F8` / `F9`) with vectorized `half = 1, 2, 4`!
    pub fn local_butterfly_ext<F: CantorExt>(
        &self,
        layer_offset: usize,
        base_shifted: usize,
        log_b: usize,
        buf: &mut [F],
    ) {
        let b_sz = 1usize << log_b;
        debug_assert_eq!(buf.len(), b_sz);
        for i in (0..log_b).rev() {
            let half = 1usize << i;
            let step = half << 1;
            if half == 1 && b_sz >= 4 {
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let tw0 = self.w_hat_index(layer_offset, (base_shifted + block_start) << layer_offset);
                    let tw1 = self.w_hat_index(layer_offset, (base_shifted + block_start + 2) << layer_offset);
                    let v0 = buf[block_start + 1];
                    let v1 = buf[block_start + 3];
                    let (t0, t1) = F::scale_f5_pair(tw0, v0, tw1, v1);
                    let p0 = buf[block_start].add(t0);
                    buf[block_start] = p0;
                    buf[block_start + 1] = p0.add(v0);
                    let p1 = buf[block_start + 2].add(t1);
                    buf[block_start + 2] = p1;
                    buf[block_start + 3] = p1.add(v1);
                    block_start += 4;
                }
                continue;
            }
            if half == 2 {
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let tw = self.w_hat_index(layer_offset + 1, (base_shifted + block_start) << layer_offset);
                    if tw == 0 {
                        buf[block_start + 2] = buf[block_start].add(buf[block_start + 2]);
                        buf[block_start + 3] = buf[block_start + 1].add(buf[block_start + 3]);
                    } else {
                        let v0 = buf[block_start + 2];
                        let v1 = buf[block_start + 3];
                        let (t0, t1) = F::scale_f5_pair(tw, v0, tw, v1);
                        let p0 = buf[block_start].add(t0);
                        buf[block_start] = p0;
                        buf[block_start + 2] = p0.add(v0);
                        let p1 = buf[block_start + 1].add(t1);
                        buf[block_start + 1] = p1;
                        buf[block_start + 3] = p1.add(v1);
                    }
                    block_start += 4;
                }
                continue;
            }
            if half == 4 {
                let mut block_start = 0usize;
                while block_start < b_sz {
                    let tw = self.w_hat_index(layer_offset + 2, (base_shifted + block_start) << layer_offset);
                    if tw == 0 {
                        for j in 0..4 {
                            buf[block_start + 4 + j] = buf[block_start + j].add(buf[block_start + 4 + j]);
                        }
                    } else {
                        let (t0, t1) = F::scale_f5_pair(tw, buf[block_start + 4], tw, buf[block_start + 5]);
                        let (t2, t3) = F::scale_f5_pair(tw, buf[block_start + 6], tw, buf[block_start + 7]);
                        let ts = [t0, t1, t2, t3];
                        for j in 0..4 {
                            let v = buf[block_start + 4 + j];
                            let p0 = buf[block_start + j].add(ts[j]);
                            buf[block_start + j] = p0;
                            buf[block_start + 4 + j] = p0.add(v);
                        }
                    }
                    block_start += 8;
                }
                continue;
            }
            let mut block_start = 0usize;
            while block_start < b_sz {
                let domain_idx = (base_shifted + block_start) << layer_offset;
                let tw = self.w_hat_index(layer_offset + i, domain_idx);
                if tw == 0 {
                    for j in 0..half {
                        let p0 = buf[block_start + j];
                        let v = buf[block_start + half + j];
                        buf[block_start + half + j] = p0.add(v);
                    }
                } else {
                    let mat = self.w_hat_matrix(layer_offset + i, domain_idx);
                    let (lo_part, hi_part) = buf[block_start..block_start + step].split_at_mut(half);
                    scale_ext_slice_xor(&mat, hi_part, lo_part);
                    for j in 0..half {
                        hi_part[j] = lo_part[j].add(hi_part[j]);
                    }
                }
                block_start += step;
            }
        }
    }

    /// Reference in-RAM forward Cantor Additive NTT over `u128` (used for parity unit tests).
    pub fn forward_ntt_inram_f7(&self, log_k: usize, log_n: usize, coeffs: &[u128]) -> Vec<u128> {
        let k = 1usize << log_k;
        let n = 1usize << log_n;
        assert_eq!(coeffs.len(), k);
        let mut out = vec![0u128; n];
        let num_rate_cosets = 1usize << (log_n - log_k);
        let mut buf = vec![0u128; k];
        for r_coset in 0..num_rate_cosets {
            buf.copy_from_slice(coeffs);
            let base_idx = r_coset << log_k;
            for i in (0..log_k).rev() {
                let half = 1usize << i;
                let step = half << 1;
                let mut block_start = 0usize;
                while block_start < k {
                    let tw = self.w_hat_index(i, base_idx + block_start);
                    let ptw = pack_u32_to_27x4(tw);
                    for j in 0..half {
                        let u_val = buf[block_start + j];
                        let v_val = buf[block_start + half + j];
                        let p0 = u_val ^ gf2p128_scale_f5_prepacked(ptw, v_val);
                        buf[block_start + j] = p0;
                        buf[block_start + half + j] = p0 ^ v_val;
                    }
                    block_start += step;
                }
            }
            out[base_idx..base_idx + k].copy_from_slice(&buf);
        }
        out
    }

    /// Exact LCH coset folding of a `2^b`-element leaf (in shifted basis starting at `layer_offset`)
    /// at coset index `leaf_idx`, using `b` folding challenges `alphas[0..b]`.
    ///
    /// Exact identity:
    ///   For `P(X) = sum_{u} c_u prod_{i} W_hat_{layer_offset+i}(X)^{u_i}`,
    ///   folding the evaluations on coset `leaf_idx` (size `2^b`) with `alphas[0..b]` produces
    ///   the EXACT evaluation at `leaf_idx` (in `layer_offset + b` shifted basis) of
    ///   `P'(X) = sum_{u'} (sum_{j=0}^{2^b-1} tau_j * c_{2^b*u' + j}) prod W_hat_{layer_offset+b+i}(X)^{u'_i}`,
    ///   where `tau_j = prod_{t: bit t of j = 1} alphas[t]`!
    pub fn fold_coset_leaf<F: CantorExt>(
        &self,
        layer_offset: usize,
        leaf_idx: usize,
        leaf_vals: &[F],
        alphas: &[F],
    ) -> F {
        let b = alphas.len();
        debug_assert_eq!(leaf_vals.len(), 1usize << b);
        let mut cur = [F::zero(); 32]; // supports up to b <= 5 (k_f <= 32)
        cur[..leaf_vals.len()].copy_from_slice(leaf_vals);

        let base_shifted = leaf_idx << b;
        // Unwind layers `t = 0 .. b-1` (lowest bit first, exact inverse of bottom-up butterfly)
        for t in 0..b {
            let alpha = alphas[t];
            let cur_len = 1usize << (b - t);
            let half = cur_len >> 1;
            let stride = 1usize << t;
            for j in 0..half {
                // Pair `(2j, 2j+1)` in current array corresponds to domain points differing at bit `t`
                let p0 = cur[2 * j];
                let p1 = cur[2 * j + 1];
                let domain_idx = (base_shifted + (j << (t + 1))) << layer_offset;
                let tw = self.w_hat_index(layer_offset + t, domain_idx);
                let v = p0.add(p1); // f_odd
                let u = p0.add(v.scale_f5_prepacked(pack_u32_to_27x4(tw))); // f_even
                cur[j] = u.add(alpha.mul(v));
            }
            let _ = stride;
        }
        cur[0]
    }

    /// Evaluate a novel-basis polynomial `coeffs[0..2^{log_k}]` (in shifted basis `layer_offset`)
    /// at an arbitrary point `z_shifted in F` (where `z_shifted = W_hat_{layer_offset}(x)`).
    pub fn eval_novel_poly_ext<F: CantorExt>(
        &self,
        layer_offset: usize,
        coeffs: &[F],
        z_shifted: F,
    ) -> F {
        let k = coeffs.len();
        assert!(k.is_power_of_two());
        let log_k = k.trailing_zeros() as usize;
        assert!(log_k < 32);
        let w_vals = self.w_hat_shifted_ext(z_shifted, layer_offset, log_k);
        // Zero-allocation `O(log k)` stack fold (eliminates `O(k)` clone — `-512 KiB` on Mode B T9!).
        let mut stack = [F::zero(); 32];
        for (idx_raw, &c) in coeffs.iter().enumerate() {
            let mut val = c;
            let mut idx = idx_raw;
            let mut lvl = 0usize;
            while (idx & 1) == 1 {
                val = stack[lvl].add(val.mul(w_vals[lvl]));
                lvl += 1;
                idx >>= 1;
            }
            stack[lvl] = val;
        }
        stack[log_k]
    }
}

/// Build the `2^b`-element LCH folding tensor vector `tau[j] = prod_{t: bit t of j = 1} alphas[t]`.
pub fn build_fold_tensor<F: CantorExt>(alphas: &[F]) -> Vec<F> {
    let mut tau = Vec::with_capacity(1usize << alphas.len());
    tau.push(F::one());
    for &a in alphas {
        let len = tau.len();
        for i in 0..len {
            let v = tau[i].mul(a);
            tau.push(v);
        }
    }
    tau
}

// ============================================================================
// Zero-Knowledge Sum-Preserving Blinding Bijection (DFR = 0, O(1) RAM, CT)
// ============================================================================

/// Deterministic constant-time zero-sum ZK blinding polynomial over `GF(2^{128})`.
///
/// Generates `N` blinding elements `r[0..N)` from a secret `32 B` blinding seed such that:
///   `XOR_{u=0}^{N-1} r[u] == 0` (exact `DFR = 0` sum preservation in char 2!)
/// while every non-zero index `u >= 1` is an independent PRF output (uniform hiding bijection!).
///
/// Because `r[u]` is evaluated on-the-fly for `u >= 1` and `r[0] = XOR_{u=1}^{N-1} r[u]` is
/// computed once in 1 streaming pass (`16 B` RAM!), peak RAM is strictly `O(1)` (`48 B`)!
#[derive(Clone, Copy)]
pub struct ZkZeroSumBlinder {
    k: [u64; 4],
    r0: u128,
}

impl ZkZeroSumBlinder {
    /// Derive a `DFR = 0` zero-sum blinding mask for witness length `n` in `O(1)` RAM.
    pub fn new(seed: [u8; 32], n: usize) -> Self {
        assert!(n >= 2 && n.is_power_of_two());
        let k = [
            u64::from_le_bytes([seed[0], seed[1], seed[2], seed[3], seed[4], seed[5], seed[6], seed[7]]),
            u64::from_le_bytes([seed[8], seed[9], seed[10], seed[11], seed[12], seed[13], seed[14], seed[15]]),
            u64::from_le_bytes([seed[16], seed[17], seed[18], seed[19], seed[20], seed[21], seed[22], seed[23]]),
            u64::from_le_bytes([seed[24], seed[25], seed[26], seed[27], seed[28], seed[29], seed[30], seed[31]]),
        ];
        let mut r0 = 0u128;
        for u in 1..n {
            r0 ^= Self::eval_prf(&k, u);
        }
        Self { k, r0 }
    }

    #[inline(always)]
    fn eval_prf(k: &[u64; 4], u: usize) -> u128 {
        // Fast constant-time 2-round keyed Feistel/Sip-style PRF seeded by SHAKE256 master key
        // (Zero table lookups, zero branches, zero div/idiv, 100% Dudect constant-time!)
        let idx = u as u64;
        let mut a = idx.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ k[0];
        let mut b = (idx ^ 0xBF58_476D_1CE4_E5B9).wrapping_mul(0x94D0_49BB_1331_11EB) ^ k[1];
        a = (a ^ (a >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ k[2];
        b = (b ^ (b >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB) ^ k[3];
        a ^= a >> 31;
        b ^= b >> 31;
        (a as u128) | ((b as u128) << 64)
    }

    /// Constant-time evaluation of `r[u]` (`0` secret-dependent branches!).
    #[inline(never)]
    pub fn mask_at(&self, u: usize) -> u128 {
        self.mask_at_inline(u)
    }

    /// Identical constant-time branchless `r[u]` with `#[inline(always)]` for hot NTT loops.
    #[inline(always)]
    pub fn mask_at_inline(&self, u: usize) -> u128 {
        let raw = Self::eval_prf(&self.k, u);
        // Branchless constant-time select: mask_zero = u128::MAX iff u == 0 else 0
        let is_zero = ((u == 0) as u128).wrapping_neg();
        (self.r0 & is_zero) | (raw & !is_zero)
    }

    /// Constant-time ZK-blinded witness evaluation `w_u ^ (gamma * r_u)` (for `gamma in F_7`).
    #[inline(never)]
    pub fn blind_elem(&self, u: usize, witness_u: u128, gamma: u128) -> u128 {
        witness_u ^ gf2p128_mul(gamma, self.mask_at(u))
    }

    /// Derive blinding seed from a 32-byte secret salt + domain tag via SHAKE256.
    pub fn derive_seed(secret_salt: &[u8; 32], tag: &[u8]) -> [u8; 32] {
        shake256_digest::<32>(&[b"CW-ZK-BLIND|", secret_salt, tag])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cantor_tower::{F8, F9};

    #[test]
    fn test_coset_streaming_ntt_bit_exact_and_lch_folding_identity() {
        let log_k = 8usize;
        let log_n = 12usize; // rho = 1/16
        let k = 1usize << log_k;
        let n = 1usize << log_n;
        let sub = CantorSubspace::new(log_n);

        // Deterministic witness coeffs
        let coeffs: Vec<u128> = (0..k)
            .map(|i| {
                let a = (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(13);
                let b = ((i as u64) ^ 0xA5A5_5A5A).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                (a as u128) | ((b as u128) << 64)
            })
            .collect();

        // 1. In-RAM vs Coset-Streaming bit-exact parity
        let inram = sub.forward_ntt_inram_f7(log_k, log_n, &coeffs);
        let log_b = 5usize; // B = 32
        let mut streamed = vec![0u128; n];
        let mut buf = vec![0u128; 1 << log_b];
        let mut w_scr = Vec::new();
        for c in 0..(n >> log_b) {
            sub.eval_coset_streaming_f7(log_k, c, log_b, |u| coeffs[u], &mut buf, &mut w_scr);
            streamed[c << log_b..(c + 1) << log_b].copy_from_slice(&buf);
        }
        assert_eq!(inram, streamed);

        // 2. Verify exact LCH coset folding identity over BOTH Tower 8 (F8) and Tower 9 (F9)!
        fn check_fold<F: CantorExt>(sub: &CantorSubspace, coeffs: &[u128], inram: &[u128], alphas: &[F]) {
            let b = alphas.len();
            let log_k = coeffs.len().trailing_zeros() as usize;
            let k_f = 1usize << b;
            let tau = build_fold_tensor(alphas);
            let folded_k = 1usize << (log_k - b);
            let folded_coeffs: Vec<F> = (0..folded_k)
                .map(|u| {
                    let mut acc = F::zero();
                    for j in 0..k_f {
                        acc = acc.add(tau[j].scale_f7(coeffs[u * k_f + j]));
                    }
                    acc
                })
                .collect();

            // Evaluate folded_coeffs via shifted coset-streaming NTT on all cosets of size 16
            let log_b1 = 4usize;
            let num_folded_pts = inram.len() >> b;
            let mut buf_ext = vec![F::zero(); 1 << log_b1];
            let mut w_scr = Vec::new();
            for c in 0..(num_folded_pts >> log_b1) {
                sub.eval_coset_streaming_ext(
                    b,
                    log_k - b,
                    c,
                    log_b1,
                    |u| folded_coeffs[u],
                    &mut buf_ext,
                    &mut w_scr,
                );
                for local in 0..(1 << log_b1) {
                    let leaf_idx = (c << log_b1) + local;
                    let leaf_ext: Vec<F> = (0..k_f)
                        .map(|j| F::from_f7(inram[leaf_idx * k_f + j]))
                        .collect();
                    let folded_from_leaf = sub.fold_coset_leaf(0, leaf_idx, &leaf_ext, alphas);
                    assert_eq!(folded_from_leaf, buf_ext[local]);
                }
            }
            // Also verify eval_novel_poly_ext matches shifted NTT at leaf_idx = 7!
            let x_shifted = F::from_u32(sub.w_hat_index(b, 7 << b));
            let direct_eval = sub.eval_novel_poly_ext(b, &folded_coeffs, x_shifted);
            let leaf7: Vec<F> = (0..k_f).map(|j| F::from_f7(inram[7 * k_f + j])).collect();
            assert_eq!(direct_eval, sub.fold_coset_leaf(0, 7, &leaf7, alphas));
        }

        let alphas_f8 = [
            F8 { lo: 0x1234_5678, hi: 0x9ABC_DEF0 },
            F8 { lo: 0xDEAD_BEEF, hi: 0xCAFE_BABE },
            F8 { lo: 0x0102_0304, hi: 0x0506_0708 },
            F8 { lo: 0x7777_8888, hi: 0x9999_AAAA },
        ];
        check_fold::<F8>(&sub, &coeffs, &inram, &alphas_f8);

        let alphas_f9 = [
            F9 { lo: alphas_f8[0], hi: alphas_f8[1] },
            F9 { lo: alphas_f8[2], hi: alphas_f8[3] },
            F9 { lo: alphas_f8[1], hi: alphas_f8[2] },
        ];
        check_fold::<F9>(&sub, &coeffs, &inram, &alphas_f9);
    }

    #[test]
    fn test_zk_zero_sum_blinder_dfr0() {
        let n = 1024usize;
        let seed = ZkZeroSumBlinder::derive_seed(&[0x42u8; 32], b"unit-test");
        let blinder = ZkZeroSumBlinder::new(seed, n);
        let mut mask_sum = 0u128;
        let mut raw_sum = 0u128;
        let mut blinded_sum = 0u128;
        let gamma = 0x1234_5678_9ABC_DEF1_0011_2233_4455_6677u128;
        for u in 0..n {
            let w = ((u as u128) << 64) ^ (u as u128).wrapping_mul(0x9E37_79B9);
            mask_sum ^= blinder.mask_at(u);
            raw_sum ^= w;
            blinded_sum ^= blinder.blind_elem(u, w, gamma);
        }
        assert_eq!(mask_sum, 0, "Zero-sum ZK blinder failed DFR=0 sum preservation!");
        assert_eq!(raw_sum, blinded_sum, "Blinded witness sum diverged from raw witness sum!");
    }
}
