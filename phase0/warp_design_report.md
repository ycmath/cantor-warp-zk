# Track B Phase 0 — Streaming PQ ZK & QROM-BCS Soundness Budget Report

**Owner:** `@warp-architect`  
**Scope:** `Post-DKTTZ Cantor-WARP` `<20 KB / <1 MB RAM` Streaming PQ ZK Feasibility & Honest Soundness Budget  
**Synchronized With:** `@redteam-dkttz` (`redteam_dkttz_results.json`, #39/#40) & `@lean-verifier` (`TrackBGate.WarpAndQromBcs`, #38, Audit Patch #42)  
**Verified Artifacts:**
- Executable Prototype & Pareto Engine: [warp_budget_proto.py](warp_budget_proto.py) (`python -B`, 0 external deps, exit 0 in `14.48 s`)
- Exact Machine-Verified Ledger: [warp_budget_results.json](warp_budget_results.json)

---

## Executive Verdict (Zero-Hype)

| Target Claim | Verdict | Exact Proven Bound / Result (`N = 2^{20}` $\mathbb{F}_{2^{128}}$ witness, $\rho = 1/32, w = 20$) |
|---|---|---|
| **`<20 KB` proof at 128-bit QROM-BCS (`2025/2166`)** | **MATHEMATICALLY IMPOSSIBLE — MUST RESCOPE** | Even a **mythical 1-tree zero-blowup capacity oracle** (disproved for RS by DKTTZ) requires **$\ge 31.75\text{ KB}$** (`32 B` hash, $w=20$); proved Johnson ($m=4$, 1-rep Tower 9 $\mathbb{F}_{2^{512}}$) **1-tree floor** is **`60.56 KB`** (`32 B`) / **`85.64 KB`** (`48 B` strict BHT); **complete standalone Cantor-WHIR** (with $R$-round query union bound) is **`241.84 KB`** (`32 B`) / **`287.63 KB`** (`48 B` strict). |
| **Apples-to-Apples vs `SmallWood+` (`87–200 KB`) & `Binius64` (`250–500 KB`)** | **COMPETITIVE / BEATS BASELINES** | At **ROM-128** (same security model as `SmallWood+` & `Binius64`): standalone **Cantor-WHIR** achieves **`75.05 KB`** ($\mathbb{F}_{2^{128}}$ challenges, matching deployed Binius64/WHIR) and **`92.71 KB`** (strict 1-rep Tower 8 $\mathbb{F}_{2^{256}}$, zero field-size gap). At **QROM-85 BHT-Balanced** (Tower 8, `32 B`): **`123.37 KB`**. Even at **strict 128-bit PQ QROM-BCS (`2025/2166`, 2× query budget + 1-rep Tower 9 `64 B` field)**, **`241.84 KB`** (`32 B`) still **beats `Binius64` (`250–500 KB`)**! |
| **`<1 MB RAM` Streaming Prover (0 hidden $O(N)$ buffers)** | **FEASIBLE WITH HONG-KUNG QUALIFICATION** | **1D Pure-RAM Coset-Streaming Cantor-WHIR** uses **`497.84 / 595.53 / 723.28 KiB`** peak RAM (`N = 2^{16} / 2^{20} / 2^{24}`, including full in-RAM Tower-9 `48 B`-strict proof buffer and on-the-fly Round 1+ coset streaming): **FAST** at $N=2^{16}$ (`0.08 s`), **FEASIBLE** at $N=2^{20}$ (`7.18 s`), hits the **Hong-Kung wall** at $N=2^{24}$ (`2^{38.45}` muls $\approx 1,506\text{ s}$). **Chunk-Accumulated Cantor-WARP IVC** ($B = 2^{13}$, honest `32 B`/`64 B` accumulator & `3x`/`9x` Karatsuba cost) stays strictly **`< 1 MiB`**: **`607.62 KiB`** (Tower 8) / **`927.62 KiB`** (Tower 9) in **1 linear pass** (`2.62 / 7.85 s` at $N=2^{20}$; `41.88 / 125.63 s` at $N=2^{24}$). |
| **5 Invariants (I1–I5) & Live Prototype** | **100% PASS** | Pure Cantor binary tower $F_0 \dots F_9 = \mathbb{F}_{2^{512}}$ (`128/128` $\mathbb{F}_{2^{128}}$, `32/32` $\mathbb{F}_{2^{256}}$, `16/16` $\mathbb{F}_{2^{512}}$ + tower eqs `1..9`), bit-exact Coset-Streaming vs In-RAM Cantor Additive NTT, live mini Cantor-WARP: **`16/16` honest PASS**, **`64/64` (100%) tamper REJECTED** across 10 attack classes. |
| **Track B Phase 1 Gate Input** | **CONDITIONAL-GO** | **Go ONLY if proof-size target is honestly rescoped** from impossible `<20 KB` to Post-DKTTZ proved Pareto at $N=2^{20}$ (**`<95 KB` strict ROM-128 Tower 8 / `<130 KB` QROM-85-BAL Tower 8 / `<245 KB` QROM-128-32B Tower 9 / `<295 KB` QROM-128-48B-STRICT Tower 9** standalone Cantor-WHIR, `<1 MiB` RAM streaming). |

---

## 1. 2025–2026 Literature Baselines & Post-DKTTZ Proved-Only Foundation

1. **WARP (IACR ePrint 2025/753, Bünz–Chiesa–Fenzi–Wang):** First hash-based multilinear accumulation scheme with linear-time prover and logarithmic verifier over any linear code. **Architectural distinction:** WARP is an *accumulation step* (folding $L=2$ commitments into 1 accumulator); a standalone non-recursive ZK proof (or IVC decider) requires a proximity decider (**Cantor-WHIR** or **Cantor-BaseFold**). Per `@redteam-dkttz` (#39), generic Spielman/expander WARP ($\delta \le 0.05$) requires $>3,460$ QROM queries and is **KILLED** for compact proofs; only the **Cantor-RS + Johnson (`C2 + C4a + C4b + C5b`)** instantiation survives.
2. **QROM-BCS (IACR ePrint 2025/2166, Chiesa–Di–Hu–Zheng, EUROCRYPT 2026):** Proves adaptively-secure straightline quantum knowledge extraction for $\mathsf{BCS}[\mathsf{IOR}, \mathsf{MT}]$ in the QROM with concrete error (matching `TrackBGate.WarpAndQromBcs.qromBcsBound`):
   $$\varepsilon_{\mathsf{BCS}[\mathsf{IOR},\mathsf{MT}]}(Q, \lambda_H) \le c_{\text{qrom}}(Q+1)^2 \cdot \varepsilon_{\text{rbr}} + C_{\text{coll}} Q^3 \cdot 2^{-\lambda_H} + \varepsilon_{\text{slack}}$$
   Four concrete post-quantum penalties are **strictly non-negotiable**:
   - **Quadratic Grover speedup on IOP state-restoration soundness:** $(Q+1)^2 \cdot \varepsilon_{\text{rbr}} \le 1$ at $Q = 2^{128}$ with $c_{\text{qrom}} = 16$ requires **$\varepsilon_{\text{rbr}} \le 2^{-260}$** (`260` RBR bits!).
   - **$R$-round WHIR query union bound (`warp_total_iop_soundness`):** Across $R$ independent WHIR rounds, $\sum_{i=0}^{R-1} (1-\delta_i)^{q_i} \le R \cdot \max_i (1-\delta_i)^{q_i}$ adds **`+ceil(log2 R)`** RBR bits per round (`+2` bits for $R=3,4$), while splitting total PoW $2^{20}$ across $R$ rounds gives $w_i = 20 - \lceil\log_2 R\rceil$.
   - **Grover half-effect on PoW grinding (`Gate Lemma C`):** $w$ classical bits of PoW ($2^w$ prover hashes) only buys $w/2$ quantum bits ($w$ RBR bits out of `260`).
   - **Quantum Merkle Collision / BHT Bound (`Gate Lemmas A & B`):**
     - `16 B` (128-bit) Merkle nodes: **DISQUALIFIED** — breaks classically at $2^{64}$ and via BHT at $Q = 2^{42.7}$ (`3*43 = 129 > 128`). In BCS the *adversarial prover* builds the tree (free-start collision), unlike SLH-DSA's honest signer second-preimage model!
     - `24 B` (192-bit) Merkle nodes: **DISQUALIFIED** — fails classical 128-bit ($2^{96}$) and collapses under BHT at $Q = 2^{64}$ (`3*64 = 192`).
     - `32 B` (256-bit, SHAKE256-256): Passes classical 128-bit collision, Grover preimage ($2^{128}$), and memory-bounded quantum collision ($\ge 102\text{--}128\text{ b}$, NIST-PQ-128); unconstrained qRAM BHT ceiling is $Q = 2^{85.3}$.
     - `48 B` (384-bit, SHAKE256-384): **Strict Unconditional `2025/2166` QROM-128** — satisfies $Q^3 / 2^{384} \le 1$ up to $Q = 2^{128}$ even with **unlimited qRAM** and zero MAXDEPTH assumptions.
3. **Post-DKTTZ Proved Proximity Gaps & Mandatory Tower 8 / Tower 9 Challenge Fields:**
   - Capacity $1-\rho$ (`C1`) and Multiplicative Folded-RS (`C3`, `2^128-1` and `2^256-1` all-odd $\implies$ zero power-of-2 multiplicative subgroups, `Gate Lemma D`) are **KILLED** (`@redteam-dkttz`, #39/#40).
   - **Proved Surviving Radius (`C2 + C4a + C4b + C5b`):** BCIKS20 Johnson $\delta_{\text{J}}(m=4) = 1 - 1.125\sqrt{\rho}$ + **IACR ePrint 2026/2863** affine combiners $f(x) + (\alpha + \beta x)g(x)$ with error $O_{\rho,\eta}(1/|\mathbb{F}| + n^2/|\mathbb{F}|^2)$ over arbitrary characteristic-2 Cantor additive subspaces.
   - **Exact Field-Size Audit (no single-rep vs 2-rep undercount!):**
     - `Tower 7` ($\mathbb{F}_{2^{128}}$, `16 B`): At $N=2^{20}, \rho=1/16, m=4$, BCIKS20 gives `60.4 b` RBR and `2026/2863` ($C=2^{20}$) gives `108.0 b` RBR — **FAILS strict ROM-128 & QROM-128**.
     - `Tower 8` ($\mathbb{F}_{2^{256}}$, `32 B`): Single-rep gives **`188.4 b` BCIKS20 / `236.0 b` `2026/2863` RBR** — **PASSES strict ROM-128 (`>=128 b`) & QROM-85-BAL (`>=175 b`)**, but falls short of `260 b` RBR for strict QROM-128 ($Q=2^{128}$).
     - **`Tower 9` ($\mathbb{F}_{2^{512}}$, `64 B`, 1-rep):** Single-rep gives **`444.4 b` BCIKS20 / `492.0 b` `2026/2863` RBR** (`222.2 / 246.0 b` QROM $\gg 128\text{ b}$!) at $N=2^{20}, \rho=1/16$ (and `440.9 / 492.0 b` at $\rho=1/32$), and **strictly dominates 2-rep Tower 8** (`1x` Merkle tree + `64 B` folded leaves vs `2x` Merkle trees + `2*32 B` leaves: `241.84 / 287.63 KB` vs `~287.8 / 354.2 KB`!).
   - **Exact Leaf-Width Accounting:** Round-0 witness leaves live in $\mathbb{F}_{2^{128}}$ (`16 B`/elem); folded rounds $i \ge 1$ live in the exact challenge field (`32 B` Tower 8 for ROM-128/QROM-85; `64 B` Tower 9 for QROM-128).
4. **External 2025–2026 Proof-Size Baselines (all Classical ROM-128 / NIST Cat 1):**
   - **SmallWood+ (`2026/2961`):** `87 KB` (ML-DSA-44 ZK-PoK), `88 KB` (blind sig), `200 KB` (mdoc credential).
   - **Binius64 / FRI-Binius:** `250–500 KiB` at 128-bit classical ROM.
   - **WHIR (`2024/1586`):** `~70–114 KiB` conjectural capacity; `~114–250+ KiB` proved Johnson (classical ROM-128).

---

## 2. Mathematical Proof That `<20 KB` Is Impossible at 128-bit QROM-BCS (`2025/2166`)

For any binary Merkle tree of $M = (N/\rho)/k_{\text{pack}} = 2^h$ leaves ($h_{\text{bytes}} \ge 32\text{ B}$) opening $q$ random leaves, the exact expected deduplicated sibling count is:
$$E[S(M, q)] = \sum_{\ell=0}^{h-1} 2^{h-\ell}\left[\left(1 - \frac{2^\ell}{M}\right)^q - \left(1 - \frac{2^{\ell+1}}{M}\right)^q\right] \approx q\cdot(h - \log_2 q + 0.4427)$$
Empirically verified against 200 live canonical multi-proof trials per setting (`rel_err = 0.08%–0.26%`, e.g., $M=2^{20}, q=120 \implies E = 1,465.11$ vs empirical mean `1,463.90`, max `1,497`).
- Higher-arity $a$-ary Merkle trees strictly increase proof size ($(a-1)/\log_2 a$ uniquely minimized at $a=2$).
- Coset packing $k_{\text{pack}} = 2^b$ has convex optimum at $k_{\text{pack}} = 2$ (`32 B`) or $k_{\text{pack}} = 4$ (`48 B`).
- **Concrete Hard 1-Tree Lower Bounds (ZERO folding rounds, $w=20$ PoW, $\rho=1/32$, QROM-128):**
  - **Mythical Zero-Blowup Capacity Oracle** ($\delta = 1-\rho$, disproved for RS!): **`25.00 KB`** ($N=2^{16}$), **`31.75 KB`** ($N=2^{20}$), **`38.50 KB`** ($N=2^{24}$) at `32 B` hash — **ALL $> 20\text{ KB}$!**
  - **Proved Johnson Limit ($1 - \sqrt{\rho}$, 1-tree floor):** **`43.81 / 56.56 / 69.31 KB`** (`32 B`).
  - **Proved Johnson ($m=4$, 1-tree floor):** **`46.81 / 60.56 / 74.31 KB`** (`32 B`) and **`65.39 / 85.64 / 105.89 KB`** (`48 B` strict).
  - **Even packed bits** ($N_{\text{bits}} = 2^{20} \to 2^{13}$ $\mathbb{F}_{2^{128}}$ elems, $\rho=1/32, w=20$): QROM-128 1-tree floor is **`36.50 KB`** (`32 B`) / **`50.20 KB`** (`48 B`), standalone Cantor-WHIR is **`79.85 KB`** (`32 B`) / **`90.32 KB`** (`48 B`).

**Conclusion:** `<20 KB` at honest 128-bit QROM-BCS (`2025/2166`) is **mathematically impossible**.

---

## 3. Honest Proof-Size Pareto Tables (ROM-128 vs QROM-BCS `2025/2166`)

All proved rows use **Johnson $m=4$ ($\delta = 1 - 1.125\sqrt{\rho}$, 100% DKTTZ-immune)**, honest single-rep challenge fields (**Tower 8 `32 B`** for ROM-128/QROM-85; **Tower 9 `64 B`** for QROM-128), **$+ \lceil\log_2 R\rceil$ WHIR round query union bound**, and split PoW budget ($\sum 2^{w_i} \le 2^{20}$).

### Table 3A: Complete Rate $\times$ Security Regime Matrix for $N = 2^{20}$ (`16 MiB` Witness, Sizes in KB)

| Security Regime (Hash, PoW, Challenge Field) | $\rho$ | $q$ (1T) | 1T IdealCap *(Ref Only)* | 1T Proved Johnson ($m=4$) | WARP-Acc Step (`2025/753`) | **Cantor-WHIR Standalone** | Cantor-BaseFold Standalone |
|---|---|---:|---:|---:|---:|---:|---:|
| **`ROM-128-F128-w20`** (`32 B`, $w=20$, $\mathbb{F}_{2^{128}}$) | `1/8` | 82 | 20.12 | 41.44 | 81.94 | **97.77** *(b=4,dr=3,R=3)* | 123.50 |
| *(apples-to-apples vs Binius64/SmallWood+)* | `1/16` | 60 | 16.56 | 33.31 | 65.69 | **83.65** *(b=4,dr=3,R=3)* | 99.72 |
| | `1/32` | 47 | 14.59 | 28.31 | 55.69 | **75.05** *(b=4,dr=3,R=3)* | 85.09 |
| **`ROM-128-w0`** (`32 B`, $w=0$, Tower 8 `32 B`) | `1/8` | 97 | 24.47 | 49.06 | 102.31 | **135.24** *(b=4,dr=3,R=3)* | 182.59 |
| *(strict zero field-gap ROM-128)* | `1/16` | 70 | 20.16 | 39.19 | 80.88 | **116.62** *(b=4,dr=3,R=3)* | 147.16 |
| | `1/32` | 55 | 17.81 | 33.53 | 68.62 | **103.52** *(b=4,dr=3,R=3)* | 126.84 |
| **`ROM-128-w20`** (`32 B`, $w=20$, Tower 8 `32 B`) | `1/2` | 328 | 47.12 | 122.50 | 263.62 | **236.59** *(b=3,dr=2,R=4)* | 449.81 |
| *(strict zero field-gap ROM-128 + PoW)* | `1/4` | 131 | 27.94 | 59.66 | 125.62 | **150.80** *(b=4,dr=3,R=3)* | 220.31 |
| | `1/8` | 82 | 21.09 | 42.41 | 88.06 | **118.93** *(b=4,dr=3,R=3)* | 158.28 |
| | `1/16` | 60 | 17.53 | 34.28 | 70.44 | **102.80** *(b=4,dr=3,R=3)* | 129.12 |
| | `1/32` | 47 | 15.56 | 29.28 | 59.62 | **92.71** *(b=4,dr=3,R=3)* | 111.09 |
| **`QROM-85-BHT-BAL-w20`** (`32 B`, $Q=2^{85.3}$, T8) | `1/8` | 117 | 28.72 | 57.75 | 120.94 | **161.30** *(b=4,dr=3,R=3)* | 214.34 |
| *(balanced w/ 32B BHT ceiling)* | `1/16` | 85 | 23.75 | 46.41 | 96.25 | **137.46** *(b=4,dr=3,R=3)* | 173.69 |
| | `1/32` | 67 | 20.59 | 39.81 | 81.94 | **123.37** *(b=4,dr=3,R=3)* | 150.09 |
| **`QROM-128-32B-w0`** (`32 B`, $Q=2^{128}$, Tower 9 `64 B`) | `1/8` | 196 | 46.56 | 92.75 | 206.25 | **326.88** *(b=3,dr=2,R=4)* | 472.69 |
| *(NIST-PQ-128 / 128b Grover query)* | `1/16` | 143 | 38.69 | 75.25 | 164.62 | **285.69** *(b=3,dr=2,R=4)* | 375.41 |
| | `1/32` | 112 | 33.91 | 64.53 | 139.31 | **257.38** *(b=3,dr=2,R=4)* | 316.84 |
| **`QROM-128-32B-w20`** (`32 B`, $Q=2^{128}$, Tower 9 `64 B`) | `1/2` | 728 | 95.50 | 245.19 | 577.62 | **563.66** *(b=3,dr=2,R=4)* | 1288.59 |
| *(NIST-PQ-128 + Grover half-effect PoW)* | `1/4` | 290 | 57.25 | 121.16 | 274.81 | **375.94** *(b=3,dr=2,R=4)* | 635.97 |
| | `1/8` | 181 | 43.44 | 86.62 | 192.12 | **307.62** *(b=3,dr=2,R=4)* | 440.47 |
| | `1/16` | 132 | 36.22 | 70.25 | 153.25 | **268.34** *(b=3,dr=2,R=4)* | 349.88 |
| | `1/32` | 104 | 31.75 | 60.56 | 130.38 | **241.84** *(b=3,dr=2,R=4)* | 296.97 |
| **`QROM-128-48B-STRICT-w0`** (`48 B`, $Q=2^{128}$, T9) | `1/16` | 143 | 54.05 | 106.45 | 235.98 | **342.52** *(b=4,dr=3,R=3)* | 451.19 |
| *(unconditional `2025/2166`, 0 qRAM)* | `1/32` | 112 | 47.28 | 91.34 | 199.95 | **307.91** *(b=4,dr=3,R=3)* | 385.62 |
| **`QROM-128-48B-STRICT-w20`** (`48 B`, $Q=2^{128}$, T9) | `1/8` | 181 | 60.70 | 122.33 | 274.86 | **371.24** *(b=4,dr=3,R=3)* | 521.47 |
| *(unconditional `2025/2166` + PoW)* | `1/16` | 132 | 50.50 | 99.30 | 219.61 | **321.79** *(b=4,dr=3,R=3)* | 420.80 |
| | `1/32` | 104 | 44.17 | 85.64 | 187.05 | **287.63** *(b=4,dr=3,R=3)* | 361.56 |

### Table 3B: Scaling Across Witness Sizes $N \in \{2^{16}, 2^{20}, 2^{24}\}$ & Packed Bits ($w=20$, $\rho=1/32$)

| Witness Size | `ROM-128-F128` (WHIR) | `ROM-128` T8 (1T / WHIR) | `QROM-85-BAL` T8 (WHIR) | `QROM-128-32B` T9 (1T / WHIR / BF) | `QROM-128-48B-STRICT` T9 (1T / WHIR / BF) |
|---|---:|---:|---:|---:|---:|
| **$N_{\text{bits}} = 2^{20}$** ($2^{13}$ $\mathbb{F}_{2^{128}}$ elems) | `31.20 KB` | `18.34 / 39.41 KB` | `48.07 KB` | `36.50 / 79.85 / — KB` | `50.20 / 90.32 / — KB` |
| **$N = 2^{16}$** (`1 MiB`) | `48.95 KB` | `23.03 / 60.64 KB` | `80.36 KB` | `46.81 / 156.73 / 186.31 KB` | `65.39 / 181.20 / 213.59 KB` |
| **$N = 2^{20}$** (`16 MiB`) | `75.05 KB` | `29.28 / 92.71 KB` | `123.37 KB` | `60.56 / 241.84 / 296.97 KB` | `85.64 / 287.63 / 361.56 KB` |
| **$N = 2^{24}$** (`256 MiB`) | `101.28 KB` | `35.53 / 123.41 KB` | `165.91 KB` | `74.31 / 325.16 / 461.38 KB` | `105.89 / 391.83 / 560.56 KB` |

---

## 4. Executable End-to-End Mini Cantor-WARP Prototype Verification

Implemented and executed in `warp_budget_proto.py` (`python -B`, stdlib-only, `14.48 s`):
1. **Bit-Exact Cantor Binary Tower (`F_0 .. F_9 = GF(2^512)`):** Matches Track A `cantor_field.rs` and `TrackBGate.CantorTower` (`128/128` $\mathbb{F}_{2^{128}}$, `32/32` $\mathbb{F}_{2^{256}}$, `16/16` $\mathbb{F}_{2^{512}}$, all 9 Artin–Schreier defining equations $w_k^2 + w_k = \beta_k$ verified, `inv(0) = 0`).
2. **Coset-Streaming Cantor Additive NTT Parity:** Exact Lin–Chung–Han / Cantor novel polynomial basis over $D_m \subset \mathbb{F}_{2^{128}}$ ($N = 128, \rho = 1/8, n = 1,024$). Coset-streaming (`B = 16`) matches In-RAM NTT **100% bit-for-bit**, matches inverse NTT (`128/128`), and matches the direct novel-basis oracle (`32/32`).
3. **Live Streaming Prover & Verifier (`2026/2863` Affine Combiner + Streaming Sumcheck + Multi-Round Cantor-RS Folding + Canonical Dedup Binary Merkle Multi-Proofs):**
   - **Honest Acceptance:** **`16 / 16` (100% PASS)**; streaming Merkle frontier peak = **`9` slots = `288 B`**.
   - **Active Tamper Rejection:** **`64 / 64` (100% REJECTED)** across all 10 attack classes (`bad_claimed_sum`, `bad_sumcheck_poly`, `bad_mle_eval`, `bad_w0_leaf`, `bad_w1_affine_leaf`, `bad_merkle_sib_w0`, `bad_folded_layer_leaf`, `bad_folded_merkle_sib`, `bad_final_poly`, `bad_root_commitment`).

---

## 5. Exact `<1 MB RAM` Streaming Prover Feasibility & Hong–Kung Tradeoff

Every byte of working RAM is explicitly accounted for (**zero hidden $O(N)$ buffers**, honest field widths for Tower 8 `32 B` and Tower 9 `64 B`):
- **Mode A (1D Pure-RAM Coset-Streaming Cantor-WHIR, 0 disk spill):**
  - Round-0 NTT chunk $B_0 = 2^{14}$ over $\mathbb{F}_{2^{128}}$ (`256 KiB`), reused for sumcheck in-RAM cap (`log_cap = 12` $\implies 2\cdot 4096\cdot 32 = 256\text{ KiB}$ for Tower 8; `log_cap = 11` $\implies 2\cdot 2048\cdot 64 = 256\text{ KiB}$ for Tower 9).
  - **Round 1+ ($N/2^b$ elements over Tower 8/9, $>1\text{ MiB}$ for $N \ge 2^{20}$):** Also **coset-streamed on-the-fly** directly from the read-only witness stream (never materialized as an $O(N/2^b)$ array!).
  - **In-RAM Proof Assembly Buffer (`assert >= actual_t9_48b`):** `208 / 304 / 416 KiB` (strictly exceeding actual Tower-9 `48 B` standalone proofs `181.20 / 287.63 / 391.83 KiB`), plus `3.8–5.4 KiB` 4-layer `48 B` Merkle frontiers and `30.8 KiB` twiddle/Keccak/transcript/stack overhead.
- **Mode B (Chunk-Accumulated Cantor-WARP IVC, $B = 2^{13} = 8,192$ elems, 1 linear pass):**
  - Holds folded running accumulator `Acc` at honest extension width (`256 KiB` Tower 8 `32 B`; `512 KiB` Tower 9 `64 B`) + `128 KiB` raw $\mathbb{F}_{2^{128}}$ input chunk + `192 / 256 KiB` decider proof buffer (`>= 181.20 KiB` Tower-9 `48 B` chunk proof!) + `30.8 KiB` fixed overhead + `1.6 KiB` frontiers.
  - Karatsuba multiplication overhead vs $\mathbb{F}_{2^{128}}$ honestly billed at **`3x`** (Tower 8) and **`9x`** (Tower 9)!

| Witness $N$ (Raw $\mathbb{F}_{2^{128}}$) | Mode A: 1D Pure-RAM WHIR Peak RAM (Proof Buf) | Mode A Passes / Muls / Est. AVX2 Rust | Mode B: WARP-IVC ($B = 2^{13}$) Peak RAM (T8 / T9) | Mode B 1-Pass Est. AVX2 Rust (T8 `3x` / T9 `9x`) |
|---|---:|---|---:|---:|
| **$N = 2^{16}$** (`1 MiB`) | **`497.84 KiB`** (`208 KiB` buf, `<1 MiB` PASS) | `64` cosets, `5/6` SC passes, `2^{24.3}` muls, **`0.08 s` (FAST)** | **`607.62 / 927.62 KiB`** (`<1 MiB` PASS) | **`0.16 s / 0.49 s`** |
| **$N = 2^{20}$** (`16 MiB`) | **`595.53 KiB`** (`304 KiB` buf, `<1 MiB` PASS) | `1,024` cosets, `9/10` SC passes, `2^{30.7}` muls, **`7.18 s` (FEASIBLE)** | **`607.62 / 927.62 KiB`** (`<1 MiB` PASS) | **`2.62 s / 7.85 s`** |
| **$N = 2^{24}$** (`256 MiB`) | **`723.28 KiB`** (`416 KiB` buf, `<1 MiB` PASS) | `16,384` cosets, `13/14` SC passes, **`2^{38.5}` muls (`~1,506 s` — HONG-KUNG WALL!)** | **`607.62 / 927.62 KiB`** (`<1 MiB` PASS) | **`41.88 s / 125.63 s`** |

**Comparison to InkPool Phase 8 Precedent:** InkPool Phase 8 (`rust_p8_bench.json`) verified **`136.0–192.0 KiB`** OS peak RSS delta (`<200 KiB` across all 7 profiles). Track B extends that exact frontier/chunk-streaming discipline to Cantor Additive NTT + sumcheck (`498–928 KiB < 1,024 KiB` even under full Tower 9 `64 B` + `48 B` Merkle strictness!), while honestly flagging the Hong–Kung quadratic wall at $N = 2^{24}$ for 1D Pure-RAM.

---

## 6. Go / Conditional-Go / No-Go Input for Track B Phase 1

- **Verdict Input:** **CONDITIONAL-GO** (NO-GO on mathematically impossible `<20 KB` at QROM-128; **GO** on honest Post-DKTTZ rescoped Pareto).
- **Honest Rescoped Phase 1 Standalone Cantor-WHIR Targets ($N = 2^{20}$, $\rho = 1/32$, $w=20$, Johnson $m=4$ + `2026/2863`):**
  1. `ROM-128` (1-rep Tower 8 $\mathbb{F}_{2^{256}}$, `32 B` SHAKE256): **`92.71 KB`** (`<95 KB` target — beats `Binius64` `250–500 KB` by 2.7×–5.4× and matches `SmallWood+` `87–200 KB`!).
  2. `QROM-85-BHT-BAL` (1-rep Tower 8 $\mathbb{F}_{2^{256}}$, `32 B` SHAKE256): **`123.37 KB`** (`<130 KB` target).
  3. `QROM-128-32B` (`2025/2166` $Q=2^{128}$ Grover query, 1-rep Tower 9 $\mathbb{F}_{2^{512}}$, `32 B` NIST-PQ-128): **`241.84 KB`** (`<245 KB` target — still beats `Binius64` even at 2× QROM queries + `64 B` field!).
  4. `QROM-128-48B-STRICT` (unconditional `2025/2166`, 1-rep Tower 9 $\mathbb{F}_{2^{512}}$, `48 B` SHAKE256-384): **`287.63 KB`** (`<295 KB` target).
  5. Peak Prover Working RAM: **`<1 MiB`** (`596 KiB` 1D Pure-RAM WHIR / `608 KiB` T8 or `928 KiB` T9 WARP-IVC, verified via OS RSS on isolated child process in Phase 1).
