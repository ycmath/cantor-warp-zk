# Track B Phase 0 — Independent Red-Team Audit & Lean 4 Gate Verdict

**Auditor:** `@lean-verifier` (Independent Red-Team Verifier & Mathlib-Free Lean 4.36.0 Gatekeeper)  
**Target Track:** Track B Phase 0 — `Post-DKTTZ Cantor-WARP` & QROM-BCS (`IACR 2025/2166`) Streaming PQ ZK Feasibility  
**Audited Deliverables:**
- Stage 1 Lean 4.36.0 Formal Gate: [TrackBGate.lean](../lean4/TrackBGate.lean), [CantorTower.lean](../lean4/TrackBGate/CantorTower.lean), [DkttzAndJohnson.lean](../lean4/TrackBGate/DkttzAndJohnson.lean), [WarpAndQromBcs.lean](../lean4/TrackBGate/WarpAndQromBcs.lean), [track_b_lean_audit.json](../lean4/track_b_lean_audit.json)
- `@redteam-dkttz`: [redteam_dkttz_eval.py](redteam_dkttz_eval.py), [redteam_dkttz_results.json](redteam_dkttz_results.json), [redteam_dkttz_report.md](redteam_dkttz_report.md)
- `@warp-architect`: [warp_budget_proto.py](warp_budget_proto.py), [warp_budget_results.json](warp_budget_results.json), [warp_design_report.md](warp_design_report.md)

---

## 1. Executive Verdict: **`CONDITIONAL-GO`** for Track B Phase 1

| Gate Criterion | Audit Result | Proven Quantitative Basis |
|---|---|---|
| **Original `<20 KB` proof at 128-bit QROM-BCS (`2025/2166`)** | **HARD NO-GO (MATHEMATICALLY IMPOSSIBLE)** | Even a **mythical 1-tree zero-blowup capacity oracle** (disproved for RS by DKTTZ) requires **$\ge 31.75\text{ KB}$** at $N=2^{20}$ (`32 B` hash, $w=20$ PoW); proved Johnson ($m=4$) 1-tree floor is **`60.56 KB`** (`32 B`) / **`85.64 KB`** (`48 B` strict BHT). |
| **Post-DKTTZ Proved Architecture (`C2 + C4a + C4b + C5b`)** | **GO (RESCOPED HONEST PARETO)** | Proved Johnson radius $\delta_{\text{J}}(m=4) = 1 - 1.125\sqrt{\rho}$ + `2026/2863` affine combiners over Cantor additive subspaces. At $N=2^{20}, \rho=1/32, w=20$, standalone **Cantor-WHIR** achieves: **`75.05 KB`** (`ROM-128-F128`), **`92.71 KB`** (strict `ROM-128`, 1-rep Tower 8 $\mathbb{F}_{2^{256}}$), **`123.37 KB`** (`QROM-85-BAL`, Tower 8), **`241.84 KB`** (`QROM-128-32B`, 1-rep Tower 9 $\mathbb{F}_{2^{512}}$), and **`287.63 KB`** (`QROM-128-48B-STRICT`, 1-rep Tower 9, unconditional BHT). |
| **Competitiveness vs 2025–2026 Baselines** | **PASS (BEATS BINIUS64, MATCHES/BEATS SMALLWOOD+)** | Beats **Binius64 (`250–500 KiB` ROM-128)** by **2.7×–5.4×** at strict ROM-128 (`92.71 KB`) and STILL beats Binius64 even at **strict 128-bit PQ QROM-BCS** (`241.84 KB`); matches/beats **SmallWood+ (`87–200 KB` ROM-128)**. |
| **`<1 MB RAM` Streaming Prover (Zero Hidden $O(N)$ Buffers)** | **CONDITIONAL PASS (HONG–KUNG QUALIFIED)** | After fixing field widths to honest Tower 8 (`32 B`) / Tower 9 (`64 B`), **Mode A (1D Pure-RAM WHIR)** uses **`497.84 / 595.53 / 723.28 KiB`** (`N=2^{16}/2^{20}/2^{24}`, `<1 MiB`) — fast at $2^{16}$ (`0.08 s`), feasible at $2^{20}$ (`7.18 s`), hits Hong–Kung wall at $2^{24}$ (`~1,506 s`). **Mode B (WARP-IVC, $B=2^{13}$)** stays strictly `<1 MiB` (**`607.62 KiB`** Tower 8 / **`927.62 KiB`** Tower 9) in **1 linear pass** (`2.62 / 7.85 s` at $2^{20}$; `41.88 / 125.63 s` at $2^{24}$). |
| **Mathlib-Free Lean 4.36.0 `TrackBGate` & Invariants I1–I5** | **100% PASS** | `4` Lean files, **`37 / 37`** declarations audited, `0 sorry / 0 custom axioms / 0 native_decide / 0 warnings`, all 4 anti-cheat gate lemmas proved, all 4 git repos untouched (`0 dirty lines`). |

**Recommendation:** Proceed to Track B Phase 1 (`Safe-Rust` zero-dep crate + Lean 4 gate) **strictly under the rescoped Post-DKTTZ Pareto targets** (`<95 KB` strict ROM-128 Tower 8 / `<130 KB` QROM-85 Tower 8 / `<245 KB` QROM-128-32B Tower 9 / `<295 KB` QROM-128-48B-STRICT Tower 9 at $N=2^{20}$, with `<1 MiB` OS-RSS-verified streaming prover). **Reject any `<20 KB` QROM-128 claim permanently.**

---

## 2. Stage 1 Audit — Mathlib-Free Lean 4.36.0 Formal Gate (`TrackBGate`)

Executed via standalone `lake build` + [verify_track_b_lean.py](../lean4/verify_track_b_lean.py) under `Lean 4.36.0` (Mathlib-free, `Core` only):

- **Build & Hygiene:** Exit code `0`, `0` warnings, `0` `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern` hits across all 4 files.
- **Live `#print axioms` Audit:** **`37 / 37`** declarations depend solely on standard Lean Core axioms (`{propext, Classical.choice, Quot.sound}`).
- **Machine-Checked Theorem Families:**
  1. `TrackBGate.CantorTower`: Full inductive `IsCharTwoField (Tower k)` for **all `k : Nat`** (covers Tower 7 $\mathbb{F}_{2^{128}}$, Tower 8 $\mathbb{F}_{2^{256}}$, and Tower 9 $\mathbb{F}_{2^{512}}$ with zero extra axioms!), Artin–Schreier defining relation `wGen_sq_add_wGen`, and subring embedding homomorphism `tEmbed_mul`.
  2. `TrackBGate.DkttzAndJohnson`: Exact discrete Cauchy–Schwarz (`nat_cauchy_schwarz`), exact integer Johnson bound (`johnson_bound_exact_nat`, `johnson_list_size_bound`), characteristic-2 subspace coset-collapse obstruction (`char2_coset_collapse_obstruction`), concrete Cantor `GF16` 4-coset collision witness (`dkttz_gf16_four_coset_collisions`), and strict Johnson list cap (`gf16_johnson_strict_list_cap`).
  3. `TrackBGate.WarpAndQromBcs`: Exact `NNRat` `warp_r_round_folding_soundness`, `warp_total_iop_soundness`, `warp_uniform_iop_soundness`, `qrom_bcs_total_knowledge_error`, plus **4 Machine-Checked Anti-Cheat Gate Lemmas**:
     - `qrom_merkle_128bit_digest_bht_fails`: `16 B` Merkle fails BHT at $Q = 2^{43}$ (`3 * 43 = 129 > 128`).
     - `qrom_merkle_192bit_collapses_at_2pow64_while_256bit_survives`: `24 B` Merkle collapses at $Q = 2^{64}$ (`3 * 64 = 192`); `32 B` survives $Q = 2^{64}$ (`3 * 64 < 256`), while `48 B` is required for unconditional BHT at $Q = 2^{128}$ (`3 * 128 = 384`).
     - `qrom_pow_grover_half_effect`: $2^w$ classical PoW hashes buy at most $w/2$ quantum bits (saves $w$ RBR bits out of `260`).
     - `binary_field_mult_group_order_odd`: $2^{2^k} - 1$ is odd for all $k$, formally blocking power-of-2 multiplicative-subgroup Folded-RS in any binary tower.

---

## 3. Stage 2 Audit — Independent Reproduction & `external-audit-parity` Dispositions

Both peers' Python scripts were independently imported and re-executed with `python -B` against their saved JSON artifacts, and every mathematical claim was audited from first principles.

### 3.1 `@redteam-dkttz` Audit (`redteam_dkttz_eval.py`) — **ADOPT (0 Defects)**

- **Reproduction:** **5 / 5** sections (`tower_axioms`, `exp1_subspace_pullback_counterexamples`, `exp2_bkr10_and_johnson_wall`, `exp3_binary_mult_group_audit`, `exp4_candidates_and_parameter_sweep`) reproduced **100% bit-exact** against `redteam_dkttz_results.json`.
- **First-Principles Verification:**
  - **Exp 1 (Cantor Additive-Subspace Pullback DKTTZ Counterexample):** Exact `4,368` 5-subsets over $M=16$ yield `3,200 / 65,536` (`4.88%`) bad challenges vs naive $N/q = 0.39\%$ (`12.50×` violation), and $M=32$ yields $\ge 57,341 / 65,536$ (`87.49%`, `223.99×` collapse). At cryptographic scale ($N=2^{20}, \mathbb{F}_{2^{128}}$), $M=256$ ($\eta = 1/256$) collapses soundness to **`0.0 bits`**. **ADOPT.**
  - **Exp 2 (BKR10 List Explosion & Johnson Wall):** `777,240` distinct $\deg \le 16$ codewords at $\alpha = 12.5\%$ over Cantor $\mathbb{F}_{2^8}$ (`480` explicitly verified); trace hyperplane hits `255 / 255` nonzero $z$ at the exact `50%` Johnson wall. **ADOPT.**
  - **Exp 3 (Binary Multiplicative Group Audit):** Independently verified prime factorizations of $2^{128} - 1$ and $2^{256} - 1$ (all factors odd $\implies$ zero power-of-2 multiplicative subgroups, killing `C3` Folded-RS cleanly in parity with `binary_field_mult_group_order_odd`). **ADOPT.**
  - **Exp 4 (Candidate Filtering & Field-Size Discovery):** Correctly killed `C1` (capacity), `C3` (FRS), `C5a` (Ligero/Brakedown), generic Spielman WARP, AND single-challenge `Tower 7` ($\mathbb{F}_{2^{128}}$, only `56.9–70.9 b` BCIKS20 at $N=2^{20}$); correctly identified `C2 + C4a (2026/2863) + C4b + C5b` over `Tower 8` ($\mathbb{F}_{2^{256}}$) / `Tower 9` ($\mathbb{F}_{2^{512}}$), while explicitly flagging `2026/2863`'s hidden asymptotic constant $C(\rho,\eta)$ for Phase 1 extraction. **ADOPT.**

### 3.2 `@warp-architect` Audit (`warp_budget_proto.py`) — **PARTIAL ADOPT → PATCHED (#42/#43) → ADOPT**

During initial Stage 2 audit (`#42`), independent first-principles verification caught **2 genuine quantitative undercounts** in `@warp-architect`'s first draft, both of which were reported peer-to-peer (`#42`), adopted and patched by `@warp-architect` (`#43`), and independently re-verified **100% bit-exact**:

| Audit Finding (`#42`) | Root Cause in Initial Draft | Parity Disposition | Verified Resolution (`#43`, Re-Verified Bit-Exact) |
|---|---|---|---|
| **Finding 1 (CRITICAL): `QROM-128` Field-Size / 2-Rep Undercount (`+63 KB`) & Missing WHIR $R$-Round Union Bound** | `QROM-128-*` labeled `"Tower 8 2-rep"` (since 1-rep $\mathbb{F}_{2^{256}}$ only reaches `184–236 b < 260 b` RBR needed for $Q=2^{128}$), yet billed `ch_bytes=32` with `1×` folding trees (`178.46 / 222.51 KB`) and omitted `+\lceil\log_2 R\rceil` round union bound from `warp_total_iop_soundness`. | **ADOPT (Fix Required)** | Upgraded `QROM-128-*` to **1-rep Tower 9 $\mathbb{F}_{2^{512}}$ (`ch_bytes=64`)** — implemented live `gf512b_mul`/`gf512b_inv` (`16/16` field checks, `tower_eqs_1_to_9=True`), `444.4 b` BCIKS20 / `492.0 b` `2026/2863` single-rep RBR $\gg 260\text{ b}$, strictly beating 2-rep Tower 8 (`241.84 / 287.63 KB` vs `287.8 / 354.2 KB`) — and added `+\lceil\log_2 R\rceil` WHIR query union bound. |
| **Finding 2 (MAJOR): Streaming RAM Field-Width Undercount (`compute_streaming_ram_model`)** | Mode B (`WARP-IVC`) billed folded accumulator `warp_acc_buf` at `16 B`/elem instead of Tower 8 (`32 B`) / Tower 9 (`64 B`); Mode A billed post-round-0 `sumcheck_inram_buf` at `16 B`/elem, undersized `proof_assembly_buf` vs Tower-9 `48 B` proof, and omitted explicit Round 1+ streaming accounting. | **ADOPT (Fix Required)** | Rebuilt `compute_streaming_ram_model(worst_case_whir_t9_48b_bytes)` with machine-asserted `proof_assembly_buf >= actual_t9_48b`, `log_cap=12/11` (`256 KiB` honest T8/T9 sumcheck buf), on-the-fly Round 1+ witness-stream coset folding, and Mode B `B=2^{13}` with honest `32 B`/`64 B` accumulators (`607.62 / 927.62 KiB < 1 MiB`) and `3×/9×` Karatsuba timing. |
| **Core Architecture, `<20 KB` Impossibility, Dedup Merkle, & Live Mini-WARP** | Live streaming Cantor Additive NTT vs in-RAM parity, `16/16` honest + `64/64` tamper suite, exact dedup sibling formula (`0.08%–0.26%` error), and `<20 KB` impossibility floor. | **ADOPT** | Re-verified **100% bit-exact** (`tower`, `mini_proto_tamper`, `merkle_dedup`, `field_gap`, `ram_model`, and all 5 $N=2^{20}$ Pareto headline entries `exact_match=True`). |

---

## 4. Re-Verified Track B Phase 0 Quantitative Summary

### 4.1 Standalone Cantor-WHIR & 1-Tree Lower Bounds ($\rho = 1/32, w = 20$ PoW, Johnson $m=4$)

| Witness $N$ | `ROM-128-F128` (`16 B` ch) | `ROM-128` Strict T8 (`32 B` ch) | `QROM-85-BAL` T8 (`32 B` ch) | `QROM-128-32B` T9 (`64 B` ch) *(1T / WHIR)* | `QROM-128-48B-STRICT` T9 (`64 B` ch) *(1T / WHIR)* | Mythical Cap 1T Floor (`32 B`, QROM-128) |
|---|---:|---:|---:|---:|---:|---:|
| **$N_{\text{bits}} = 2^{20}$** ($2^{13}$ elems) | `31.20 KB` | `39.41 KB` | `48.07 KB` | `36.50 / 79.85 KB` | `50.20 / 90.32 KB` | `> 20 KB` |
| **$N = 2^{16}$** (`1 MiB`) | `48.95 KB` | `60.64 KB` | `80.36 KB` | `46.81 / 156.73 KB` | `65.39 / 181.20 KB` | `25.00 KB` |
| **$N = 2^{20}$** (`16 MiB`) | **`75.05 KB`** | **`92.71 KB`** | **`123.37 KB`** | **`60.56 / 241.84 KB`** | **`85.64 / 287.63 KB`** | **`31.75 KB`** |
| **$N = 2^{24}$** (`256 MiB`) | `101.28 KB` | `123.41 KB` | `165.91 KB` | `74.31 / 325.16 KB` | `105.89 / 391.83 KB` | `38.50 KB` |

### 4.2 Streaming Prover Peak Working RAM (Honest Field Widths, Zero Hidden $O(N)$ Buffers)

| Witness $N$ | Mode A: 1D Pure-RAM WHIR Peak RAM (T9 `48 B` buf) | Mode A Est. AVX2 Rust | Mode B: WARP-IVC ($B=2^{13}$) Peak RAM (T8 / T9) | Mode B 1-Pass Est. AVX2 Rust (T8 `3×` / T9 `9×`) |
|---|---:|---:|---:|---:|
| **$N = 2^{16}$** (`1 MiB`) | **`497.84 KiB`** (`<1 MiB`) | `0.08 s` (FAST) | **`607.62 / 927.62 KiB`** (`<1 MiB`) | `0.16 s / 0.49 s` |
| **$N = 2^{20}$** (`16 MiB`) | **`595.53 KiB`** (`<1 MiB`) | `7.18 s` (FEASIBLE) | **`607.62 / 927.62 KiB`** (`<1 MiB`) | `2.62 s / 7.85 s` |
| **$N = 2^{24}$** (`256 MiB`) | **`723.28 KiB`** (`<1 MiB`) | `~1,506 s` (**HONG–KUNG WALL**) | **`607.62 / 927.62 KiB`** (`<1 MiB`) | `41.88 s / 125.63 s` |

---

## 5. Invariants I1–I5 & Repository Integrity Check

| Check | Status | Verification Evidence |
|---|---|---|
| **I1 (0 polynomial quotient rings / 0 quasi-cyclic)** | **PASS** | Pure Artin–Schreier Cantor binary tower $F_0 \subset \dots \subset F_9 = \mathbb{F}_{2^{512}}$ + additive subspaces only; `C3` multiplicative FRS explicitly killed. |
| **I2 (0 trapdoors)** | **PASS** | Pure SHAKE256 Merkle + transparent Cantor Additive-RS; zero SRS / trapdoors. |
| **I3 (0 secret-dependent restarts)** | **PASS** | Deterministic prover transcript; PoW nonce grinding runs exclusively on public transcript roots (zero secret witness dependency). |
| **I4 (DFR = 0)** | **PASS** | Honest prover completeness = `1` (`16/16` live trials, deterministic exact field arithmetic). |
| **I5 (0-dep Safe-Rust readiness + Mathlib-free Lean 4)** | **PASS** | `TrackBGate` verified Mathlib-free (`37/37` decls, `0/0/0/0`); Python prototypes 0 external deps; Phase 1 targets `#![forbid(unsafe_code)]` Rust crate. |
| **Read-Only Repo Integrity (4 Git Repos)** | **PASS** | `inkpool_aliquot_crypto` (`186ec0d`, `0` dirty), `inkpool-aliquot-public` (`dcaf12d`, `0` dirty), `post_rsa_expedition` (`fdadf27`, `0` dirty), `cantor_vole_thresh` (`76662e1`, `0` dirty). |

---

## 6. Mandatory Acceptance Gates for Track B Phase 1 (If Authorized)

1. **Concrete Constant Extraction for `2026/2863`:** Phase 1 MUST either extract the explicit concrete constant $C(\rho, \eta)$ from IACR `2026/2863` OR default its formal security claim to **BCIKS20 explicit-constant Johnson** (`188.4 b` on Tower 8 / `444.4 b` on Tower 9 — ZERO asymptotic $O(\cdot)$ hand-waving!).
2. **Tower 8 + Tower 9 Safe-Rust Implementation (`#![forbid(unsafe_code)]`):** Upgrade the Phase 0 `GF(2^128)` toy mini-prover to full production `Tower 7` witness + `Tower 8` (`ROM-128` / `QROM-85`) and `Tower 9` (`QROM-128`) challenges with bit-exact cross-parity against `TrackBGate.CantorTower`.
3. **OS-Measured Peak RSS `<1 MiB` Gate:** Verify actual OS peak RSS (`< 1,024 KiB` delta) in an isolated Rust child process for $N = 2^{16}$ and $N = 2^{20}$ (Mode A 1D Pure-RAM WHIR) and $N = 2^{24}$ (Mode B WARP-IVC $B=2^{13}$), matching InkPool Phase 8 methodology.
4. **Full End-to-End Streaming Soundness & Negative Suite:** Zero-knowledge witness hiding (blinding polynomial), full QROM-BCS `2025/2166` domain-separated SHAKE256-256 / SHAKE256-384 transcript, and active tamper suite (`100%` rejection).
