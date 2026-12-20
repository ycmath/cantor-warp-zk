# Cantor-WARP ZK (`Post-DKTTZ` Streaming Post-Quantum ZK over Cantor Binary Towers)

**Author:** Won Chul Yang (Independent Researcher) · [`wcy0969@gmail.com`](mailto:wcy0969@gmail.com) · [ORCID 0009-0004-6447-2688](https://orcid.org/0009-0004-6447-2688)  
**Repository:** <https://github.com/ycmath/cantor-warp-zk> · **Zenodo DOI:** [10.5281/zenodo.25448670](https://doi.org/10.5281/zenodo.25448670) (`v1.0.0`: [10.5281/zenodo.25448671](https://zenodo.org/records/25448671)) · **HAL Preprint:** [`hal-05917384v1`](https://hal.science/hal-05917384) ([record](https://hal.science/view/index/docid/5917384)) · **License:** [MIT](LICENSE) (code, Lean 4 proofs, ledgers) / CC BY 4.0 (manuscript) · **Citation:** [CITATION.cff](CITATION.cff)

Zero-dependency `#![forbid(unsafe_code)]` Safe-Rust + Mathlib-free Lean 4.36.0 (`7 files | 73/73 decls | 0 sorry / 0 custom axioms / 0 native_decide / 0 warnings`) + reproducible 22-page LNCS manuscript for **Post-DKTTZ Cantor-WHIR / Cantor-WARP** under strict **QROM-BCS (`IACR 2025/2166`)** security and **BCIKS20 explicit-constant Johnson ($m=4$)** proximity bounds.

## 5 Invariants (I1--I5)
- **I1:** Zero polynomial quotient rings / zero quasi-cyclic codes (pure Artin--Schreier Cantor binary tower `F_0 .. F_9 = GF(2^512)` and additive subspaces only).
- **I2:** Zero trapdoors (transparent SHAKE256-256 / SHAKE256-384 binary Merkle commitments).
- **I3:** Zero secret-dependent restarts (deterministic prover; PoW runs exclusively on public transcript roots).
- **I4:** `DFR = 0` (exact completeness under coset-streaming NTT and vanishing-subspace / zero-sum ZK blinding).
- **I5:** Zero-dependency `#![forbid(unsafe_code)]` Safe-Rust + Mathlib-free Lean 4.36.0 (`TrackBGate`).

## Verified Phase 2 Highlights (`results/trackb_phase2_bench.json`)
- **Mode A Cantor-WHIR ($N = 2^{20}$, $\rho_0 = 1/32, w = 20$, BCIKS20 $m=4$):**
  - `Rom128` (Tower 8, 32 B): **`92.73 KB`** (`94,960 B`), `71.05 s` (1T) / **`32.36 s` (4T, `13.42x`)**, verify `51.72 ms`, RSS delta `740 / 884 KiB`
  - `Qrom85` (Tower 8, 32 B): **`123.70 KB`** (`126,672 B`), `78.30 s` (1T) / **`34.22 s` (4T, `12.94x`)**, verify `78.98 ms`, RSS delta `660 / 920 KiB`
  - `Qrom128-32B` (Tower 9, 32 B): **`242.42 KB`** (`248,240 B`), `117.80 s` (1T) / **`59.87 s` (4T, `13.16x`)**, verify `427.71 ms`, RSS delta `812 / 1,004 KiB`
  - `Qrom128-48B` (Tower 9, 48 B strict BHT): **`287.19 KB`** (`294,080 B`), `112.73 s` (1T) / **`57.12 s` (4T, `13.99x`)**, verify `334.53 ms`, RSS delta `724 / 872 KiB`
- **Mode B One-Pass Linear WARP-IVC ($B = 2^{13}$, $N = 2^{24}$ `256 MiB` witness):**
  - Tower 8 (`32 B`, `216 B` receipt): `3.45 s` (1T) / **`1.60 s` (4T, `11.75x`, ~`160 MiB/s`)**, RSS delta `496 / 548 KiB`
  - Tower 9 (`48 B`, `360 B` receipt): `4.35 s` (1T) / **`2.36 s` (4T, `11.71x`, ~`108 MiB/s`)**, RSS delta `772 / 800 KiB`
- **Assurance Gates:** `28/28` isolated OS peak RSS runs `< 1,024 KiB` (`1T` and `4T`), `70/70` active tamper rejection across 11 fault classes, `0` scalar `div`/`idiv` in release assembly, and `7/7` Dudect constant-time passes (`max |t| = 1.9248 < 4.5`, 50k samples/target).

## Manuscript & Endorser-Free Archival Kit
- `paper/cantor_warp_zk.pdf` (`22 pp`, SHA-256 `6b5ac275e58792adb7f203aa915238dcb319c5558faa7ff3796e25bc03fcdd8a`)
- `cantor_warp_zk_anon.pdf` (`22 pp`, double-blind `0` leaks, SHA-256 `c5a2d2af22ecacd75e737591bdcc22f16e54c879fcd4d209f324186f25044a69` — published in GitHub Release `v1.0.0` assets and reproducible via `python3 -B paper/build_paper.py`, omitted from the git tree)
- `HAL_OSF_SUBMISSION_KIT.md` — OSF Preprints + HAL + Zenodo + optional IACR ePrint submission kit (zero arXiv endorsement required)
- `CITATION.cff` & `.zenodo.json` — canonical citation and Zenodo software-archival metadata (`Won Chul Yang`, ORCID `0009-0004-6447-2688`, `MIT`)

## Directory Layout
- `phase0/` — Verified Track B Phase 0 Red-Team First audit (`redteam_dkttz`, `warp_budget_proto`, `phase0_track_b_verdict.md`).
- `lean4/` — Standalone Mathlib-free Lean 4.36.0 `TrackBGate` formal proof gate & axiom auditor (`7 files | 73/73 decls | 0/0/0/0`).
- `crates/cantor_warp_zk/` — Zero-dependency Safe-Rust streaming Cantor-WHIR & WARP-IVC crate (`#![forbid(unsafe_code)]`).
- `scripts/` — Isolated child-process OS Peak RSS measurement harness (`measure_rss.py`).
- `results/` — Machine-verified Phase 1 & Phase 2 benchmark JSON ledgers and independent audit verdicts.
- `paper/` — Modular LNCS manuscript (`sections/`, `figures/`, `references.bib`, `verify_paper_numbers.py`, `build_paper.py`).

## Quick Reproduction
```bash
(cd crates/cantor_warp_zk && RUSTFLAGS="-C target-cpu=native" cargo test --release --lib)
python3 -B lean4/verify_track_b_lean.py
python3 -B paper/figures/make_figures.py --verify-only
python3 -B paper/build_paper.py
```
