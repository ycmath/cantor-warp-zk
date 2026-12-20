# Endorser-Free Open Publication & Archival Submission Kit

This submission kit provides ready-to-paste metadata, licensing, DOI-separation workflow, AI-assisted research transparency disclosures, cryptographic digests, and one-command reproducibility instructions for publishing the Track B manuscript and software/formal-proof artifact without endorsement barriers.

---

## 1. Live Archival Identifiers & Publication Architecture

Verified live archival identifiers (`2026-12-20`):

- **Zenodo Concept DOI (all versions, MIT software archive):** `10.5281/zenodo.25448670` (`https://doi.org/10.5281/zenodo.25448670`)
- **Zenodo `v1.0.0` Version DOI:** `10.5281/zenodo.25448671` (`https://zenodo.org/records/25448671`)
- **HAL Preprint (`hal.science`, CC BY 4.0):** `hal-05917384v1` (`https://hal.science/hal-05917384`, record view `https://hal.science/view/index/docid/5917384`)

To maintain a clean, permanent, and conflict-free scholarly record across open-access archives:

1. **HAL (`hal.science`, CNRS Open Archive — Primary Open Preprint Record):** `paper/cantor_warp_zk.pdf` is deposited as document type **Preprint / Working Paper** in domain **Computer Science -> Cryptography and Security (`info.info-cr`)** under **CC BY 4.0** under identifier **`hal-05917384v1`** (`https://hal.science/hal-05917384`).
2. **Zenodo (Software & Dataset Archival DOI):** The GitHub `v1.0.0` release archive (configured by `.zenodo.json` and `CITATION.cff`, `upload_type: software`, **MIT** license) is archived under Concept DOI **`10.5281/zenodo.25448670`** (`v1.0.0` Version DOI **`10.5281/zenodo.25448671`**). Metadata-only commits to `main` are pushed without creating duplicate git tags so Zenodo does not mint duplicate software versions.
3. **OSF Mirroring (Regular OSF Project):** Because OSF Preprints (`provider: osf`) closed new submissions (`HTTP 409`), optional OSF mirroring uses a regular **OSF Project** (`10.17605/OSF.IO/...`) cross-linked to `hal-05917384v1` and `10.5281/zenodo.25448670`.
4. **Optional IACR Cryptology ePrint Archive (`eprint.iacr.org`):** Optionally submit `paper/cantor_warp_zk.pdf` to IACR ePrint using the `<= 120`-character keyword variant below and cross-reference `10.5281/zenodo.25448670` and `hal-05917384v1`. For double-blind peer-reviewed venue submission, use `cantor_warp_zk_anon.pdf` from the GitHub Release `v1.0.0` assets (or reproduce locally via `python3 -B paper/build_paper.py`; verified 0 identity leaks).

---

## 2. Canonical Bibliographic Metadata

- **Title:**
  `Post-DKTTZ Cantor-WHIR and Streaming Zero-Knowledge Arguments in the QROM`
- **Running Title:**
  `Post-DKTTZ Cantor-WHIR and Streaming ZK in the QROM`
- **Author:** `Won Chul Yang`
- **Affiliation:** `Independent Researcher`
- **Contact Email:** `wcy0969@gmail.com`
- **ORCID:** `0009-0004-6447-2688` (`https://orcid.org/0009-0004-6447-2688`)
- **Repository:** `https://github.com/ycmath/cantor-warp-zk`
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.25448670` (`https://doi.org/10.5281/zenodo.25448670`)
- **Zenodo `v1.0.0` Version DOI:** `10.5281/zenodo.25448671` (`https://zenodo.org/records/25448671`)
- **HAL Preprint ID:** `hal-05917384v1` (`https://hal.science/hal-05917384` · `https://hal.science/view/index/docid/5917384`)
- **Manuscript License:** `CC BY 4.0` (`https://creativecommons.org/licenses/by/4.0/`)
- **Code, Lean 4 Proofs & Ledger License:** `MIT` (`https://opensource.org/licenses/MIT`)
- **Language:** English (`en`)
- **Version:** `1.0.0` (Phase 2 verified release)

### Keywords

- **Full Keyword List (OSF Preprints / HAL / Zenodo):**
  `Reed-Solomon proximity gaps; Cantor binary tower; Quantum random oracle model; QROM-BCS; WHIR; WARP accumulation; Streaming zero-knowledge proofs; Post-quantum cryptography; Constant-time Rust; Lean 4 formal verification`
- **Compact Keyword List for IACR ePrint (`110 <= 120` chars):**
  `Reed-Solomon proximity gaps, Cantor tower, QROM-BCS, WHIR, WARP, streaming zero-knowledge, formal verification`

### Discipline / Subject Classifications

- **OSF Preprints:** Physical Sciences and Mathematics -> Computer Sciences -> Information Security / Applied Mathematics
- **HAL (`hal.science`):** `info.info-cr` (Computer Science / Cryptography and Security); secondary `math.math-it` / `info.info-lo` (Logic in Computer Science)
- **IACR ePrint Category (optional):** Cryptographic Protocols / Foundations / Zero-Knowledge Proofs

---

## 3. Ready-to-Paste Plain-Text Abstract

```text
Refutations of beyond-Johnson Reed-Solomon proximity-gap conjectures over binary fields, paired with quadratic extraction losses in the quantum random oracle model (QROM) for the BCS compiler, invalidate capacity-regime parameterizations of hash-based zero-knowledge arguments. We analyze, design, formally verify, and implement a post-DKTTZ streaming zero-knowledge architecture operating strictly inside the Cantor Artin-Schreier binary tower F_2 subset F_4 subset ... subset GF(2^512) with zero polynomial quotient rings, zero trapdoors, zero secret-dependent restarts, and zero verification failure rate. First, we exhibit concrete Cantor-tower additive-subspace pullback counterexamples on GF(2^8) subset GF(2^16) violating naive capacity predictions by 16.50x at quotient size M=16 and at least 127.28x at M=32, prove the impossibility of power-of-two multiplicative Folded-RS in any binary tower, and establish that single-challenge GF(2^128) fails even proved Johnson bounds at N=2^20, forcing challenge escalation to GF(2^256) for ROM-128 and QROM-85 and to single-repetition GF(2^512) for QROM-128. Second, we prove a deduplicated binary Merkle lower bound showing that sub-20 KB proofs are unattainable at 128-bit QROM-BCS, and construct standalone Cantor-WHIR under explicit-constant BCIKS20 Johnson bounds (m=4), achieving 92.73 KB at strict ROM-128, 123.70 KB at QROM-85, 242.42 KB at QROM-128 with 32-byte digests, and 287.19 KB at unconditional 48-byte QROM-128 for N=2^20. Third, we build a zero-dependency safe-Rust coset-streaming prover (Mode A WHIR proving N=2^20 in 32.36-59.87 s on 4 threads, a 12.94x-13.99x speedup over the unaccelerated baseline, and Mode B one-pass linear WARP-IVC processing N=2^24 in 1.60-2.36 s) verified below 1 MiB OS peak RSS delta across all 28 single- and four-thread runs, alongside 73 machine-checked theorems in Mathlib-free Lean 4.
```

---

## 4. Statement on AI-Assisted Research, Machine Verification, and Review

Paste into the OSF/HAL comments, cover note, or Zenodo additional notes field (matches Section 8 of `paper/cantor_warp_zk.pdf`):

```text
Automated software-engineering, mathematical-drafting, and proof-assistance tools were used to assist with literature synthesis, Rust implementation, Lean 4 tactic structuring, benchmark automation, and manuscript drafting. All core algebraic theorems, parameter inequalities, and streaming identities were machine-checked by the standalone Lean 4.36.0 kernel (73 declarations across 7 Mathlib-free modules with zero unfinished proofs and zero custom axioms), and all proof sizes, OS peak RSS deltas, assembly audits, tamper suites, and timing statistics were reproduced directly by executable tests. This manuscript has not yet undergone independent human peer review, and all claims, code, and formal artifacts remain the sole responsibility of the author.
```

---

## 5. Verified Artifact Digests

Both PDFs are built reproducibly via `python -B paper/build_paper.py` (`SOURCE_DATE_EPOCH=1700000000`, `FORCE_SOURCE_DATE=1`, `0` overfull boxes, `0` undefined refs/citations, `0` BibTeX warnings, `0` lint errors/warnings, byte-for-byte identical across independent temp-dir builds).

| Artifact | Pages | Intended Use | SHA-256 Digest |
|---|---|---|---|
| `paper/cantor_warp_zk.pdf` | 22 | OSF Preprints, HAL, Zenodo, optional IACR ePrint | `6b5ac275e58792adb7f203aa915238dcb319c5558faa7ff3796e25bc03fcdd8a` |
| `cantor_warp_zk_anon.pdf` (Release `v1.0.0` asset) | 22 | Double-blind peer review (`0` identity/ORCID/email leaks) | `c5a2d2af22ecacd75e737591bdcc22f16e54c879fcd4d209f324186f25044a69` |

---

## 6. One-Command Verification & Reproduction

Run from the repository root (requires `rustc 1.87.0` / `cargo`, standalone Lean `4.36.0` via `elan` per `lean4/lean-toolchain`, Python `3.10+`, and TeX Live / MiKTeX `pdflatex`/`bibtex`/`pdffonts`/`pdftotext`):

### POSIX (`bash` / `sh`)

```bash
(cd crates/cantor_warp_zk && RUSTFLAGS="-C target-cpu=native" cargo test --release --lib) && python3 -B lean4/verify_track_b_lean.py && python3 -B paper/figures/make_figures.py --verify-only && python3 -B paper/build_paper.py
```

### Windows (`pwsh`)

```powershell
Push-Location crates\cantor_warp_zk; $env:RUSTFLAGS="-C target-cpu=native"; cargo test --release --lib; Pop-Location; if ($LASTEXITCODE -eq 0) { python -B lean4/verify_track_b_lean.py }; if ($LASTEXITCODE -eq 0) { python -B paper/figures/make_figures.py --verify-only }; if ($LASTEXITCODE -eq 0) { python -B paper/build_paper.py }
```

### Live Isolated OS Peak RSS & Constant-Time Audit (Optional Full Re-Run)

```bash
python3 -B scripts/measure_rss.py
(cd crates/cantor_warp_zk && RUSTFLAGS="-C target-cpu=native" cargo run --release --bin dudect_warp)
```

---

## 7. Archival Checklist

- [x] Confirm `paper/cantor_warp_zk.pdf` SHA-256 equals `6b5ac275e58792adb7f203aa915238dcb319c5558faa7ff3796e25bc03fcdd8a` (`22 pp`).
- [x] Deposit `paper/cantor_warp_zk.pdf` on **HAL (`hal.science`)** as `Preprint, Working Paper` (`info.info-cr`) under `CC BY 4.0` -> **`hal-05917384v1`** (`https://hal.science/hal-05917384`).
- [x] Archive the `v1.0.0` repository release on **Zenodo** (`upload_type: software`, `MIT`, `.zenodo.json` + `CITATION.cff`) -> Concept DOI **`10.5281/zenodo.25448670`**, `v1.0.0` Version DOI **`10.5281/zenodo.25448671`**.
- [ ] (Optional) Mirror the manuscript and links in a regular **OSF Project** (`10.17605/OSF.IO/...`; OSF Preprints `provider: osf` closed new submissions with `HTTP 409`).
- [ ] (Optional) Mirror `paper/cantor_warp_zk.pdf` on **IACR ePrint** using the 110-character keyword list above.
