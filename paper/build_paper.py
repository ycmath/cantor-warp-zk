#!/usr/bin/env python3
"""
Temp-Dir Atomic Reproducible Build & Multi-Gate Validator for the Track B LNCS Manuscript.

Implements the academic-paper-craft build contract:
1. Copies sources into tempfile.TemporaryDirectory() (0 .aux/.log/.bbl ever touches the repo).
2. Converges pdflatex -> bibtex -> pdflatex until .aux stabilizes.
3. Gates on .log & .blg: 0 Overfull hbox/vbox, 0 undefined/multiply defined refs/citations,
   0 'Label(s) may have changed', 0 BibTeX Warning--, 0 TeX errors.
4. Reproducibility check: builds twice with SOURCE_DATE_EPOCH and compares exact SHA-256 bytes.
5. Verifies fonts via pdffonts (0 Type 3, 0 unembedded fonts), figures (--verify-only),
   positional number gate + in-memory mutation suite, and lint_paper_prose.py --strict.
6. Builds BOTH camera-ready (`cantor_warp_zk.pdf`) and double-blind anonymous
   (`cantor_warp_zk_anon.pdf`, scanning pdftotext + raw PDF bytes for 0 identity leaks),
   publishing atomically via `<target>.tmp` + `os.replace`.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent

ANON_FORBIDDEN_STRINGS = [
    "Won Chul Yang",
    "W. C. Yang",
    "wcy0969",
    "0009-0004-6447-2688",
    "ycmath",
    "Independent Researcher",
    "inkpool",
    "github.com",
    "orcid",
]


def resolve_linter_path(cli_linter: str | None) -> Path | None:
    candidate = cli_linter or os.environ.get("PAPER_LINTER_PATH")
    if candidate:
        p = Path(candidate)
        if not p.exists():
            raise FileNotFoundError(f"Configured prose linter not found: {p}")
        return p
    return None


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)


def compile_in_temp(anonymous: bool, workdir: Path) -> tuple[Path, Path, Path]:
    for item in ["paper.tex", "references.bib"]:
        shutil.copy2(PAPER_DIR / item, workdir / item)
    shutil.copytree(PAPER_DIR / "sections", workdir / "sections")
    shutil.copytree(PAPER_DIR / "figures", workdir / "figures")

    if anonymous:
        tex_path = workdir / "paper.tex"
        tex = tex_path.read_text(encoding="utf-8")
        assert r"\anonymousfalse" in tex
        tex_path.write_text(tex.replace(r"\anonymousfalse", r"\anonymoustrue", 1), encoding="utf-8")

    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = "1700000000"
    env["FORCE_SOURCE_DATE"] = "1"

    def pdflatex() -> None:
        p = run_cmd(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"],
            workdir,
            env,
        )
        if p.returncode != 0:
            print(p.stdout[-2500:])
            print(p.stderr[-1000:], file=sys.stderr)
            raise RuntimeError("pdflatex failed")

    pdflatex()
    bib = run_cmd(["bibtex", "paper"], workdir, env)
    if bib.returncode != 0:
        print(bib.stdout)
        print(bib.stderr, file=sys.stderr)
        raise RuntimeError("bibtex failed")

    prev_aux = b""
    for _pass in range(5):
        pdflatex()
        cur_aux = (workdir / "paper.aux").read_bytes()
        if cur_aux == prev_aux:
            break
        prev_aux = cur_aux

    return workdir / "paper.pdf", workdir / "paper.log", workdir / "paper.blg"


def check_log_and_blg(log_path: Path, blg_path: Path) -> list[str]:
    errs: list[str] = []
    log = log_path.read_text(encoding="utf-8", errors="ignore")
    blg = blg_path.read_text(encoding="utf-8", errors="ignore")

    if re.search(r"Overfull \\hbox", log):
        hits = [ln for ln in log.splitlines() if "Overfull \\hbox" in ln]
        errs.append(f"Overfull \\hbox ({len(hits)}): {hits[:5]}")
    if re.search(r"Overfull \\vbox", log):
        hits = [ln for ln in log.splitlines() if "Overfull \\vbox" in ln]
        errs.append(f"Overfull \\vbox ({len(hits)}): {hits[:5]}")
    if re.search(r"undefined references|Citation .* undefined|multiply defined|Label\(s\) may have changed", log, re.I):
        hits = [
            ln for ln in log.splitlines()
            if re.search(r"undefined|multiply defined|Label\(s\) may have changed", ln, re.I)
        ]
        errs.append(f"Reference/citation warning: {hits[:5]}")
    if re.search(r"^!", log, re.M):
        errs.append("TeX error '!' present in log")
    if "Warning--" in blg or "error message" in blg.lower():
        errs.append(f"BibTeX warnings/errors in .blg:\n{blg}")
    return errs


def check_fonts(pdf_path: Path) -> list[str]:
    p = subprocess.run(["pdffonts", str(pdf_path)], capture_output=True, text=True, check=True)
    errs: list[str] = []
    for line in p.stdout.splitlines()[2:]:
        cols = line.split()
        if len(cols) < 5:
            continue
        if "Type 3" in line:
            errs.append(f"Type 3 font detected: {line}")
        if " no " in line:
            errs.append(f"Unembedded font detected: {line}")
    return errs


def check_anon_leaks(pdf_path: Path) -> list[str]:
    errs: list[str] = []
    txt = subprocess.run(
        ["pdftotext", str(pdf_path), "-"], capture_output=True, text=True, check=True
    ).stdout
    raw = pdf_path.read_bytes().decode("latin-1", errors="ignore")
    for s in ANON_FORBIDDEN_STRINGS:
        if s.lower() in txt.lower() or s.lower() in raw.lower():
            errs.append(f"Anonymous build leak detected: {s!r}")
    return errs


def atomic_publish(src_pdf: Path, dst_pdf: Path) -> str:
    tmp_dst = dst_pdf.with_suffix(".pdf.tmp")
    shutil.copy2(src_pdf, tmp_dst)
    os.replace(tmp_dst, dst_pdf)
    return hashlib.sha256(dst_pdf.read_bytes()).hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Reproducible atomic builder for Track B LNCS manuscript.")
    ap.add_argument(
        "--linter",
        default=None,
        help="Optional path to lint_paper_prose.py (defaults to PAPER_LINTER_PATH env var if set).",
    )
    args = ap.parse_args()
    linter_path = resolve_linter_path(args.linter)

    for cmd in [
        [sys.executable, "-B", str(PAPER_DIR / "figures" / "make_figures.py"), "--verify-only"],
        [sys.executable, "-B", str(PAPER_DIR / "verify_paper_numbers.py")],
        [sys.executable, "-B", str(PAPER_DIR / "verify_paper_numbers.py"), "--self-test"],
    ]:
        p = subprocess.run(cmd, capture_output=True, text=True)
        print(p.stdout.strip())
        if p.returncode != 0:
            print(p.stderr, file=sys.stderr)
            return 1

    with tempfile.TemporaryDirectory() as td1, tempfile.TemporaryDirectory() as td2:
        pdf1, log1, blg1 = compile_in_temp(False, Path(td1))
        pdf2, _, _ = compile_in_temp(False, Path(td2))

        errs = check_log_and_blg(log1, blg1) + check_fonts(pdf1)
        if errs:
            for e in errs:
                print(f"BUILD GATE FAIL: {e}", file=sys.stderr)
            return 1

        h1 = hashlib.sha256(pdf1.read_bytes()).hexdigest()
        h2 = hashlib.sha256(pdf2.read_bytes()).hexdigest()
        if h1 != h2:
            print(f"REPRODUCIBILITY FAIL: pass1={h1} != pass2={h2}", file=sys.stderr)
            return 1

        if linter_path is not None:
            lint_p = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(linter_path),
                    str(Path(td1) / "paper.tex"),
                    "--strict",
                    "--log",
                    str(log1),
                    "--blg",
                    str(blg1),
                    "--pdf",
                    str(pdf1),
                    "--exposition-sections",
                    "1-6",
                ],
                capture_output=True,
                text=True,
            )
            print(lint_p.stdout.strip())
            if lint_p.returncode != 0:
                print(lint_p.stderr, file=sys.stderr)
                return 1
        else:
            print("NOTE: Optional external prose linter skipped (set PAPER_LINTER_PATH or --linter to enable).")

        sha_pub = atomic_publish(pdf1, PAPER_DIR / "cantor_warp_zk.pdf")

    with tempfile.TemporaryDirectory() as tda1, tempfile.TemporaryDirectory() as tda2:
        apdf1, alog1, ablg1 = compile_in_temp(True, Path(tda1))
        apdf2, _, _ = compile_in_temp(True, Path(tda2))

        aerrs = check_log_and_blg(alog1, ablg1) + check_fonts(apdf1) + check_anon_leaks(apdf1)
        if aerrs:
            for e in aerrs:
                print(f"ANON BUILD GATE FAIL: {e}", file=sys.stderr)
            return 1

        ah1 = hashlib.sha256(apdf1.read_bytes()).hexdigest()
        ah2 = hashlib.sha256(apdf2.read_bytes()).hexdigest()
        if ah1 != ah2:
            print(f"ANON REPRODUCIBILITY FAIL: {ah1} != {ah2}", file=sys.stderr)
            return 1

        sha_anon = atomic_publish(apdf1, PAPER_DIR / "cantor_warp_zk_anon.pdf")

    pinfo = subprocess.run(
        ["pdfinfo", str(PAPER_DIR / "cantor_warp_zk.pdf")],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    pages_m = re.search(r"Pages:\s+(\d+)", pinfo)
    pages = pages_m.group(1) if pages_m else "?"
    print(f"PASS atomic publish: cantor_warp_zk.pdf ({pages} pp, SHA-256={sha_pub})")
    print(f"PASS atomic publish: cantor_warp_zk_anon.pdf ({pages} pp, SHA-256={sha_anon}, 0 leaks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
