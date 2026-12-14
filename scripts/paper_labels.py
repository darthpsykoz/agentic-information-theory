#!/usr/bin/env python3
"""Record each paper's LaTeX label and citation numbers in paper/<slug>/labels.json.

REVIEW.md files cite the manuscript with LaTeX cross-references (Lemma~\\ref{lem:x},
\\eqref{eq:y}, \\cite{Key}). The site renders REVIEW.md as Markdown, so build.py
resolves those commands from labels.json. Without it, MathJax prints "???" for each one.

labels.json is written from the main.aux of a real compile, so the numbers match main.pdf:
  - check_papers.py --compile and stamp_paper_dates.py --compile refresh it on every compile;
  - this script (re)generates it on its own, compiling in a temporary copy so the
    committed main.pdf is left untouched.

Usage:
  python3 scripts/paper_labels.py               # papers whose REVIEW.md uses \\ref/\\eqref/\\cite
  python3 scripts/paper_labels.py --all         # every paper with a main.tex
  python3 scripts/paper_labels.py slug1 slug2   # listed papers only
"""
import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
LABELS_FILE = "labels.json"
REF_RE = re.compile(r"\\(?:eq|auto|c|C)?ref\{|\\cite[tp]?\*?(?:\[[^\]]*\])?\{")


def _brace_arg(text, i):
    """Return (content, end) of the balanced {...} group starting at text[i] == '{'."""
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return text[i + 1:j], j + 1
    return None, len(text)


def parse_aux(text):
    """Parse \\newlabel and \\bibcite lines of a LaTeX .aux file."""
    labels, cites = {}, {}
    for line in text.splitlines():
        m = re.match(r"\\newlabel\{([^}]*)\}", line)
        if m:
            # \newlabel{key}{{number}{page}{title}{anchor}{}}; hyperref's key@cref etc. are skipped.
            key = m.group(1)
            if "@" in key:
                continue
            outer, _ = _brace_arg(line, m.end())
            if outer and outer.startswith("{"):
                num, _ = _brace_arg(outer, 0)
                if num is not None:
                    labels[key] = num
            continue
        m = re.match(r"\\bibcite\{([^}]*)\}\{([^}]*)\}", line)
        if m:
            cites[m.group(1)] = m.group(2)
    return {"labels": labels, "cites": cites}


def save_labels(paper_dir, aux_path=None):
    """Write paper_dir/labels.json from aux_path (default: paper_dir/main.aux). Returns True if written."""
    paper_dir = pathlib.Path(paper_dir)
    aux = pathlib.Path(aux_path) if aux_path else paper_dir / "main.aux"
    if not aux.is_file():
        return False
    data = parse_aux(aux.read_text(encoding="utf-8", errors="replace"))
    if not data["labels"] and not data["cites"]:
        return False
    out = json.dumps({k: dict(sorted(v.items())) for k, v in data.items()}, indent=1, ensure_ascii=False)
    (paper_dir / LABELS_FILE).write_text(out + "\n", encoding="utf-8")
    return True


def compile_and_save(paper_dir):
    """Compile a temporary copy of the paper with intermediates kept, then save its labels."""
    paper_dir = pathlib.Path(paper_dir)
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp) / paper_dir.name
        shutil.copytree(paper_dir, work, ignore=shutil.ignore_patterns("main.pdf", "code", "*.npz", "*.npy"))
        r = subprocess.run(["tectonic", "-X", "compile", "--keep-intermediates", "main.tex"],
                           cwd=work, capture_output=True, text=True)
        if r.returncode != 0:
            return False
        return save_labels(paper_dir, work / "main.aux")


def needs_labels(paper_dir):
    review = pathlib.Path(paper_dir) / "REVIEW.md"
    return review.is_file() and bool(REF_RE.search(review.read_text(encoding="utf-8")))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("slugs", nargs="*")
    ap.add_argument("--all", action="store_true", help="every paper with a main.tex")
    args = ap.parse_args()
    dirs = sorted(d for d in PAPER_DIR.iterdir() if (d / "main.tex").is_file())
    if args.slugs:
        dirs = [PAPER_DIR / s for s in args.slugs]
    elif not args.all:
        dirs = [d for d in dirs if needs_labels(d)]
    failed = []
    for d in dirs:
        ok = compile_and_save(d)
        print(f"{d.name}: {'labels.json written' if ok else 'FAILED'}")
        if not ok:
            failed.append(d.name)
    if failed:
        print(f"{len(failed)} paper(s) failed: {', '.join(failed)}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
