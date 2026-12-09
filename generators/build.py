#!/usr/bin/env python3
"""Concatenate Lean part files (no import lines) into one self-contained Lean file.

usage: build.py OUT.lean PART1 [PART2 ...]
Parts are paths relative to the problem directory.  The output starts with
`import Mathlib`; each part is preceded by a provenance comment.  Cross-file
imports are avoided because they would require a lakefile change.
"""
import sys, hashlib
from pathlib import Path

def main():
    proj = Path(__file__).resolve().parent.parent
    out = proj / sys.argv[1]
    chunks = ["import Mathlib\n"]
    for p in sys.argv[2:]:
        src = (proj / p).read_text()
        if any(l.startswith("import ") for l in src.splitlines()):
            raise SystemExit(f"part {p} must not contain import lines")
        h = hashlib.sha256(src.encode()).hexdigest()[:16]
        chunks.append(f"\n/-! ===== part `{p}` (sha256 {h}...) ===== -/\n\n")
        chunks.append(src)
    out.write_text("".join(chunks))
    print("wrote", out.relative_to(proj), sum(len(c) for c in chunks), "bytes")

if __name__ == "__main__":
    main()
