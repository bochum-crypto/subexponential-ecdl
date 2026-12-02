#!/usr/bin/env python3
"""Regenerate the Lean excerpts shown in the appendix "Formal Verification in Lean".

Usage: python3 <folder>/extract.py <path to the ECDLog Lean project>

The excerpts are written into the folder that contains the script.

Each excerpt is a list of blocks copied verbatim from the Lean sources. A block starts at the
first line containing its pattern, extended backwards over the directly preceding comment lines
(docstrings), and ends before the next blank line. For theorems, everything from ` := by` on is
replaced by `sorry`, so that only the statement is shown.
"""

import pathlib
import sys

# (output file, [(source file, pattern, statement only?)])
EXCERPTS = [
    ("oracleprog.lean", [
        ("ECDLog/OracleProg.lean", "inductive OracleProg", False),
        ("ECDLog/OracleProg.lean", "protected def bind", False),
        ("ECDLog/OracleProg.lean", "instance : Monad (OracleProg Q A)", False),
        ("ECDLog/OracleProg.lean", "def ask (q", False),
        ("ECDLog/OracleProg.lean", "def run (o", False),
        ("ECDLog/OracleProg.lean", "def queries (o", False),
        ("ECDLog/OracleProg.lean", "def subst {", False),
    ]),
    ("btn.lean", [
        ("ECDLog/BTN/Basic.lean", "structure BTN where", False),
        ("ECDLog/BTN/Basic.lean", "def Sat (x", False),
        ("ECDLog/BTN/Basic.lean", "noncomputable def contract", False),
        ("ECDLog/BTN/Basic.lean", "noncomputable def numEdges", False),
        ("ECDLog/BTN/Basic.lean", "def degree :", False),
        ("ECDLog/BTN/Multigraph.lean", "def endpoints", False),
        ("ECDLog/BTN/Multigraph.lean", "def endpointCount", False),
        ("ECDLog/BTN/Multigraph.lean", "def IsMultigraph", False),
        ("ECDLog/BTN/Basic.lean", "structure Encodes (", False),
        # ("ECDLog/BTN/Basic.lean", "structure EncodesParsimoniously", False),
        ("ECDLog/BTN/Encoding.lean", "structure Encoding (", False),
        ("ECDLog/BTN/Solver.lean", "structure BTN.Admissible", False),
        ("ECDLog/BTN/Solver.lean", "structure ContractionSolver", False),
    ]),
    ("spec.lean", [
        ("ECDLog/Master/Theorem.lean", "abbrev DlogSolver", False),
        ("ECDLog/Master/Theorem.lean", "structure IsDlogSolver", False),
        ("ECDLog/Master/Theorem.lean", "structure SolverCovers", False),
        ("ECDLog/Master/Theorem.lean", "noncomputable def failureBound", False),
        ("ECDLog/Master/Theorem.lean", "noncomputable def trialQueryBound", False),
        ("ECDLog/Master/Theorem.lean", "def decompEdgeBound", False),
        ("ECDLog/Master/DecompNetwork.lean", "def ModulusFits", False),
        ("ECDLog/Master/DecompNetwork.lean", "noncomputable def factorBaseEdges", False),
        ("ECDLog/Master/DecompNetwork.lean", "noncomputable def factorBaseDegree", False),
    ]),
    ("theorems.lean", [
        ("ECDLog/Master/Theorem.lean", "theorem dlog_spec [NeZero r]", True),
        ("ECDLog/Master/EllipticCurve.lean", "theorem dlog_spec [Fintype (Points W)]", True),
    ]),
    ("algorithm.lean", [
        ("ECDLog/Master/Basic.lean", "def groupOpLang", False),
        ("ECDLog/Master/Basic.lean", "abbrev Seed", False),
        ("ECDLog/Master/Basic.lean", "def hash {s", False),
        ("ECDLog/Master/Basic.lean", "def Master.factorBase", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def L₀", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def threshold", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def L (n m h", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def relationCount", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def budget", False),
        ("ECDLog/Master/Algorithm.lean", "structure Relation", False),
        ("ECDLog/Master/Algorithm.lean", "def relationTarget", False),
        ("ECDLog/Master/Algorithm.lean", "def collectRel", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def columns", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def relationMatrix", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def primitiveKernel", False),
        ("ECDLog/Master/Algorithm.lean", "def extract", False),
        ("ECDLog/Master/Algorithm.lean", "noncomputable def trial (P Q", False),
        ("ECDLog/Master/Reduction.lean", "abbrev Coins", False),
        ("ECDLog/Master/Reduction.lean", "def firstSome", False),
        ("ECDLog/Master/DecompSearch.lean", "def decProg", False),
        ("ECDLog/Master/Reduction.lean", "noncomputable def trialNet", False),
        ("ECDLog/Master/Reduction.lean", "noncomputable def bruteForce", False),
        ("ECDLog/Master/Reduction.lean", "noncomputable def dlogProg", False),
        ("ECDLog/Master/Reduction.lean", "noncomputable def dlog {D", False),
    ]),
]


def block(lines, pattern, statement_only):
    hits = [i for i, line in enumerate(lines) if pattern in line]
    if len(hits) != 1:
        sys.exit(f"pattern {pattern!r}: {len(hits)} matches, expected 1")
    start = end = hits[0]
    if start > 0 and lines[start - 1].rstrip().endswith("-/"):
        while not lines[start - 1].lstrip().startswith("/--"):
            start -= 1
        start -= 1
    while end < len(lines) and lines[end].strip():
        end += 1
    out = lines[start:end]
    if statement_only:
        for k, line in enumerate(out):
            if " := by" in line:
                out = out[:k] + [line[:line.index(" := by")] + " := by", "  sorry -- proof omitted"]
                break
        else:
            sys.exit(f"pattern {pattern!r}: no ' := by'")
    return out


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    root = pathlib.Path(sys.argv[1])
    outdir = pathlib.Path(__file__).resolve().parent
    for name, specs in EXCERPTS:
        parts = []
        for src, pattern, statement_only in specs:
            lines = (root / src).read_text(encoding="utf-8").splitlines()
            parts.append("\n".join(block(lines, pattern, statement_only)))
        (outdir / name).write_text("\n\n".join(parts) + "\n", encoding="utf-8")
        print(f"wrote {name}")


if __name__ == "__main__":
    main()
