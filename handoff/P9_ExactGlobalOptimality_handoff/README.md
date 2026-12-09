# P9 Exact Global Optimality — Claude–Lean research handoff

**Purpose:** Discover and prove the exact globally optimal radius for covering the closed unit square by nine identical Euclidean disks. Finite nonattainment is a secondary theorem that will follow from the verified candidate perturbation if global optimality is established. Do not equate a local optimum or exact feasible covering with a global optimum.

## Starting status

**New exact-arithmetic discovery, not yet Lean-checked:** a uniquely isolated five-variable algebraic candidate; exact coverage of the square; exact strict improvement of every finite demand set relative to its radius; and an equilibrium stress certifying strict local optimality throughout a coordinatewise radius 1/200 neighborhood of the candidate centers. The root, covering geometry, stress, and neighborhood have been checked by the accompanying rational interval scripts. The mathematical soundness arguments are supplied in `MATHEMATICS.md` for formal verification.

**Global lower bound remains OPEN.** No new globally optimal p=9 cover is claimed. The key missing theorem is exclusion of all nine-center coverings at a smaller radius outside the union of the four symmetry-related local neighborhoods. A successful proof of this theorem is a major research discovery and warrants a dedicated exact-optimality theorem, audit, and manuscript-ready proof.

The squared candidate radius is the fifth component of the unique root of the polynomial system in MATHEMATICS.md, in an explicitly specified rational box. The approximate radius is 0.230636927819547907344791647651104708... . The old PSLQ degree-seven polynomial in the source data is **not** used. The exact polynomial-system description is sufficient; a certified minimal polynomial is optional.

## Deliverables and order

1. Read `MATHEMATICS.md`, `GLOBAL_SEARCH.md` and `CLAUDE_START.md`. Freeze the final target theorem separately from the candidate lemmas.
2. Review raw data in `data/`, and replay `discovery/verify_candidate.py` and `discovery/verify_stress.py` after inspecting the scripts (do not execute untrusted handoff code blindly). `validation.txt` records preparation-time PASS outputs. `sympy` is used for exact rational polynomial manipulation; decisions use exact Fraction interval inequalities. `discover_stress.py` is optional numerical discovery (NumPy/SciPy); its outputs are untrusted seed data, independently checked.
3. Reuse formal foundations from the local completed p=6, p=8, p=10 and Qinghua projects. Do not rerun previous projects merely because they are references. The supplied `reference/QHMain.lean` is a source-hash-matched reference for general Voronoi/certificate/finite-improvement lemmas; its quadratic-field data checker does not directly represent this higher-degree candidate.
4. Prove the exact algebraic root, coverage, finite improvement, and moving-contact local lower bound in Lean. In parallel pursue a global localization certificate (see GLOBAL_SEARCH.md). The supplied `localization_cnf.py` is a sound necessary-condition model generator, not a proof-producing solver or completed localization certificate. Its small smoke test only tested construction.
5. Once localization is proved, combine with the local theorem and exact upper bound. Audit the **unconditional** global optimum theorem. Then derive finite nonattainment; if the candidate is disproved, retain the correct conditional/local claims and restart from the improved covering.

## Files

- `data/`: unmodified p009 files from the actual QinghuaGitResults run dated 2026-12-02, including archived facility coordinates, provenance, exact archived Voronoi geometry, high-precision contact reconstruction, anchors and unsuccessful finite-demand tests.
- `discovery/verify_candidate.py`: root enclosure, algebraic contact identities, convex clipped-cell coverage, perturbation certificate.
- `discovery/stress_seed.json`: rationalized numerical preconditioner and positive-weight seed, not trusted without verification.
- `discovery/verify_stress.py`: rational interval invertibility and stress positivity, graph rigidity, explicit local topology neighborhood check.
- `discovery/discover_stress.py`: optional regeneration of numerical stress seed (do not overwrite the original seed without preserving provenance).
- `discovery/localization_cnf.py`: exact rational necessary-condition CNF and metadata generator for global localization.
- `reference/`: Qinghua verified general geometric source and report, not a new proof of p=9.
- `validation.txt`, `MANIFEST.sha256`: actual preparation checks and file hashes.

## What must NOT be claimed

- Global optimality, unconditional finite nonattainment, or optimizer classification for p=9 before global exclusion is complete.
- That the nine-anchor condition itself proves a lower bound equal to the candidate radius.
- That a numerical local solver or an unverified UNSAT claim constitutes a global proof.
- That the 18 fixed critical contacts can prove the exact lower bound: the certified perturbation proves precisely the opposite. Moving witnesses are essential locally.

The completed p=8 nonattainment project proves strict inequality at the *true* global optimum without identifying its exact value. Its global localization and local robust improvement techniques are useful, but the p=9 target is stronger: identify and certify the exact global value. The completed p=10 proof is the closest methodological precedent. p=22 remains independent ongoing work.
