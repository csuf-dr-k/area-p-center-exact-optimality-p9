# Global lower-bound research plan

## Goal and proof contract

Prove `forall F r, Cover Q F r -> sqrt(tStar) <= r` for all 9-center layouts, without topology or symmetry assumptions. We already have an explicit local lower bound and exact candidate upper bound (see MATHEMATICS.md). Work first on **global localization**, not another numerical reconstruction or a fixed finite demand exact-optimality test. A finite witness set can exclude configurations outside the local neighborhoods; it cannot by itself attain this candidate radius. The 9 anchors are mandatory geometric constraints, not a grid of possible centers.

The main bridge is:

```
cover at radius r <= sqrt(T)
  => each center has one distinct anchor; relabel by anchors
  => all coordinates lie in a certified neighborhood of one of the four D4 images
  => by moving-contact stress, r^2 >= tStar.
```

Prove the middle implication globally, or find an actual counterexample. The source geometry has one reflection axis, hence four distinct images under the eight isometries of the square. Use all images, or prove the symmetry reduction that selects one representative. Center permutations are accounted for by the anchor bijection, not by restricting their order arbitrarily.

## Route A: analytical reductions first

1. For each anchor a, its center lies in the disk centered at a with radius r. Only centers anchored within 2r of w can cover w. Since 2r<1/2, a center can touch only sides containing its anchor. In particular no central facility can cover a boundary point; each side has exactly 3 eligible facilities.
2. Each side disk intersection is an interval, perhaps empty; the three intervals cover the side. The two corner intervals contain the endpoints and cannot contain the opposite midpoint (distance between anchors is 1/2); the midpoint interval contains the midpoint. Derive necessary seam conditions on the two adjacent overlaps without assuming any specific numerical seam location. For example each adjacent pair has at least one common point on that side, and these can be chosen in order. Retain all exact inequalities, including equality and boundary cases.
3. Seek forced interior topology: in each quarter-square only nearby anchors can cover specific subregions. Use private witnesses (where only one anchored disk is possible), pair-only regions, and intersections of three eligible disks. Establish which circumcenter/seam witnesses must exist without assuming the candidate adjacency. Try geometric case splits on which of two possible diagonals occurs in a quadrilateral, with exact exclusion of impossible cases. Explore moving witnesses and weighted squared-distance inequalities analogous to the p=10 proof.
4. Develop rigorous upper/lower bounds on center coordinates using corner and side coverage plus the witness rules, and exploit monotonicity and symmetry where justified. For branch cases that already force the candidate incidence model, the stress identity proves the lower bound directly; they need no numerical neighborhood test. Do not require global localization to be the only way to close all branches.
5. If a short proof emerges, formalize lemmas in Lean and bypass large SAT searches.

## Route B: finite localization via anchored boxes

The included `discovery/localization_cnf.py` constructs an exact rational **necessary-condition** relaxation for a hypothesized cover outside all local neighborhoods. It is a starting implementation, not a completed proof. It has no external solver dependency. Python generation needs SymPy. Example from discovery directory (small smoke only):

```
python localization_cnf.py --bins 16 --witness-grid 8 --output scratch/smoke
```

A useful initial fine model is `--bins 128 --witness-grid 32`; for finer models prefer adaptive refinement over enormous uniform grids. Bins of width >0.0098 cannot generally lie in an acceptance box, so small-bin smoke models do not meaningfully localize. Increase witness density adaptively, not just uniformly. Use the rational squared threshold T from MATHEMATICS.md. It lies above the exact candidate squared radius by less than 2e-20; no artificial epsilon in the geometric tests.

For each anchor and rational closed grid box B, include B if its exact minimum squared distance to that anchor is <=T. This overapproximates possible positions. Pick exactly one B per anchor (at-least-one and sequential at-most-one constraints). For every rational witness w in Q, add a coverage clause containing every candidate box B with `mindist2(w,B)<=T`, omitting anchors with `|w-a|^2>4*T`. Use exact rational comparisons; never replace min-distance with a center point or a rounded float. If an actual covering exists it induces a selection satisfying every coverage clause; choose any containing closed box at grid boundaries. The at-most-one auxiliary variables can be chosen by prefix OR.

For each D4 image, define a rational inner box of coordinatewise radius 49/10000 around its approximate centers (computed at the rational root midpoint), strictly inside the verified radius 1/200 local neighborhood. At least one selected facility box must not be wholly contained in its corresponding inner box if the actual layout is outside the certified neighborhoods. Thus append one disjunction of all such bad boxes per image. This is an overapproximation of outside-local layouts. If the CNF is UNSAT with a checked proof, **all actual covers at threshold T are local**. If SAT, the chosen boxes need not give a continuous covering, and the result is inconclusive.

### Improve the search rather than blindly increase grid density

- Add rational private-demand points in anchor-specific lenses; clauses with only one anchor can shrink its domain quickly.
- For a SAT tuple, compute representative centers and its clipped Voronoi maxima. Generate rational witnesses in uncovered regions; prove them in Q before adding them. Check witness clauses against the *entire* boxes, not representative centers. If a violation is too small for current bins, split the relevant boxes. Near the local neighborhood boundary, use exact interval exclusion.
- Use disjoint adaptive boxes per anchor (closed boxes may overlap on their boundaries). Recompute witness masks exactly; cache rational distance comparisons and dominate witness rows where logically justified.
- Consider branch-and-bound over 9 anchor domains using unit propagation, private-witness pruning, and local acceptance. A node certificate records domain partitions, exact witness-distance exclusions, or the local acceptance condition. A checker must prove no feasible branch was discarded. For a SAT route use a solver with a proof trace (LRAT/DRAT converted to a formally checked proof, or a custom independently replayable branching certificate). A bare solver status is not a theorem.
- If the SAT model remains large, split on analytically meaningful anchor regions and solve independent subinstances. Use the p=8 frontier/box strategy and p=10 integer certificates as precedents. Export compact certified summaries, not redundant multigigabyte raw search output. Persist checkpoints and exact source hashes.
- If localization fails at T because of a genuinely different configuration, investigate it separately. A true cover with a radius smaller than sqrt(tStar) refutes the candidate; verify any apparent improvement independently with exact rational Voronoi geometry. If another optimum exists outside the four neighborhoods, develop an additional local lower bound instead of assuming uniqueness.

### Formal proof requirements for localization

A complete certificate must show: all anchor-labeled layouts at threshold T lie in an initial domain; any branch decomposition covers its parent domain including boundaries; exclusions use an exact inequality implying a necessary covering condition fails; every accepted leaf is within a certified neighborhood (or has an independently established local/global lower bound); all nodes covered; no hidden numerical tolerance. Formalize both the geometric soundness of the reduction and the discrete certificate checker. No unchecked solver claims, external axioms, sorry, or trustCompiler in final theorem. The three usual axioms propext, Classical.choice, Quot.sound are acceptable. Use kernel evaluation or formally checked proof traces. Audit source hashes and actual theorem statement against the frozen target.

## Completion and milestone gates

- G0: exact root exists, unique in box; certified exact upper bound.
- G1: stress and moving-witness local theorem; verify finite improvement separately. Candidate remains conditional.
- G2: complete global localization/exclusion certificate or a mathematical replacement. A completed certificate is a major result even before Lean verification.
- G3: Lean verifies G0–G2 and combines them into unconditional global optimality (unrestricted centers or projection bridge), then unconditional nonattainment. Audit assumptions and all dependencies.

If discovery reaches G2 before formalization, preserve a minimal replayable certificate and clear proof narrative immediately. Do not mark G3 complete until actual theorem verification succeeds. If the algebraic candidate is disproved, report the exact verified counterexample and restart discovery, rather than weakening the target.
