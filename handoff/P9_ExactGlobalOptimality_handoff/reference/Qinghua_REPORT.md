# QinghuaExactOptimality — Lean verification report

**Status of every theorem below: AXIOM-AUDITED** (kernel-checked, strict `verify.sh` PASS,
`audit_theorem.sh` PASS, independent raw `#print axioms` = `[propext, Classical.choice, Quot.sound]`).
Project conclusion in the journal: **PROVED_PENDING_RESEARCH_REVIEW**. Not RESEARCH-REVIEWED: that
requires your review of the statements in §3 against your intent.

> **Scope warning (read first).** The handoff states it is *not* a global-optimality handoff. Nothing
> here proves that any `R_p` is the optimal covering radius of the square (the lower bound
> `rho p Q ≥ R_p` is missing for every p, exactly as the handoff says). What is proved is that each
> exact candidate covers the square with covering radius exactly `R_p`, and that `R_p` can never be
> attained by a *finite* demand set — so *if* `R_p` were optimal, finite non-attainment would follow.

## 1. Manuscript (handoff) claim

Source: `Qinghua_exact_candidate_audit.zip` (SHA-256 `24318f5a…fe761c`), `handoff/README.md`,
`handoff/pXXX/candidate_0.json`, `summary.json`. For p ∈ {10, 22, 27, 45, 52, 67} the handoff gives an
exact staggered candidate (centers with coordinates in ℚ(√d)), an exact radius `R_p`, Voronoi cells,
contacts and a strict-improvement ("contact") certificate, and asserts:

* **exact feasible radius** — the candidate covers the closed unit square at radius `R_p`
  (status `EXACT_COVERAGE_EQUALITY`: the radius is attained);
* **strict improvement / conditional non-attainment** — every critical contact is improved by
  moving an incident center along a certified direction, with no direction leaving the square;
  hence a finite demand set can never certify `R_p` (`CONDITIONAL_NONATTAINMENT_IF_GLOBAL`).

The handoff's own checks were an arithmetic Python audit, not Lean. Its scripts were **read but not
executed** (untrusted-ZIP rule); the JSON files were used as data only.

| p | candidate | d | exact `R_p` | decimal | cell vertices | contacts |
|---|---|---|---|---|---|---|
| 10 | stagger_3_3 | 3 | −1/6 + (2/9)√3 = (4√3−3)/18 | 0.2182335127931 | 50 | 22 |
| 22 | stagger_4_5 | 21 | −1/5 + (3/40)√21 | 0.1436931771217 | 116 | 46 |
| 27 | stagger_5_5 | 30 | −1/5 + (3/50)√30 | 0.1286335345031 | 144 | 56 |
| 45 | stagger_6_7 | 43 | −3/14 + (1/21)√43 | 0.0979732630620 | 246 | 92 |
| 52 | stagger_7_7 | 14 | −3/14 + (4/49)√14 | 0.0911557050428 | 286 | 106 |
| 67 | stagger_7_9 | 58 | −2/9 + (5/126)√58 | 0.0799909962644 | 372 | 136 |

`summary.json` also lists decimal `reported_radius` values; for p = 22, 27, 52, 67 these are *below*
the exact `R_p` and the handoff itself flags them unverified. They are **not** claimed.

## 2. Definitions (Lean, `QHMain.lean`, namespace `QH`)

Verbatim copies of the p = 8 project's `PC` definitions (`Research/AttainmentP8/Core.lean`):

```lean
abbrev Pt := ℝ × ℝ
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2          -- squared EUCLIDEAN distance
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}         -- closed unit square
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2                         -- closed disks
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}              -- centers in Q
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)
```

Per p, the statement objects are explicit reals (the Lean text was re-parsed by
`generators/xcheck.py` and matches the JSON exactly for every radius and all 223 centers):

```lean
noncomputable def R67 : ℝ := (-2/9 : ℝ) + (5/126 : ℝ) * Real.sqrt 58
noncomputable def F67 : Fin 67 → Pt := ![
  ((1/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58),
  ((3/14 : ℝ), (5/18 : ℝ) + (-2/63 : ℝ) * Real.sqrt 58), ... ]      -- handoff order
```

## 3. Formal statements (exact)

For each p ∈ {10, 22, 27, 45, 52, 67} (shown for p = 67; the others are identical with p substituted):

```lean
theorem p67_main :
    ((∀ i, F67 i ∈ Q) ∧ IsLeast {r : ℝ | Cover Q F67 r} R67) ∧ rho 67 Q ≤ R67 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < R67) ∧
    (rho 67 Q = R67 →
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 67 (V : Set Pt) < rho 67 Q)
```

* **T1** `(∀ i, F i ∈ Q) ∧ IsLeast {r | Cover Q F r} R` — all centers in the square, the candidate
  covers `Q` at `R`, and at no smaller radius (exact covering radius).
* **ub** `rho p Q ≤ R` (consequence of T1).
* **T2** every finite `V ⊆ Q` (including `∅`) has `rho p V < R`.
* **T3** if `rho p Q = R`, then every finite `V ⊆ Q` has `rho p V < rho p Q` (finite non-attainment).

`QH.qh_main` is the conjunction of the six `pXX_main` statements (written out in full).
Supporting named theorems: `pXX_T1`, `pXX_ub`, `pXX_T2`, `pXX_T3`, `certXX_ok`.

## 4. Proof architecture

**Coverage without an area argument.** Every `x ∈ Q` has a nearest center `i` (finite min). Each
handoff cell polygon of center `i` is certified edge by edge: every edge lies on the zero line of a
constraint valid on the Voronoi region of `i` — a side of `Q` or the bisector with some center `j` —
with the polygon on the nonnegative side (exact check: constraint vanishes at the edge start, edge
normal parallel to the constraint gradient with positive dot product; 2-D Lagrange identity). So `x`
satisfies every edge half-plane. A **fan lemma** (discrete intermediate-value argument over the fan
triangles `w₀ w_k w_{k+1}`, each of positive area; no convexity hypothesis needed) puts `x` in one
triangle, and the **barycentric identity**
`D²(ρ − |x−f|²) = D Σ α_j (ρ − |v_j−f|²) + Σ α_j α_k |v_j−v_k|²`
gives `|x − F i|² ≤ R²` with equality only at a polygon vertex.

**Exactness.** A contact point `x0 = (0,0)` (a corner, for every p) has `|x0 − F j|² ≥ R²` for all j,
so no smaller radius covers.

**Improvement.** At an equality vertex the certificate names a center `j` with `|w − F j|² ≤ R²` and
`(w − F j)·U j > 0`; other points are strictly inside some disk. Hence for every `x ∈ Q`, eventually
as `t → 0⁺` some moved center `F i + t U i` is strictly within `R` of `x`; boundary centers have
tangent/inward `U`, so the moved centers stay in `Q`. For finite `V` the finitely many eventualities
combine, giving centers in `Q` covering `V` at some `s < R`, hence `rho p V ≤ s < R`.

**Exact arithmetic.** Numbers are pairs `(a, b)` of rationals meaning `a + b√d`; sign tests
(`pos`, `nonneg`, `isZero`) are proved sound, and the whole certificate check `Cert.ok` is evaluated
by the kernel (`decide +kernel`; no `native_decide`). The certificate is produced by
`generators/emit.py` (untrusted; my own ℚ(√d) code) and is entirely re-checked in Lean.
Non-vacuity was tested in a scratch copy (not part of the deliverable): radius decreased by 10⁻⁶,
a wrong edge tag, a flipped improvement direction, and a dropped vertex each make `Cert.ok`
evaluate to `false`.

## 5. Execution

Environment: Lean 4.37.0-rc1 (commit 0b77e129…, x86_64-linux), Lake 5.0.0, Mathlib `v4.37.0-rc1`
(rev 31ce06ea…). `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` unchanged by this project;
single self-contained file, no Lake configuration needed.

`QHMain.lean`: 2,573 lines, 180 KB, SHA-256 `eedb5d29148b36df26ddb60ccba012fd10e82ee85a62f61b1dafefb9316a0567`.
Built by `generators/build.py QHMain.lean parts/Core.lean.part parts/DataP{10,22,27,45,52,67}.lean.part
parts/Summary.lean.part`.

| run | command | result |
|---|---|---|
| 00001 | `researchctl lean --file QHMain.lean` (`lake env lean`) | PASS, exit 0, 76 s, no diagnostics |
| 00002–00004 | `researchctl check --theorem QH.qh_main` (verify / audit / raw axioms) | PASS / PASS / PASS, exit 0 |
| 00005–00007 | `researchctl check --theorem QH.p10_main` | PASS / PASS / PASS |
| 00008–00010 | `researchctl check --theorem QH.p22_main` | PASS / PASS / PASS |
| 00011–00013 | `researchctl check --theorem QH.p27_main` | PASS / PASS / PASS |
| 00014–00016 | `researchctl check --theorem QH.p45_main` | PASS / PASS / PASS |
| 00017–00019 | `researchctl check --theorem QH.p52_main` | PASS / PASS / PASS |
| 00020–00022 | `researchctl check --theorem QH.p67_main` | PASS / PASS / PASS |

Every check ran against the same file SHA-256 (`eedb5d29…a0567`) and source-tree hash
(`8b3ad6f8…a1118`); each compile took 72–76 s. Logs: `.autonomy/logs/run-000NN-*.txt`.

## 6. Axiom dependencies (raw `#print axioms`, independent temporary copy)

```
'QH.qh_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p10_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p22_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p27_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p45_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p52_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'QH.p67_main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Audit

Policy: allowlist `propext`, `Classical.choice`, `Quot.sound` only. Result: **PASSED** for every
theorem checked (§5). No `sorry`, `admit`, global `axiom`, or `native_decide` in `QHMain.lean`
(the only textual match is the docstring that says so).

## 8. Fidelity review (handoff claim ↔ Lean)

| Aspect | Handoff | Lean | Match |
|---|---|---|---|
| Region | unit square | `Q`, closed `[0,1]²` | yes |
| Distance | Euclidean | explicit `sqd` (Mathlib's `dist` on `ℝ×ℝ` is the sup metric and is not used) | yes |
| Disks | closed, radius R | `sqd ≤ r²`, `0 ≤ r` | yes |
| Centers | JSON `centers` (ℚ(√d)) | `F_p` written as explicit reals; `F_p = cert.F` proved | yes (re-parsed) |
| Radius | JSON `radius` | `R_p` explicit; `R_p = cert.Rv` proved | yes |
| "covers at R_p" | area + vertex audit | `Cover Q F_p R_p` via nearest-center reduction | yes |
| "exact" (attained) | `EXACT_COVERAGE_EQUALITY` | `IsLeast {r | Cover Q F_p r} R_p` | yes |
| Strict improvement | contact certificate, inward directions | used inside the proof of T2 | yes |
| Finite non-attainment | conditional on global optimality | T2 unconditional (`rho p V < R_p`), T3 conditional | yes |
| Centers of competing coverings | (handoff: in the square) | `Feas` requires centers in `Q` | yes |
| Finite sets | finite demand sets in Q | `V : Finset Pt`, `∀ v ∈ V, v ∈ Q`, `V = ∅` allowed | yes |

No statement, hypothesis, quantifier, domain or conclusion was changed from the frozen spec
(journal `SPEC_READY`). T2 is slightly stronger than the handoff wording (it holds without assuming
global optimality); T3 is exactly the conditional form.

## 9. Limitations

* **Global optimality is not proved for any p.** `rho p Q = R_p` remains open here; T3 is conditional.
  For p = 10 the separate project `Research/ExactOptimalityP10` proved (AXIOM-AUDITED, pending your
  review) `IsLeast {s | FeasibleSquare s} rStar` with `rStar = (4√3−3)/18 = R10` and centers
  unrestricted in the plane. Combining it with `p10_T3` would give **unconditional** finite
  non-attainment for p = 10, but that cross-project link was not formalized (it needs either a Lake
  configuration change to import `P10Main` or a combined ~21 MB single file; the mathematical
  glue is only an inclusion — configurations with centers in `Q` are special cases of
  configurations in the plane, so `rho 10 Q ≥ rStar`, while `p10_ub` gives `≤`).
* T2 is about centers restricted to `Q` (the `PC.Feas` convention); it also implies the same strict
  inequality for the unrestricted-plane version, but that variant is not stated separately.
* `audit_theorem.sh` and `researchctl.py` are convenience tools, not hardened verifiers; the raw
  `#print axioms` output was inspected directly.
* The handoff's decimal `reported_radius` values and its literature remarks are outside the claim.

## 10. Reproduce

```bash
cd ~/lean-proofs/MathResearch
/usr/bin/python3 -I Research/QinghuaExactOptimality/generators/analyze.py Research/QinghuaExactOptimality/handoff/p0*/candidate_0.json
./verify.sh Research/QinghuaExactOptimality/QHMain.lean
./audit_theorem.sh Research/QinghuaExactOptimality/QHMain.lean QH.qh_main
```
