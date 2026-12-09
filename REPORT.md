# ExactOptimalityP9 — research report (2026-12-05)

## RESULT

**Status: AXIOM-AUDITED** (journal status `PROVED_PENDING_RESEARCH_REVIEW`, formal checkpoint S0007).

- All 55 certificate modules and `P9Cert.Base` built with exit 0 and no warning or error lines.
- The strict check passed for `P9.main`, `P9.nonatt` and `P9.L`: `verify.sh` 0, `audit_theorem.sh` 0, independent raw `#print axioms` 0, raw report present.
- The axioms are exactly `[propext, Classical.choice, Quot.sound]`.
- RESEARCH-REVIEWED is not claimed: it requires your review.
- Nothing is committed to Git.

**Main theorem** (`cert/P9Cert/Final.lean`, built on the `P9Cert` library):

```lean
theorem P9.main : (∃ F : Fin 9 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R9) ∧
    (∀ (F : Fin 9 → Pt) (r : ℝ), Cover Q F r → R9 ≤ r) ∧ rho 9 Q = R9 ∧
    IsLeast {r : ℝ | ∃ F : Fin 9 → Pt, Cover Q F r} R9
```

So `R9 = √t* ≈ 0.2306369278195` is the exact optimal radius for covering the closed unit square with nine equal closed disks. The certificate's threshold `Ln/Ld = 0.230636927820` is a rational upper bound for `R9`.

**Secondary results** (both AXIOM-AUDITED):

```lean
theorem P9.N1 (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) : rho 9 (V : Set Pt) < R9        -- P9F.lean, S0006
theorem P9.nonatt (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) : rho 9 (V : Set Pt) < rho 9 Q  -- Final.lean
```

`P9.nonatt` is unconditional finite non-attainment: no finite subset of `Q` attains the 9-center radius of `Q`.

## 1. Claim (frozen at intake, journal entry 4)

Nine closed disks share a radius `r`. Their centers `F : Fin 9 → ℝ × ℝ` are unrestricted in the plane, and repeats are allowed. They must cover the closed unit square `Q = [0,1]²`. Distances are explicit squared Euclidean distances, and a covering requires `0 ≤ r`.

`R9 = √t*`, where `t*` is the `t`-coordinate of the unique solution `x* = (a, b, c, k, t)` of the system below in a given box. Here `H = 1/2` and `d = (H − b)/2`.

```
f1 = a² + d² − t,  f2 = c² + b² − t,  f3 = k² + (H − 2a)² − t,  f4 = (2b − k)² + (H − 2c)² − t,
g  = 16ab²c − 8abck − 8abc − 8abk + 16ack² + 4ack − 4b²c + 2bck + 2bc − ck
```

The box `Bx` is the closed box with half-width `10⁻²⁰` in every coordinate, centred at `m = (0.1434279479829035245085390, 0.1387697896827959256213709, 0.1842181802793414222985732, 0.0881077941472857645636994, 0.0531933924740393514302257)`.

- **Claim C0:** the system has exactly one solution in `Bx`.
- **Main theorem:**
  - (U) some nine centers in `Q` cover `Q` at radius `R9`;
  - (L) every covering of `Q` by nine disks of radius `r`, with centers unrestricted, has `R9 ≤ r`.
  - Hence `rho(9,Q) = R9`, and `R9` is the least covering radius.
- **Secondary results:**
  - (N1) every finite `V ⊆ Q` has `rho(9,V) < R9`;
  - (N2) every finite `V ⊆ Q` has `rho(9,V) < rho(9,Q)`. This is finite non-attainment.

Global optimality was open at intake.

## 2. Exact Lean definitions (`parts/A_defs.lean`, `parts/C_root.lean`)

`Pt`, `sqd`, `Q`, `Cover`, `Feas` and `rho` are copied verbatim from the `QHMain.lean` conventions.

```lean
abbrev Pt := ℝ × ℝ
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)

theorem C0 : ∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0
noncomputable def xs : Fin 5 → ℝ := Classical.choose C0.exists
noncomputable def tStar : ℝ := xs 4
noncomputable def R9 : ℝ := Real.sqrt tStar
```

`sys` is the vector `(f1, f2, f3, f4, g)` in the variables `(a, b, c, k, t)`. `Bx` is the product of the closed intervals `|x i − m i| ≤ 10⁻²⁰`, so `tStar` is coordinate 4, which is `t`.

## 3. Proof structure

| Stage | Content | Key declarations | Status |
|---|---|---|---|
| C0 | Existence and uniqueness of the root in `Bx`, by a verified rational interval evaluator (`PE.iv_sound`), an exact slope matrix, a rational preconditioner and a Banach contraction (`ContractingWith`) | `P9.C0` (`P9A.lean`) | AXIOM-AUDITED (S0001) |
| U | Nine explicit centers and nine cell polygons. Every edge lies on a bisector or a side. There are 26 positive fan triangles and 18 contacts at squared distance exactly `t*`. | `P9.U` (`P9B.lean`) | AXIOM-AUDITED (S0002) |
| S1 | Exact stress identity: if the 36 contact distances are `≤ s` for witnesses with the candidate boundary coordinates, then `t* ≤ s` | `P9.S1` (`P9C.lean`) | AXIOM-AUDITED (S0003) |
| NF | Near field: every covering whose centers lie in the product box `NB` (each coordinate within 1/128 of the candidate center, in candidate labels) has `t* ≤ r²`. Uses 162 Taylor-certified legitimacy conditions plus S1. | `P9.NF` (`P9D.lean`) | AXIOM-AUDITED (S0004) |
| R | Reduction. Far-field checker `P9X`, a port of P6Loc/P8 with an indexed acceptance hook, proved sound. Centers are projected into `Q` and labelled by anchors `(i/2, j/2)`. A D4 normalization places center 4 in `1/2 ≤ x ≤ y`. The root box, the goal `Goal9` (near-field box `NB`, or center 4 strictly below the diagonal) and the threshold `Ln/Ld ≥ R9` complete it. | `P9.L_of_root` (`P9E.lean`) | AXIOM-AUDITED (S0005) |
| N1 | Finite improvement: the explicit centers move by `s·Uc`, and every point of a finite `V ⊆ Q` becomes strictly covered for small `s > 0` | `P9.N1` (`P9F.lean`) | AXIOM-AUDITED (S0006) |
| K | Conditional assembly from (L): `rho_eq_of_L`, `isLeast_of_L`, `N2_of_L` | `parts/K_main.lean` | compiled in `P9F.lean`; audited through `P9.main` / `P9.nonatt` |
| FF | Far-field certificate (the `P9Cert` library). The root-to-frontier skeleton has 2,892 frontier regions. Every region is good for `Goal9`. | `P9.lower_of_frontier`, `P9.f<r>_good`, `P9.frontier_good` | kernel-checked during `lake build` (55 modules, S0007) |
| Main | `L := lower_of_frontier frontier_good`; `main := ⟨U, L, rho_eq_of_L L, isLeast_of_L L⟩`; `nonatt := N2_of_L L` | `cert/P9Cert/Final.lean` | AXIOM-AUDITED (S0007) |

**Mathematical route for (L).** Suppose `r < R9`.
1. Project the centers into `Q`. Because `2r < 1/2`, the anchors `(i/2, j/2)`, `i, j ∈ {0,1,2}`, are covered by nine distinct centers, so a bijective labelling exists.
2. A dihedral symmetry, with the matching relabelling, moves center 4 into `1/2 ≤ x ≤ y`.
3. Scale by `SC = 2³⁰`. The labelled configuration then lies in the root box: center `k` is within `RT = Ln/Ld` of anchor `k`, and center 4 lies in `[1/2, 1/2 + RT]²`.
4. The kernel-checked branch-and-bound certificate proves `Good Ln Ld Goal9 rootBox`. That is: every configuration in the root box that covers `Q` at a radius `r ≤ Ln/Ld`, with anchor `k` covered by center `k`, satisfies `Goal9`. The certificate either refutes a sub-box (some finite witness point cannot be covered) or accepts it through the hook.
5. `Goal9` is impossible: in `NB`, the near-field theorem NF gives `t* ≤ r²`; the second case, center 4 below the diagonal, contradicts the normalization.

The certificate's checker is the stack machine `P9X.runC`, whose soundness is proved in `parts/H_loc.lean`. Its acceptance hook `accR` has three kinds of index:
- 0 accepts boxes inside `NB`;
- 1 accepts boxes in which center 4 lies strictly below the diagonal;
- `j + 2` accepts boxes contained in skeleton region `j` (`good_mono`).

## 4. Execution record

- **Environment.**
  - `Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)`.
  - `Lake version 5.0.0-src+0b77e12 (Lean version 4.37.0-rc1)`.
  - Mathlib v4.37.0-rc1.
  - Toolchain and manifest unchanged; no `lake update`.
- **Configuration change, authorized by you on 2026-12-05 ("Yes, add and build").**
  - `lakefile.toml` gained one `[[lean_lib]]` entry: `name = "P9Cert"`, `srcDir = "Research/ExactOptimalityP9/cert"`, `globs = ["P9Cert.+"]`.
  - `.gitignore` gained `Research/ExactOptimalityP9/cert/`.
  - Nothing else changed.
- **Components** (earlier checkpoints, each strictly checked on its own stage file):

  | Theorem | Checkpoint | Runs |
  |---|---|---|
  | C0 | S0001 | 00002–00004 |
  | U | S0002 | — |
  | S1 | S0003 | — |
  | NF | S0004 | — |
  | L_of_root | S0005 | 00017–00020 |
  | N1 | S0006 | 00022–00024 |

  N1 was checked in `P9F.lean`, sha256 `8ccdc7ae…24b9a7`.
- **Far-field pipeline.** All programs are my own and untrusted.
  1. **C++ branch and bound.** `discovery/loc9t` with options `d4`, `align` and `trace`: 389,349 nodes, every subtree closed, 819 s.
  2. **Exact skeleton replay.** `generators/genskel9.py`: 6,013 trace tokens, 2,892 exact frontier regions; `rootOK` holds.
  3. **Exact per-region generation.** `generators/gen9.py`, 8 workers: 399,264 exact nodes, 6,008 lookahead fallbacks, 27,554 CPU-s, wall 6,878 s.
  4. **Emission.** `generators/emit9full.py fullA/skel.pkl fullA/sub ../cert --msnode 30`.
     - Every instruction is re-checked in exact arithmetic.
     - Output: `P9Cert.Base` (P9F content plus root box and frontier data), `Skel` (44 skeleton segments plus the top skeleton), 29 batch modules, 24 split-region modules and `Final`.
     - In all: 55 modules plus Base, 216,275,137 bytes, and 6,648 `runC` certificate theorems.
  5. **Header fix (S0007).** The emitter's module docstring line exceeded 100 characters, and `lake build` linted it before the file's `set_option`. The template now breaks the line. The library was re-emitted, and each file differs from the previous emission only in that line.
- **Build.**
  - `nice -n 19 lake build P9Cert.Base:olean`: exit 0, 244 s, peak resident memory 12.1 GB, no warnings.
  - `nice -n 19 python3 -I generators/build9.py generators/fullA/plan.json generators/fullA/build 8`:
    - at most 8 concurrent `nice -n 19 lake build <module>:olean`, each started after its imports;
    - **55 of 55 modules OK, 0 failures, 0 warning or error lines**;
    - wall 3,275 s; total module time 25,730 s (7.1 h); longest module `P9Cert.S485P0`, 915 s;
    - sampled resident memory: 3–4 GB per module process.
  - Logs: `generators/fullA/build/`.
- **Library confirmation.** `nice -n 19 lake build P9Cert:elabArts P9Cert.Final:olean`: "Build completed successfully (18402 jobs)", exit 0, nothing rebuilt, no warnings.
- **Strict checks.** Command: `nice -n 19 /usr/bin/python3 tools/researchctl.py check Research/ExactOptimalityP9 --file cert/P9Cert/Final.lean --theorem <T> --timeout 3600`. File `cert/P9Cert/Final.lean`, sha256 `f5c9a5925c43c630ea9342187fef50e5a37a79038fb8785df00ed6be86fcbe17`.

  | Theorem | Result | Runs (verify, audit, raw) |
  |---|---|---|
  | `P9.main` | **PASS: verify=0; audit=0; raw=0; raw-report=yes** | 00025, 00026, 00027 |
  | `P9.nonatt` | **PASS** | 00028, 00029, 00030 |
  | `P9.L` | **PASS** | 00031, 00032, 00033 |

  `verify.sh` output: `RESULT: PASSED (no errors or warnings)`.
- **Statements printed from the built library** (`generators/fullA/build/stmt_print.txt`, exit 0):
  - the elaborated types of `P9.main`, `P9.nonatt`, `P9.L`, `P9.U` and `P9.N1`;
  - the bodies of `sqd`, `Q`, `Cover`, `Feas`, `rho`, `R9`, `tStar`, `xs`, `Bx`, `sys` and `mQ`.
  
  All are as in §2 and the RESULT section.
- **Manifests.**
  - `deliverables/p9cert_manifest.sha256`: the 56 module files. `P9Cert/Base.lean` has sha256 `c2d2e7d6…26b9875`.
  - `deliverables/source_manifest.sha256`: the stage files, `parts/`, the generators and the C++ engine sources.
- **Journal.**
  - Formal checkpoint S0007: a snapshot of all Lean sources, 214 MB, under the approved 2 GiB cap.
  - Conclusion `proved` recorded with `researchctl conclude` for `P9.main` on the checked file hash.

## 5. Axioms

Complete raw outputs:

```
'P9.main' depends on axioms: [propext, Classical.choice, Quot.sound]      (run-00027)
'P9.nonatt' depends on axioms: [propext, Classical.choice, Quot.sound]    (run-00030)
'P9.L' depends on axioms: [propext, Classical.choice, Quot.sound]         (run-00033)
'P9.N1' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00024; again from the library)
'P9.U' depends on axioms: [propext, Classical.choice, Quot.sound]         (from the library)
'P9.C0' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00004; again from the library)
```

- **Audit result:** PASSED.
- **Policy:** only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- **Forbidden constructs:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `macro` or `notation` in `parts/` or `cert/P9Cert/`. The words appear only in docstrings that state their absence.
- **Kernel decisions:** `decide` and `decide +kernel`.
- **Options set:** only `linter.mathlibStandardSet false` and `maxHeartbeats 0`.

## 6. Fidelity review (Lean statement vs. frozen claim)

- **Objects.**
  - `Pt = ℝ × ℝ`.
  - Distance is the explicit squared Euclidean `sqd`, not Mathlib's sup metric `dist` on `ℝ × ℝ`.
  - `Q` is closed, and the disks are closed (`≤ r ^ 2`).
  - `Cover` requires `0 ≤ r`.
- **Centers.**
  - In (L), `L`, `main` and `IsLeast`, the centers `F : Fin 9 → Pt` are unrestricted and may repeat. Projection into `Q` happens inside the proof (`L_of_root`), not in the statement.
  - `Feas`/`rho` constrain centers to `Q`, the QHMain convention fixed in the frozen claim. `rho_eq_of_L` relates the two versions.
- **The radius.**
  - `R9 = √tStar`, where `tStar = xs 4` is the `t`-coordinate of the root in `Bx`.
  - Because `C0` proves uniqueness, `xs` is *the* root and not an arbitrary choice.
  - The system and the box are transcribed verbatim from the frozen claim, and the independent review re-checked them.
- **Quantifiers.**
  - `main` states (U) `∃ F, (∀ i, F i ∈ Q) ∧ Cover Q F R9`, together with (L) `∀ F r, Cover Q F r → R9 ≤ r`.
  - It also states `rho 9 Q = R9` and `IsLeast {r | ∃ F : Fin 9 → Pt, Cover Q F r} R9`.
  - `nonatt` states (N2) for every `V : Finset Pt` with `∀ v ∈ V, v ∈ Q`, with strict inequality.
  - `N1` (`P9F.lean`, contained in `P9Cert.Base`) states (N1) in the same form, with `R9` on the right; `N1_set` is the `Set.Finite` version.
- **No hypothesis was added and no statement was changed.** `L` and `main` take no arguments, and `nonatt` takes exactly `V` and the membership hypothesis. The conditional results (`L_of_root`, `lower_of_frontier`, `rho_eq_of_L`, `N2_of_L`) are all discharged by kernel-checked proofs.
- **Edge cases.**
  - `r < 0` is excluded by `Cover`.
  - `V = ∅` is included (`rho 9 ∅ = 0 < R9`).
  - `Feas 9 V` is non-empty and bounded below by 0, so the `sInf` is never vacuous.
  - Coverings with coincident centers are included.
  - All eight dihedral images are handled inside the proof (`normalize`).
- **Independent review.** A separate reviewer, a subagent given only the claim and the sources, reached the same conclusion on every point above. It also found the following:
  - Every `parts/*.lean` embedded in `P9Cert.Base` matches its source apart from blank lines.
  - No forbidden construct appears in code.
  - The only options set are `linter.mathlibStandardSet false` and `maxHeartbeats 0`.
  - No standard name is redefined, and `open P9X` cannot shadow a statement name.
  - The kernel decisions are `decide` and `decide +kernel`, with no `native_decide`.
- **Not claimed.** RESEARCH-REVIEWED requires your review.

## 7. Limitations and trust base

- **Trusted:**
  - the Lean 4.37.0-rc1 kernel, including its GMP-accelerated natural-number operations, used by `decide +kernel`;
  - Mathlib v4.37.0-rc1;
  - the statement definitions in §2;
  - the `.olean` files that `lake build` produced from the hashed sources (`deliverables/p9cert_manifest.sha256`).
- **Not trusted:** all generators and the C++ engine.
  - The generators are my own code: `genskel9.py`, `gen9.py`, `lib9.py`, `emit9full.py`, `gen_fin.py`, and the code that ports the checker.
  - The C++ engine is `discovery/loc9t.cpp`.
  - They only propose certificates. Every instruction is re-checked in exact arithmetic before emission, and then by the kernel through the proved-sound checker `P9X.runC`.
- **The handoff ZIP's Python code was never executed.** Its data and text were read as input only.
- **The proof is computational.**
  - It uses 2,892 far-field regions, about 0.4 million exact branch-and-bound nodes and 213 MB of generated Lean.
  - A conventional geometric proof of (L) was not found. Such a proof would need its own review.
- **The check is expensive.**
  - `P9Cert.Base` takes about 4 min and 12 GB to build; the 55 certificate modules take about 9.5 kernel-hours in total.
  - Each module needs at most about 16 GB.
  - The build used 8 parallel `lake build` processes at niceness 19.
- **Threshold margin.** The threshold `(Ln/Ld)² ≥ mQ_t + 10⁻²⁰ ≥ tStar` uses the root box's half-width exactly. It is valid but has no slack.

## 8. Files

- `P9A.lean` … `P9F.lean`: stage files built by `generators/build.py` from `parts/`. `P9F.lean` contains every hand-written and generated component except the far-field certificate data.
- `parts/`: the sources.
  - `A_defs`, `B_iv`, `C_rootdata`, `C_root`: definitions, interval evaluator, C0.
  - `D_geom`, `E_ub`: U.
  - `F_stress`: S1.
  - `G_nf`: NF.
  - `H_loc`, `H_locC.lean.part`: checker P9X.
  - `I_reduce`: reduction.
  - `K_fin`: N1.
  - `K_main`: conditional assembly.
- `cert/P9Cert/`: the generated certificate library (git-ignored; hashes in `deliverables/p9cert_manifest.sha256`).
- `generators/`: own code, untrusted. Every certificate it produces is checked by the Lean kernel.
  - `genskel9.py`: skeleton.
  - `gen9.py`, `lib9.py`: exact replay and packing.
  - `emit9full.py`: library emitter.
  - `build9.py`: build driver.
  - `gen_fin.py`: N1 cells.
  - `build.py`: stage files.
- `discovery/`: the C++ branch-and-bound engine `loc9t.cpp` and float exploration scripts (untrusted).
- `generators/fullA/`: skeleton, per-region exact certificates, plan, emission and build logs.
- `PROGRESS.md`: the operational journal, generated by `researchctl`.
