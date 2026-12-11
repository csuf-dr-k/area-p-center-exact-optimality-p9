# Area p-Center Problem: Exact Global Optimality for p = 9

## Obtaining the repository

Clone the repository using Git, then follow the
independent verification instructions below.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p9.git
cd area-p-center-exact-optimality-p9
```

Git, Elan and internet access for obtaining the pinned
Lean and Mathlib dependencies are required.

## Mathematical Results

### Exact Global Optimality

The minimum radius required to cover the closed unit square
with nine congruent closed disks is exactly

$$
R_9=\sqrt{t^*}\approx 0.2306369278195,
$$

where the algebraic number $t^*$ is characterized by the
unique solution of a polynomial system within a certified
rational box.

The proof establishes a constructive upper bound and a
global lower bound, with disk centers unrestricted in
the Euclidean plane.

### Finite Non-Attainment

For every finite subset $V$ of the closed unit square $Q$,

$$
\rho(9,V)<\rho(9,Q)=R_9.
$$

Consequently, no finite demand set contained in the unit
square attains the continuous 9-center optimal radius.

## Formal Verification

The principal Lean theorems are:

| Theorem | Mathematical result |
|---|---|
| `P9.main` | Exact global optimality |
| `P9.nonatt` | Finite non-attainment |
| `P9.L` | Global lower bound |
| `P9.U` | Constructive upper bound |
| `P9.C0` | Existence and uniqueness of the algebraic root |
| `P9.N1` | Strict improvement for finite demand sets |

Verification status:

- All 56 Lean library modules: PASS
- Strict verification of principal theorems: PASS
- Axiom audits: PASS
- Unauthorized axioms: None
- Independent researcher review: Pending

The principal theorems depend only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Proof Methodology

The proof combines analytical geometry, certified
algebraic root isolation, an exact stress identity,
near-field analysis, and a kernel-checked far-field
branch-and-bound certificate.

The computational certificate includes:

- 2,892 frontier regions
- 399,264 exact branch-and-bound nodes
- 6,648 certificate theorems
- 56 Lean library modules

The certificate generators are untrusted. Certificate
validity is established by proved-sound Lean checkers
and verified by the Lean kernel.

## Repository Structure

| Path | Description |
|---|---|
| `cert/P9Cert/` | Complete formally verified certificate library |
| `cert/P9Cert/Final.lean` | Principal mathematical theorems |
| `P9F.lean` | Supporting assembled proof stage |
| `parts/` | Modular proof sources |
| `generators/` | Certificate generation and assembly |
| `generators/fullA/` | Final certificate regeneration data |
| `discovery/` | Computational discovery code and data |
| `handoff/` | Original specifications and reference data |
| `deliverables/` | SHA-256 source integrity manifests |
| `verification/` | Final verification and axiom-audit evidence |
| `REPORT.md` | Detailed mathematical and verification report |

## Reproducibility

- Lean: v4.37.0-rc1
- Mathlib: v4.37.0-rc1

After installing Lean through Elan, the intended
verification commands are:

    lake exe cache get
    lake build P9Cert.Final

Building `P9Cert.Final` verifies the principal exact global
optimality and finite non-attainment theorems, not just
the supporting localization certificates.

The complete certificate library is computationally
expensive to build. The original build used parallel
compilation and substantial memory resources.

The standalone build configuration passed the reported clean-room verification of the baseline commit. Complete certificate regeneration has not been
tested in the standalone environment, and some historical
generator scripts retain original workspace references.

Python pickle data should only be loaded from trusted
sources. They are not required for Lean kernel verification.


### Independent theorem and axiom inspection

After building `P9Cert.Final`, the principal theorems
can be inspected directly by importing that module.

The commands use a temporary Lean file and leave the
original verified source unchanged.

```bash
(
    set -e
    AUDIT=$(mktemp --suffix=.lean AuditXXXXXX)
    trap 'rm -f "$AUDIT"' EXIT
    printf 'import P9Cert.Final\n' > "$AUDIT"

    cat >> "$AUDIT" <<'LEAN'

#check P9.main
#check P9.nonatt

#print axioms P9.main
#print axioms P9.nonatt
#print axioms P9.L
LEAN

    lake env lean "$AUDIT"
)
```

The expected axiom dependencies for the principal theorems are:

```text
[propext, Classical.choice, Quot.sound]
```

No additional axioms or admitted proof obligations are expected.
In particular, an occurrence of `sorryAx` in the principal theorem
dependencies must not be accepted as a successful verification.

The `#check` commands display the formal mathematical statements.
The `#print axioms` commands report their transitive axiom
dependencies.

An ordinary compilation may produce no output when successful.
Check the process exit status and review any errors or warnings.
The axiom audit provides an additional independent check of the
assumptions underlying the stated results.


### Source Integrity

From the repository root, execute:

    sha256sum -c deliverables/source_manifest.sha256
    (cd cert && sha256sum -c ../deliverables/p9cert_manifest.sha256)

All 56 original certificate-module hashes remain unchanged.
The active supporting-source manifest contains 46 retained
entries, all checked against their original hashes.

Verified SHA-256 of `cert/P9Cert/Final.lean`:

    f5c9a5925c43c630ea9342187fef50e5a37a79038fb8785df00ed6be86fcbe17

## Research Provenance

- Researcher: Pawel Kalczynski
- Institution: California State University, Fullerton
- Original repository: MathResearch
- Original project: Research/ExactOptimalityP9
- Original Git commit: d022790
- Final verified checkpoint: S0007
- Original research report: December 5, 2026

The verified proof sources were preserved without modification.
The generated certificate library and final computational
certificate data were transferred separately from the original
research workspace.

The original research report is retained as a historical
record. Redundant checkpoints, preliminary computational
artifacts, and compiled executables are excluded from Git.

## Publication scope and independent reproducibility

This repository is a curated academic reproducibility supplement,
not a complete chronological archive of the research process.

The authoritative mathematical sources and their required Lean
certificate modules have been preserved without modification.

The original research repositories and their historical Git
commits are maintained separately and privately.

Independent formal verification requires only Lean, Mathlib,
Lake, and the supplied Lean source files. Python, commercial
optimization solvers, AI systems, and custom verification
scripts are not required.

The optional computational generators and data are retained
for transparency and potential certificate regeneration.
Their complete standalone regeneration has not been tested.
Some retain paths and assumptions from the original environment.

Historical research reports and generator documentation may
refer to omitted intermediate files or original execution
logs. Such references do not imply additional requirements
for formal verification.

The original successful compilation and axiom-audit records
are supplied under the verification directories.

The baseline repository passed the reported clean-room compilation from a downloaded GitHub archive. Independent human mathematical review remains separate.

## Literature

See [REFERENCES.md](REFERENCES.md) for DOI links and
institutional publication records.

## Publication source integrity

From the repository root:

```bash
sha256sum -c provenance/authoritative_proofs.sha256
```

The original source repository commit is recorded in
[provenance/original_repository.txt](provenance/original_repository.txt).

Where available, the original unfiltered source manifests
are retained under provenance/ for historical comparison.
They may list intentionally omitted development materials.
The active source manifests cover the retained source files.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
