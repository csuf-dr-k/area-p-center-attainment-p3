# Exact Attainment and Minimum Witness Cardinality
# for the Planar 3-Center Problem in the Unit Square

Supplementary mathematical and computational proof
repository for the research of Pawel Kalczynski,
Zvi Drezner, and Jack Brimberg.

## Mathematical results

Let Q = [0,1]^2 and let rho_3(S) denote the optimal
Euclidean covering radius of a demand set S using
three continuously located facilities.

The repository establishes:

1. The exact optimal covering radius of Q is
   sqrt(65)/16.
2. This radius is attained by a finite demand set.
3. The minimum cardinality of an attaining demand
   set is 16.
4. The minimum-cardinality attaining set is unique.
5. A finite subset S of Q attains the area optimum
   if and only if it contains the specified
   16-point boundary witness set.

Define

    T = {0, 1/8, 1/2, 7/8, 1}

and

    V = (T x {0,1}) union ({0,1} x T).

Then V is the unique minimum-cardinality attaining
demand set.

## Authoritative formal proof

The authoritative Lean source is

    P3_Global_Minimality_Lean_Fixed.lean

SHA-256:

    e79bd3b56dce3356a47b45871cd37497844bc37614b8235b12a3200c72f11402

The principal declarations in namespace P3Attainment are:

- exact_p3_attainment
- exact_p3_global_minimality
- exact_attainment_iff_contains_witness
- minimum_attaining_cardinality
- unique_minimum_attaining_set

The formal development uses exact real arithmetic
and finite combinatorial and geometric certificates.

## Requirements

- Linux with Bash
- Git
- Elan (Lean toolchain manager)
- Python 3
- GNU coreutils
- GNU time
- Internet access for initial dependency installation

No proprietary optimization solver, AI system, or
original research environment is required.

Lean toolchain:

    leanprover/lean4:v4.37.0-rc1

Mathlib revision:

    31ce06eaadf4a200c0e1407c5f10953cf606b8f8

All transitive dependencies are pinned in
lake-manifest.json.

## Reproduce the verification

From the repository root, execute:

    bash verify.sh

The script:

1. Reports the software versions.
2. Checks the SHA-256 integrity manifest.
3. Installs the pinned Lean dependencies.
4. Verifies all nine dependency revisions.
5. Builds the complete formal proof.
6. Audits ten principal theorem declarations.
7. Rejects unexpected axiom dependencies.
8. Executes all three independent Python certificates.
9. Compares their outputs with the reference outputs.
10. Checks that the proof artifacts remain unchanged.

The expected final success message is:

    P3 EXACT ATTAINMENT AND MINIMALITY: PASS

A nonzero exit status indicates verification failure.

## Formal verification trust base

The permitted foundational axioms are:

    propext
    Classical.choice
    Quot.sound

The verification script rejects additional axioms,
including sorryAx and compiler-trust dependencies,
if they occur in the audited theorem dependencies.

AxiomAudit.lean specifies the ten audited declarations.

## Independent computational certificates

The scripts directory contains three independent
exact-arithmetic verification programs:

- P3_Six_Point_Audit.py
- P3_Independent_Set_Audit.py
- P3_Global_Minimality_Exact_Audit.py

These programs can also be executed separately:

    python3 -I scripts/P3_Six_Point_Audit.py
    python3 -I scripts/P3_Independent_Set_Audit.py
    python3 -I scripts/P3_Global_Minimality_Exact_Audit.py

Reference outputs are supplied in verification/expected/.

The scripts reproduce the finite computational
checks independently of Lean. The authoritative
formal proof does not depend on trusting the
Python outputs.

## Mathematical exposition

The proof directory contains the LaTeX sources
and compiled PDF documents for:

- Exact optimality and finite attainment.
- Global minimum witness cardinality and uniqueness.

The final global minimality development supersedes
the earlier attainment-only Lean implementation.

## Scope of reproducibility

The repository supplies the complete final proof,
explicit certificate data, independent arithmetic
verification programs, and pinned dependencies.

Reproduction means independently checking the supplied
mathematical proofs and recomputing the finite
certificates. It does not require repeating the
historical exploratory search that discovered them.

## Lean toolchain compatibility

The publication source contains two localized tactic
adjustments for Lean v4.37.0-rc1. Explicit conjunction
construction replaces unrestricted recursive constructor
application.

The theorem statements, definitions, mathematical
arguments, and certificate data are unchanged.

The original source SHA-256 was:

    ec1e5f4e7f4cba62aee6c77c1fb84f61c42e3cedd037daa15f3a425c807cd9e3

The complete source difference is recorded in
verification/lean-4.37-compatibility.patch.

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
