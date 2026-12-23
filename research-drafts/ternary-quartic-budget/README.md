# Ternary quartic budget decisions (research draft)

**Research draft, 23 December 2026; not the original PUB33 release.**

[Read the standalone proof draft](paper.md). It treats a rational homogeneous quartic nonnegative on a closed pointed rational polyhedral cone in dimension three with exactly one irrational interior zero ray. The completed-square residual is automatic; the projective ray degree is 2, 3, 4 or 6. The filtered budget is decidable: the higher degrees admit effective complete enumeration, and degree two admits a finite remainder and eventual Pell-unit progressions.

This is the December 22 three-variable classification, with the quadratic-field argument explicitly specialized to three variables for this edition. It uses classical conic parametrization, nonzero Thue equations, and an effective linear-form-in-logarithms bound; the original general residual criterion comes from PUB33. It does not assert a decision for arbitrary quartics or higher dimensions.

## Contents

- [Paper](paper.md): geometry, four arithmetic cases, external theorem references, and limitations.
- [Quadratic example note](quadratic-example.md), [Lean example](QuadraticTail.lean): Pell classification of one mixed integer quartic.
- [SymPy test](ternary_checks.py) and [PARI test](ternary.gp): exact fixtures; [verification record](VERIFICATION.md).
- [Source provenance](SOURCE-BLOBS.tsv): source snapshot and Git object identifiers. The manuscript and example note are publication adaptations; the Lean and two finite-check inputs are exact copies.

There is no new general Lean formalization or external peer-review claim.