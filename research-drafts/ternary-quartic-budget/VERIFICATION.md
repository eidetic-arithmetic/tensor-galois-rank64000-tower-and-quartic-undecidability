# Verification scope

23 December 2026 public-draft preparation:

- Freshly ran the exact SymPy script with Python 3 and SymPy 1.14.0. It returned: `Two 3-dimensional quartic spaces and both S4 examples checked.` All assertions passed. This verifies particular quartic linear spaces, factors, real root counts and norm polynomial identities, not the general theorem.
- PARI/GP is not installed in the publication environment. The supplied original script uses certified initialization and the historical classification note records a successful run in 2.17.2; this was not freshly rerun. To replay use `gp -fq ternary.gp`.
- Lean is not installed in the publication environment. The historical companion records successful Lean/leanchecker runs on 22 December using Lean 4.36.0 + Mathlib and only standard axioms (or a subset). The exact source `QuadraticTail.lean` is reproduced. It checks the concrete norm example's classification, injectivity and step invariance; it does not prove the full theorem. With the pinned toolchain and Mathlib of the main repository available, run `lean -DautoImplicit=false -o QuadraticTail.olean QuadraticTail.lean` followed by kernel replay.
- The proof draft incorporates the December 22 arguments and a dimension-three specialization of the Pell construction; no fresh independent specialist review or theorem-level Lean certification is claimed.

To replay the fresh check: `python3 ternary_checks.py`.