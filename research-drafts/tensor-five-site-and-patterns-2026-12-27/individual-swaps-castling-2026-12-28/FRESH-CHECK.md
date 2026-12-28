# Fresh finite replay — 28 December 2026 UTC

The source checkers are preserved byte-for-byte. The public sync independently translated their finite linear-algebra, enumeration, set and rational-coordinate routines into JavaScript, using modular Gaussian elimination modulo 59 and integer arithmetic in Q(√5,√29). The following matched:

- **33** core stabilizer Lie nullities of five; **122** attachment rank/dimension tests passed.
- Marked-line permutations: unique hit (8,−8,19,−1,3,−17); the two cross-ratios 33,52 have inverses outside the given pair; four congruence-test values 43,58,46,12 and rank at least two for their symmetric-part rows.
- **20,300** reduced five-/six-site formats in the reported finite construction-range comparisons, no discrepancies.
- **3,905,226** sorted upper-range candidate checks through largest side **5806**, zero unresolved verdicts. The same routine gave '?' for (5,1212,5807) terminating at (5,7,12), and 'no' for (6,267,1556) terminating at (6,8,9).
- **136** exact rational integer entries independently reconstructed from the split field coefficients and compared with every CSV row; all four modulo-59 split reductions (sign choices for √5,√29) matched, and **61,440** exchange identities passed over 64 multiplier triples.

| Array | Integer entries | Three flattening ranks (mod 59) | Lie action rank (mod 59) | Lie nullity |
|---|---:|---|---:|---:|
| Member 1 | 68 | 6,8,10 | 195 | 5 |
| Member 2 | 68 | 6,8,10 | 195 | 5 |
| Joint | 136 | 6,8,10 | 195 | 5 |

Direct modular ranks give lower bounds in characteristic zero. The theoretical torus/normalizer, projection, and higher-dimensional exclusion arguments are in the manuscript. Finite reconstruction and bound checks are not an independent verification of those arguments. No fresh Lean replay or Python execution is represented: this was an independent finite translation/replay against the exact shipped sources.
