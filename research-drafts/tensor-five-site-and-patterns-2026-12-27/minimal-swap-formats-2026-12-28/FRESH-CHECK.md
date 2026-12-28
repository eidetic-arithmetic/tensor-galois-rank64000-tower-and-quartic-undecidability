# Independent finite CSV rank check

The direct finite elimination was freshly run, using JavaScript on the pinned original CSV. Equivalent standalone checker: `node verify-csv-ranks.js`. This does not rerun the SymPy rational reconstruction, audit the prose classification, prove connectedness, or certify the all-place/global norm obstruction.

| Format | Array | Nonzero rational entries | Three flattening ranks (mod 59) | Lie action rank (mod 59) | Nullity |
|---|---:|---:|---|---:|---:|
| 588 | 1 | 56 | 5, 8, 8 | 148 | 5 |
| 588 | 2 | 136 | 5, 8, 8 | 148 | 5 |
| 777 | 1 | 47 | 7, 7, 7 | 142 | 5 |
| 777 | 2 | 47 | 7, 7, 7 | 142 | 5 |

All 286 rational entries read, coordinates unique within each tensor, denominators invertible modulo 59. The modular ranks give lower bounds over Q. The source original's displayed torus gives the corresponding characteristic-zero stabilizer dimension bound, as used in the proof. No new independent proof reconstruction or full Lean replay is claimed.

## Jointly concise continuation

Fresh JavaScript elimination from the 152-entry exact integer Square-Swap.csv gave joint flattening ranks 6, 8, 10 and joint Lie action rank 195 out of 200 modulo 59 (nullity 5). The finite format coverage construction ranges in concise_swaps.py were independently translated into set sums in JavaScript and compared to its admissibility formula for all 279,840 sorted triples with b≤32, b≤c≤2ab+1; no discrepancies. The original checker reports additional four split reductions and 61,440 swap coefficient identities; those additional checks were not independently replayed in this pass. Neither finite check establishes the global arithmetic conclusions without the written proof.
