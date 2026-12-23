# Verification record

On 23 December 2026 the assertion-bearing `bounds()` calculation in `odd_tensor.py` was freshly replayed via Python 3, printing all six rows for m = 100, 128, 250, 500, 1000, 10000; the assertions passed.

The script tests rational inequalities and toy graph cuts used in the subsequent comparison. Its full command-line mode writes a TSV: `python3 odd_tensor.py`. The provided evidence directory exists for its output. The geometric theorem inputs and all new asymptotic rank statements are not proved by the script. The separate resulting bound in the comparison is superseded by the December 22 publications as described in the README. No Lean coverage, fresh theorem proof audit or novelty determination is claimed.