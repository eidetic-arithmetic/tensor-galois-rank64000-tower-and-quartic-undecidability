"""Check the odd-input character and necessary period conditions."""
from collections import deque
from functools import lru_cache
from math import gcd, prod
from sympy import factorint, kronecker_symbol


@lru_cache(None)
def prime(p):
    # A Lucas primality certificate, using the full factorization of p-1.
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    factors = certified_factors(p - 1)
    for a in range(2, min(p, 5000)):
        if pow(a, p - 1, p) == 1 and all(
            pow(a, (p - 1) // q, p) != 1 for q in factors
        ):
            return True
    return False


def certified_factors(n):
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    assert prod(p**e for p, e in factors.items()) == n
    assert all(e > 0 and prime(p) for p, e in factors.items())
    return factors


def character(x, y):
    # gamma^n = (x + j y)/3^n and s_n = 2xy/3^(2n).
    # The selected primes are exactly those inert in both fields.
    bit = 1
    for z in (2, x, y):
        factors = certified_factors(abs(z))
        for p, e in factors.items():
            if kronecker_symbol(5, p) == kronecker_symbol(29, p) == -1:
                bit *= (-1)**e
    return bit


def samples(limit):
    x, y = 1, 0
    result = {}
    for n in range(1, limit + 1):
        x, y = -2*x - 5*y, x - 2*y
        assert x*x + 5*y*y == 9**n
        result[n] = character(x, y)
        for a, sign in ((2, -1), (5, 1), (29, 1)):
            if n % a == 0:
                assert result[n] == sign * result[n // a]
    assert [result[n] for n in range(1, 10, 2)] == [1, 1, 1, 1, -1]
    return result


def consistent(m, values):
    """Close sample labels under both unit multipliers modulo 2m."""
    known = {}
    queue = deque((n % (2*m), d) for n, d in values.items() if n % 2)
    while queue:
        i, d = queue.popleft()
        if i in known:
            if known[i] != d:
                return False
            continue
        known[i] = d
        for a in (5, 29):
            queue.append((a*i % (2*m), d))
    return True


if __name__ == "__main__":
    values = samples(76)
    print(''.join('+' if values[n] > 0 else '-' for n in range(1, 77, 2)), flush=True)
    assert all(not consistent(m, values) for m in range(1, 2856)
               if gcd(m, 145) == 1)
    assert consistent(2856, values)
    print("First period compatible with these samples and both multipliers: 2856")
