"""Exact checks of valuation extraction, including a noncyclic field."""
from itertools import product
from math import gcd, isqrt


def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def forms(n, x, y):
    return x, y, n + 8*x + 128*y, n + 8*y + 128*x, n + 64*x + 1152*y


def check_five():
    # m=2, h=4, W=24, r=5, P=8, b=2, d=18.
    count = 0
    for k, a, b in product(range(16), range(0, 16, 2), range(0, 16, 2)):
        for x, y, c in product((1, 3, 5, 7), repeat=3):
            values = forms(c << k, x << a, y << b)
            if all(val(t, 2) % 2 == 0 for t in values):
                assert k % 2 == 0
            count += 1
    print(f"Five forms with P=8: {count} soundness checks.")
    limit = 170
    top = max(forms(3*7*127, 5+24*limit, 5+24*limit))
    prime = bytearray(b"\1")*(top+1)
    prime[:2] = b"\0\0"
    for q in range(2, isqrt(top)+1):
        if prime[q]:
            prime[q*q::q] = bytes((top-q*q)//q+1)
    candidates = [5+24*t for t in range(1, limit+1) if prime[5+24*t]]
    hits = 0
    for k, unit in product(range(0, 12, 2), range(1, 128, 2)):
        i = -k % 4
        c = 5*pow(3*unit, -1, 8) % 8
        x, y = next((x, y) for x, y in product(candidates, repeat=2)
                    if all(prime[z] for z in forms(3*c*unit, x, y)))
        values = forms(3*c*unit << (k+i), x << (k+i), y << (k+i))
        assert i in (0, 2)
        for z in values:
            assert val(z, 2) % 4 == 0
            assert (z >> (k+i)) % 24 == 5
        hits += 1
    print(f"{hits} simultaneous prime witnesses after division, residue 5 mod 24.")


def check_cubic():
    # Norm on Z[cube root of 2], with the inert prime 7.
    assert not any(t**3 % 7 == 2 for t in range(7))
    count = 0
    for x, y, z in product(range(-15, 16), repeat=3):
        if not (x or y or z):
            continue
        value = x**3+2*y**3+4*z**3-6*x*y*z
        assert val(abs(value), 7) == 3*val(gcd(x, y, z), 7)
        count += 1
    print(f"Non-Galois cubic integral norm: {count} exact valuations at 7.")


if __name__ == "__main__":
    check_five()
    check_cubic()
