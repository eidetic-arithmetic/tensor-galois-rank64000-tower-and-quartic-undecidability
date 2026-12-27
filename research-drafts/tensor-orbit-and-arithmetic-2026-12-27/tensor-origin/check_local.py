"""Check finite-depth color recovery and the two-place rotation exactly."""
from itertools import combinations, product
from math import gcd


def split(n, p):
    assert n > 0
    m = 0
    while n % p == 0:
        n //= p
        m += 1
    return m, n


def test_colors(p, t, length):
    units = [u for u in range(p**length) if u % p]
    profiles = list(product(range(t), units))
    count = 0
    for mask in range(1, 2**len(profiles)-1):
        colors = {q: (mask >> i) & 1 for i, q in enumerate(profiles)}

        def label(n):
            # Center -3 is not a natural number.
            m, v = split(n+3, p)
            return colors[m % t, v % p**length]

        def mixed(n, m):
            # Determine whether the entire ball n mod p^m varies.
            r, v = split(n+3, p)
            if r >= m:
                return True
            allowed = {colors[r % t, u] for u in units if (v-u) % p**(m-r) == 0}
            return len(allowed) > 1

        balls = []
        for m in range(3+length):
            balls.append({n for n in range(p**m) if mixed(n, m)})
            for u in (1, p+1):
                h = u*p**m
                for n in range(p**m):
                    actual = any(label(n+a*h) != label(n)
                                 for a in range(1, p**(t+length)+1))
                    assert actual == (n in balls[m])
                    count += 1
            if m >= length:
                assert {n % p**(m-length) for n in balls[m]} == {(-3) % p**(m-length)}

        def covers(b, a):
            # B_a contained in B_b.
            return all(n % p**a not in balls[a] or n % p**b in balls[b]
                       for n in range(p**max(a, b)))

        for a, b in product(range(4), repeat=2):
            assert (a >= b) == all(covers(b+i, a+i) for i in range(length))
    print(f"p={p} depth period={t} leading length={length}. "
          f"{2**len(profiles)-2} nonconstant tables. {count} probes.")

def test_two_places(p, q):
    k = 8*p*q
    a, b, den = 1-k*k, 2*k, 1+k*k
    assert a*a+b*b == den*den
    x, y = 1, 0
    for n in range(1, 101):
        x, y = a*x-b*y, b*x+a*y
        assert x and y
        # w/(n u) = y den/(b n x).
        num, div = y*den, b*n*x
        common = gcd(num, div)
        for r in (p, q):
            assert (div//common) % r
            assert ((num-div)//common) % (8 if r == 2 else r) == 0
    print(f"Local square classes at {p} and {q} verified through 100.")


if __name__ == "__main__":
    for triple in [(2, 2, 2), (2, 1, 3), (3, 2, 1), (5, 1, 1)]:
        test_colors(*triple)
    for a, b in combinations((2, 3, 5, 7), 2):
        test_two_places(a, b)
