"""Exact finite checks for the position and character formulas of §§60–62."""

from itertools import product


def rotate(x, j):
    k = j % len(x)
    return x[-k:] + x[:-k]


def pairing(a, x, m):
    return sum(u * v for u, v in zip(a, x)) % m


def lamp_test(m):
    # Cyclic shift g and a lamp k at zero. q0 = g and q1 = g k.
    # The sequence of lamp values is a quadratic in the position.
    p = 2 * m
    lamps = list(product(range(m), repeat=p))
    unit = (1,) + (0,) * (p - 1)
    total = 0
    changed = 0
    for b, c in product(range(m), repeat=2):
        chi = tuple((b * j + c * j * (j - 1) // 2) % m for j in range(p))
        for j in range(p):
            # Left and right characters on the same position are conjugate.
            right = rotate(chi, -j)
            for x in lamps:
                assert pairing(chi, x, m) == pairing(right, rotate(x, -j), m)
            for t in range(2):
                steps = set()
                left_steps = set()
                for x in lamps:
                    y = rotate(tuple((v + t * u) % m for v, u in zip(x, unit)), 1)
                    steps.add((pairing(chi, rotate(y, -j-1), m)
                               - pairing(chi, rotate(x, -j), m)) % m)
                    left_steps.add((pairing(chi, y, m) - pairing(chi, x, m)) % m)
                    total += 1
                assert steps == {t * chi[-j % p] % m}
                changed += int(len(left_steps) > 1)
    assert changed
    print(f"m={m} with period {p} passed {total:,} left shifts of right characters.")
    print(f"The same left-character label in all positions fails in {changed} shift classes.")


def period_test():
    total = 0
    full = {}
    for m in range(1, 18):
        for a, b, c in product(range(m), repeat=3):
            vals = [(a + b * j + c * (j * (j - 1) // 2)) % m
                    for j in range(4 * m + 3)]
            assert vals[:2*m+3] == vals[2*m:]
            assert not any((d - 3 * c1 + 3 * b1 - a1) % m
                           for a1, b1, c1, d in zip(vals, vals[1:], vals[2:], vals[3:]))
            if vals[:m] != vals[m:2*m]:
                full[m] = (a, b, c)
            total += 1
    assert set(full) == set(range(2, 18, 2))
    print(f"Checked {total:,} quadratic sequences for orders 1 through 17.")
    print("The smaller period m fails at every even order in that range.")


def swap_chain():
    # The quotient (Z/3)^2 has three fixed vertices for the generator swap.
    # Add the edge-chain mod 2 to the endpoint, then take the fixed points.
    q = 3
    zero = (0, 0)
    start = (zero, 0)
    seen = {start}
    frontier = [start]
    while frontier:
        (i, j), chain = frontier.pop()
        for a in (0, 1):
            end = ((i + 1 - a) % q, (j + a) % q)
            nxt = end, chain ^ (1 << (2 * (q * i + j) + a))
            if nxt not in seen:
                seen.add(nxt)
                frontier.append(nxt)

    def swap(chain):
        return sum(((chain >> (2 * (q * i + j) + a)) & 1)
                   << (2 * (q * j + i) + 1 - a)
                   for i, j, a in product(range(q), range(q), range(2)))

    fixed = [(end, mask) for end, mask in seen if end == end[::-1] and mask == swap(mask)]
    assert {end for end, _ in fixed} == {zero}
    assert len(seen) == q * q * (1 << (q * q + 1))
    print(f"All {len(fixed)} swap-fixed states among {len(seen):,} chain states project to zero.")


if __name__ == "__main__":
    period_test()
    for order in (2, 3):
        lamp_test(order)
    swap_chain()
