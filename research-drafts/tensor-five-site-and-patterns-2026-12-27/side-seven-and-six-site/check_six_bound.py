"""Small cyclic-kernel and projected support checks in the six-cube."""
from itertools import product

bits = (0, 1)


def span(values):
    s = {0}
    for v in values:
        s |= {x ^ v for x in s}
    return s


def sign_test():
    # Scalar evaluation divided by two is 1 on each pair sum.
    count = 0
    for a, b, c in product((1, 3, 5, 7), repeat=3):
        local = {(x, y) for x in span([a, c]) for y in span([b, c])
                 if x ^ y in span([a, b])}
        global_ = {(i*a ^ k*c, j*b ^ k*c) for i, j, k in product(bits, repeat=3)}
        assert local == global_
        count += 1
    print(f"Three disjoint pairs: all {count} triples of sums give only coboundaries.")


def square_test():
    # p exchanges pairs, f and g flip their members, r flips the extra pair.
    # For the regular subgroup f=g. The first two characters here generate
    # the dual of the elementary abelian quotient in either case.
    count = nonzero = 0
    for regular in (False, True):
        for coeff in [None, *product(bits, repeat=2)]:
            group = []
            for p, f, g, r in product(bits, repeat=4):
                if regular and f != g:
                    continue
                q = f if regular else f ^ g
                if coeff is not None and r != (coeff[0]*p ^ coeff[1]*q):
                    continue
                negative = (f ^ g) if p else (f or g)
                group.append((p, q, f ^ g, r, negative))
            for l, m in ((0, 0), (1, 0), (0, 1), (1, 1), (1, 2)):
                local = set()
                for a, b, c in product(range(4), repeat=3):
                    t = tuple(p*a ^ q*b ^ r*c for p, q, _, r, _ in group)
                    if all(x in span([neg*l, r*m])
                           for x, (_, _, _, r, neg) in zip(t, group)):
                        local.add(t)
                global_ = {tuple(i*h*l ^ j*r*m for _, _, h, r, _ in group)
                           for i, j in product(bits, repeat=2)}
                case = regular and coeff == (1, 0) and l == m == 1
                assert global_ <= local
                assert len(local) == len(global_) * (1+case)
                count += 1
                nonzero += case
    print(f"Square with optional extra flip: {count} cases, {nonzero} surviving case.")


def free_test():
    # Represent J by the first three coordinates minus the last.
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    p = (0, 0, 0)
    q = add(e[0], e[1])
    vertices = [p, q, *e[:2], *(add(q, v) for v in e[2:])]
    edges = [(i, j, h) for i, v in enumerate(vertices)
             for h, w in enumerate(e) for j, u in enumerate(vertices)
             if add(v, w) == u]
    assert len(edges) == 8
    assert all((i < 2) != (j < 2) for i, j, _ in edges)
    count = 0
    for flip, s, d in product(bits, repeat=3):
        sp, sq, dp, dq = s, s ^ flip, d, d ^ flip
        assert sq-dp == sp-dq or dp-sp == dq-sq
        count += 1
    print(f"Six positions give {len(edges)} transitions. All {count} matching label "
          "choices force a square.")


if __name__ == "__main__":
    sign_test()
    square_test()
    free_test()
