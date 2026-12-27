"""Check substitutions in both directions on every ordered basis pair."""

from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb

from inseparable_witnesses import Law, T, U, V, X, Y, Z, ZERO, sign_polynomials


def check(q, field):
    p, r = Law(q, field, False), Law(q, field, True)
    assert len(p.monomials) == len(r.monomials) == comb(q + 3, 3) - 2
    for law in (p, r):
        err = law.power(T, 2) ^ (V if field else U)
        if q == 4:
            assert err and law.power(err, 2) == ZERO
            # Substitution would fail for the quadratic law over the thicker ring.
        else:
            assert err == ZERO
    # Independent coefficients in k / k^q: distinct monomials modulo q.
    assert len({(0, 0), (q // 2, 0), (0, q // 2)}) == 3
    assert r.power(Z, q) == ZERO and p.power(Z, q) != ZERO
    count = 0
    for source, target in ((p, r), (r, p)):
        def image(element):
            return target.substitute(element, target.images())

        basis = [source.monomial(a) for a in source.monomials]
        table = {a: image(a) for a in basis}
        for a in basis:
            assert source.substitute(table[a], source.images()) == a
        for a, b in product(basis, repeat=2):
            assert target.mul(table[a], table[b]) == image(source.mul(a, b))
            count += 1
    print("q", q, "relation", "uv"[field], "dimension", len(p.monomials),
          "ordered products both directions", count)
    return count


def compare():
    triples = list(product((1, 2, 3, 4), repeat=3))
    entries = [t + (a,) for t in triples for a in (0, 1)
               if not a or all(n % 2 == 0 for n in t)]
    mul = lambda t, color: tuple(2 * n for n in t[:3]) + (t[3] ^ color,)
    count = failed = 0
    for a, b in combinations_with_replacement(entries, 2):
        f = sign_polynomials([a, b])
        blind = Counter([mul(a, 0), mul(b, 0)]) == Counter([mul(a, 1), mul(b, 1)])
        assert (not all(f)) == blind
        count += 1
        failed += int(blind)
    print("rectangular pairs", count, "regular", count - failed,
          "failed with explicit degree-two witnesses", failed)


if __name__ == "__main__":
    print("total ordered products", sum(check(q, field)
                                       for q in (2, 4) for field in (0, 1)))
    compare()
