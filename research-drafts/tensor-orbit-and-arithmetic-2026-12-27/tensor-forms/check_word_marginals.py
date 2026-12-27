"""Independent replays of the group-ring truncations and lattice solver."""
from itertools import product
from math import comb
from random import Random

from word_marginals import (Equation, Intersection, Obstruction, Ordered, Sum,
                            Variable, from_tensor, push, radius, reduce_word,
                            solve, tensor_product, to_tensor, truncate)


def add(a, w, c):
    a[w] = a.get(w, 0) + c
    if not a[w]:
        del a[w]


def multiply(a, b):
    ans = {}
    for x, m in a.items():
        for y, n in b.items():
            add(ans, reduce_word(x + y), m * n)
    return ans


def binom(n, k):
    if n < 0:
        return (-1)**k * comb(k - n - 1, k)
    return comb(n, k)


def involutions(w):
    raw = []
    for x in w:
        for y in ((x, 0) if x > 0 else (0, -x)):
            if raw and raw[-1] == y:
                raw.pop()
            else:
                raw.append(y)
    return raw


def by_subsequences(w, n):
    # Compute the even coefficient by running through subwords of the
    # reduced path in the free product of involutions, with 0 for *.
    y = involutions(w)
    a = len(y) // 2
    out = {}
    for bits in product((0, 1), repeat=len(y)):
        k = sum(bits)
        if k % 2 or k > 2 * n:
            continue
        coeff = (-1)**(k // 2 + sum(bits[1::2])) * binom(n - a, n - k // 2)
        path = [x for x, b in zip(y, bits) if b]
        add(out, reduce_word((-1)**i * x for i, x in enumerate(path)), coeff)
    return out


def basis():
    rng = Random(51291)
    sample = 0
    for r in (1, 2, 3):
        for d in range(7):
            for t in product(range(1, r + 1), repeat=d):
                a = from_tensor({t: 1})
                assert max(map(radius, a)) <= (d + 1) // 2
                assert to_tensor(a) == {t: 1}
                u = tuple(rng.randint(1, r) for _ in range(rng.randint(0, 5)))
                assert from_tensor(tensor_product({t: 1}, {u: 1})) == multiply(a, from_tensor({u: 1}))
                sample += 1
    print(sample, "basis vectors invert integrally and their products agree with direct reduction")
    sample = 0
    for d in range(5):
        for w in product((-2, -1, 1, 2), repeat=d):
            a = {reduce_word(w): 1}
            assert 2 * radius(w) == len(involutions(w))
            assert from_tensor(to_tensor(a)) == a
            for n in range(3):
                t = truncate(a, n)
                assert t == by_subsequences(w, n)
                assert all(radius(g) <= n for g in t)
                assert all(set(map(abs, g)) <= set(map(abs, reduce_word(w))) for g in t)
                for f in product((0, 1, 2), repeat=2):
                    assert push(t, f) == truncate(push(a, f), n)
                    sample += 1
    print(sample, "truncations agree with the involution formula after every two-letter substitution")


def scalar(rhs):
    return {w: (c,) for w, c in rhs.items()}


def expect_no(variables, equations, degree=None):
    obs = solve(variables, equations)
    assert isinstance(obs, Obstruction) and obs.verifies(variables, equations)
    if degree is not None:
        assert obs.degree == degree, obs
    return obs


def equations():
    rng = Random(87035)
    cases = 0
    # Both arrays contribute to every equation, with images that can collapse.
    for _ in range(16):
        known = []
        for i in range(2):
            a = {}
            for _ in range(6):
                g, h = rng.randrange(4), rng.randrange(4)
                add(a, reduce_word((g, -h)), rng.randint(-2, 2))
            known.append(a)
        eqs = []
        for _ in range(4):
            terms = []
            rhs = {}
            for i in range(2):
                f = tuple(rng.randrange(3) for _ in range(3))
                k = rng.choice((-3, -1, 1, 2))
                terms.append((i, f, ((k,),)))
                for g, n in push(known[i], f).items():
                    add(rhs, g, n * k)
            eqs.append(Equation(2, tuple(terms), scalar(rhs)))
        ans = solve([Variable(3), Variable(3)], eqs)
        assert not isinstance(ans, Obstruction)
        assert all(radius(w) <= 1 for a in ans for w in a)
        for eq in eqs:
            checksum = {}
            for i, f, ((k,),) in eq.terms:
                for g, m in push({w: v[0] for w, v in ans[i].items()}, f).items():
                    add(checksum, g, m * k)
            assert scalar(checksum) == eq.rhs
            cases += 1
    print(cases, "coupled equations on signed measures checked by direct pushforward")


    one = ((0, (1,), ((1,),)),)
    for n in range(1, 7):
        rhs = scalar({reduce_word((1,) * j + (-1,) * n): (-1)**j * comb(2 * n, j)
                      for j in range(2 * n + 1)})
        assert max(map(radius, rhs)) == n
        assert solve([Variable(1)], [Equation(1, one, rhs)]) == [rhs]
        obs = expect_no([Variable(1)], [Equation(1, one, {}), Equation(1, one, rhs)], 2 * n)
        assert obs.modulus == 2
    print("the sharp one-letter examples through radius six first fail in degree twice the radius")

    # Allowed coefficients in Z² depend on the letters that actually occur.
    var = Variable(2, 2, (({1, 2}, (1, 1)), ({1}, (1, 0)), ({2}, (0, 2))))
    terms = ((0, (1, 2), ((1, 0), (0, 1))),)
    rhs = {(-1,): (2, -3), (2,): (1, 3), (1, -2): (4, 4)}
    assert solve([var], [Equation(2, terms, rhs, 2)]) == [rhs]
    expect_no([var], [Equation(2, terms, {**rhs, (2,): (1, 2)}, 2)], 1)
    expect_no([var], [Equation(2, terms, {**rhs, (1, -2): (4, 6)}, 2)], 2)
    expect_no([Variable(1, allowed=())], [Equation(1, one, {(): (1,)})], 0)
    print("support subgroups detect a missing parity at one letter and equality at two letters")

    # In the alternating basis, this word lies in I_1 I_2 but not I_2 I_1.
    p = Ordered((0, 1), (1, 0))
    q = Ordered((1, 0), (0, 1))
    a = Ordered((0, 1))
    b = Ordered((1, 0))
    rhs = scalar(from_tensor({(1, 2): 1}))
    for ideal in (p, Sum((p, q)), Intersection((a, b)), Intersection((Sum((p, q)), p))):
        assert solve([], [Equation(2, (), rhs, modulo=ideal)]) == []
    for ideal in (q, Intersection((p, q))):
        expect_no([], [Equation(2, (), rhs, modulo=ideal)], 2)
    print("reversing two kernel ideals changes the answer, including in intersections")


if __name__ == "__main__":
    basis()
    equations()
