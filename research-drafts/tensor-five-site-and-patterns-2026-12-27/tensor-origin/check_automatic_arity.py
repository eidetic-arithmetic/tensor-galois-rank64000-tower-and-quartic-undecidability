"""Finite examples for the higher-arity common period criterion."""

from itertools import product


def powers(k, bound):
    a = 1
    while a <= bound:
        yield a
        a *= k


def inverse():
    # On N^2 the two summands are supported on growing diagonals of
    # opposite slopes.  Invert the two shifts (1,1), (1,-1) on Z^2.
    n = 90
    for k in (2, 3, 6, 10):
        p = set(powers(k, 4*n))
        def f(x, y):
            return x >= 0 and y >= 0 and ((x+y in p) ^ (x-y in p))
        def diff(x, y):
            return f(x, y) ^ f(x-1, y-1) ^ f(x-1, y+1) ^ f(x-2, y)
        support = [(a, b) for a in range(n+1) for b in range(-1, 2*n+1)
                   if diff(a, b)]
        assert len(support) <= 6*len(p)
        for x, y in product(range(n+1), repeat=2):
            # Solve x-a=i+j, y-b=i-j for nonnegative integral i,j.
            value = sum(x-a >= abs(y-b) and (x-a+y-b) % 2 == 0
                        for a, b in support) % 2
            assert value == f(x, y)
        print(f"Base {k}: {len(support)} differences in the required box, "
              f"{(n+1)**2} values recovered.")


def carries():
    cases = kills = 0
    # Fixed suffix of four equal blocks followed by a final digit.
    # The varying coordinate has interior blocks.  The other is
    # constant, including the extreme cases that propagate carries.
    for k in (2, 3, 6):
        b = k*k
        for prefix, u, tail, shift in product((0, 1, b-1),
                                               (0, b-1, 1), (0, k-1), range(-8, 9)):
            q = k*b**4
            last = tail+k*u*((b**4-1)//(b-1))
            adjust, z = divmod(last+shift, q)
            assert adjust in (-1, 0, 1)
            assert not adjust or (u == 0 if adjust == -1 else u == b-1)
            v = u-adjust*(b-1)
            for length in range(10):
                r = b**length
                actual = (prefix*r + u*((r-1)//(b-1)))*q+last+shift
                predicted = ((prefix+adjust)*r + v*((r-1)//(b-1)))*q+z
                assert actual == predicted
                assert (actual < 0) == (prefix+adjust < 0)
                kills += actual < 0
                cases += 1
    print(f"Boundary carry tests: {cases}, including {kills} killed terms.")


def unbounded_periods():
    # For the automatic relation p|x, p a power of k, take the
    # return words 01 and 10 above the digit specifying p.
    # Here [V]-[U]=k-1 and gcd(k-1,p)=1 even in composite bases.
    cases = 0
    for k in (2, 3, 4, 6, 10, 12):
        for p in powers(k, 1024):
            for z in (0, p-1, p+1, 2*p-1):
                h = lambda t: (z+t*(k-1)) % p == 0
                hits = [t for t in range(-p, 2*p) if h(t)]
                assert len(hits) == 3
                assert hits[1]-hits[0] == hits[2]-hits[1] == p
                cases += 1
    print(f"Nonuniform family: {cases} signed fibers have exact period p.")


if __name__ == "__main__":
    inverse()
    carries()
    unbounded_periods()
