"""Replay the finite separation and mixed-difference identities over a nonabelian group."""
from itertools import permutations, product


def check_rounds():
    p = [(0,0,0), (2,0,1), (1,1,1), (3,1,2), (2,2,2), (1,2,0)]
    r, a, b = (0,1,2,0), (0,2,1), (0,2,1)
    for j, i, k in p:
        assert r[j] == (a[i]+b[k]) % 3
    for (j,i,k), (v,h,l) in product(p, repeat=2):
        if r[j] == r[v]:
            assert (j != v) == ((i,h) in {(0,1), (1,0)})
    for col in (1, 2):
        active = {0}
        for _ in range(6):
            active |= {x[0] for x in p for y in p if y[0] in active and x[col] == y[col]}
        assert len(active) == 4
        stack = []
        for n, t in enumerate(p):
            if stack and stack[-1] == (t[col], 1-n%2):
                stack.pop()
            else:
                stack.append((t[col], n%2))
        assert not stack
    assert [sum((-1)**n for n,t in enumerate(p) if t[0] == u)
            for u in range(4)] == [1, 0, 0, -1]
    print("Six-letter relation and all 36 ordered pairs checked")


def check_commutators():
    # Upper unitriangular 3x3 group mod 2, with central commutator.
    group = list(product(range(2), repeat=3))
    one = (0,0,0)

    def mul(x,y):
        a,b,c = x
        d,e,f = y
        return a^d, b^e, c^f^(a&e)

    def inv(x):
        a,b,c = x
        return a,b,c^(a&b)

    def diff(x,y):
        return mul(inv(x),y)

    def delta(f, i):
        return {w: diff(f[w[:i]+(0,)+w[i+1:]], f[w[:i]+(1,)+w[i+1:]]) for w in f}

    # Record at j on a three-dimensional cube with one multiplicative
    # input per axis. Its third differences vanish in every order.
    count = 0
    for x,y,z in product(group, repeat=3):
        f = {(i,j,k): mul(mul(x if i else one,y if j else one),z if k else one)
             for i,j,k in product(range(2), repeat=3)}
        for a,b,c in permutations(range(3)):
            assert set(delta(delta(delta(f,a),b),c).values()) == {one}
            count += 1
    print(count, "ordered differences on noncommutative cubes checked")


if __name__ == "__main__":
    check_rounds()
    check_commutators()
