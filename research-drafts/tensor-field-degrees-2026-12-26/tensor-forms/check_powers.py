"""Exact finite checks for the powers and cancellation paper."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import lcm
from powers import convolution, first_equal, obstruction, power


def test_sharp():
    for e in range(2, 22):
        if e%2:
            a = {(i,):e-1+e*(i==0) for i in range(e)}
            b = {(i,):e+1-e*(i==1) for i in range(e)}
        else:
            a, b = {(0,):1}, {(1,):1}
        assert first_equal(a,b,(e,)) == lcm(2,e)
    print("Sharp exponents, cyclic groups of orders 2 through 21")


def test_collision():
    pairs = singles = 0
    for e in range(2, 8):
        bound = lcm(2,e)
        for mass in range(1,5):
            words = list(combinations_with_replacement(range(e),mass))
            meetings = defaultdict(list)
            for n in range(1, 2*bound+1):
                classes = defaultdict(list)
                for i, w in enumerate(words):
                    a = {(k,): w.count(k) for k in set(w)}
                    pn = power(a, n, (e,))
                    classes[tuple(sorted(pn.items()))].append(i)
                    singles += 1
                for c in classes.values():
                    for pair in combinations(c, 2):
                        meetings[pair].append(n)
            for times in meetings.values():
                assert bound%times[0] == 0
                assert times == list(range(times[0], 2*bound+1, times[0]))
                pairs += 1
    print("Direct convolution powers:",singles,"pairs meeting:",pairs)


def test_regular():
    count = 0
    for moduli in [(2,), (3,), (4,), (5,), (2,2)]:
        from powers import group
        for mass in range(1,6):
            for letters in combinations_with_replacement(group(moduli),mass):
                mark = {x:letters.count(x) for x in set(letters)}
                q = obstruction(mark, moduli)
                if q is not None:
                    B = {x:w for x,w in q.items() if w>0}
                    C = {x:-w for x,w in q.items() if w<0}
                    assert B and C and B != C
                    assert convolution(mark,B,moduli) == convolution(mark,C,moduli)
                    count += 1
    print("Singular colored marks with distinct matching products:",count)


if __name__ == "__main__":
    test_sharp()
    test_collision()
    test_regular()
