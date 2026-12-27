"""Check the separation, without any local field packages."""
from itertools import product
from pathlib import Path
from math import gcd
import json

from separation import check_packet, gaps, matrix, membership, sizes, verify


def closure(steps, top):
    """Bit i stands for degree 2i, through top inclusive."""
    mask = (1 << (top//2+1))-1
    active = 1
    for step in steps:
        assert not step%2
        w = step//2
        while 2*w <= top:
            active |= (active << w) & mask
            w *= 2
    return active


def profile(q):
    s, glob, loc = sizes(q)
    end = (q-1)*s+16*q
    top = end+20*q
    M, N = closure(glob, top), closure(loc, top)
    assert M & ~N == 0
    assert N ^ M == sum(1 << (x//2) for x in gaps(q))
    assert (N ^ M).bit_count() == (7*q-1)//2
    assert ((1 << (top//2+1))-1-M).bit_length()*2-2 == end-2*q
    assert (M >> (end//2)).bit_count() == 10*q+1
    n = s if q == 3 else 5*s
    assert (N >> (n//2)) & 1 and not (M >> (n//2)) & 1
    assert all(membership(q, d) == (True, False) for d in gaps(q))
    assert all(membership(q, d) == (True, True) for d in glob)
    if q <= 11:
        for d in range(top+1):
            assert membership(q, d) == ((False, False) if d%2 else
                                        (bool(N >> (d//2) & 1), bool(M >> (d//2) & 1)))
    return top


def check_small():
    # Projection of a row stabilizer to C9 has order t, index of its
    # translation part is 2**c. Count the required independent constraints.
    possibilities = []
    for t in (1, 3, 9):
        for c in range(19):
            e = (9//t)*(1 << c)
            if e > 64:
                continue
            if c >= t:
                possibilities.append((e, "A", t, c))
            if c >= 2*(t//gcd(t, 3)):
                possibilities.append((e, "B", t, c))
    smaller = sorted({e for e, *_ in possibilities if e < 64})
    assert not (closure(smaller, 64) >> 32)
    assert [item for item in possibilities if item[0] == 64] == [(64, "B", 9, 6)]
    kernel = [v for v in product(range(4), repeat=9)
              if all(sum(v[j::3]) % 4 == 0 for j in range(3))]
    assert 4**9//len(kernel) == 64
    assert all({v[i] for v in kernel} == set(range(4)) for i in range(9))
    needed, rem = divmod(18*32, 64)
    assert not rem and needed % 2
    print("q=3 possible smaller orbit sizes:", smaller)
    print("only candidate at 64: projection C9, translation kernel", len(kernel),
          "of", 4**9, "required A sum", needed, "even forced")


def partitions(n, k=1):
    if n == 0:
        yield ()
    for h in range(k, n+1):
        for tail in partitions(n-h, h):
            yield (h, *tail)


def check_local():
    # Degree-30 decompositions when all field degrees are even. For a
    # field use the worst subfield alternative. Else use selections.
    count = 0
    for p in partitions(15):
        degrees = [2*x for x in p]
        costs = [24, *degrees]
        if len(p) == 1:
            costs.append(40)
        else:
            for h in degrees:
                k = h & -h
                if k**(h//k) <= 64:
                    costs.append(k**(h//k))
        assert closure(costs, 64) >> 32
        count += 1
    print("degree-30 decompositions checked:", count)


if __name__ == "__main__":
    check_local()
    check_small()
    packet = json.loads(Path(__file__).with_name("separation-64.json").read_text())
    print("q=3 stored certificates, max absolute entries:", check_packet(packet))
    for q in (3, 7, 11):
        _, gens, _ = sizes(q)
        bounds = [verify(q, d, matrix(q, d)) for d in gens]
        print("q=%d entries checked: %d, max absolute entry: %d" %
              (q, sum(gens)*10*q, max(bounds)))
        if q == 3:
            assert all(packet["matrices"][str(d)] == [list(r) for r in matrix(q, d)]
                       for d in gens)
    for q in (3, 7, 11, 13, 17, 19):
        print("q=%d monoids checked through %d, differences: %d" %
              (q, profile(q), len(gaps(q))))
    print("degree gaps at q=3:", gaps(3))
