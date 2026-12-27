"""Matrices and degree membership from Tensor-Separation. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import argparse
import json
from pathlib import Path


def sizes(q):
    if q < 3 or q == 5 or any(q % i == 0 for i in range(2, isqrt(q)+1)):
        raise ValueError("use q=3 or a prime q >= 7")
    s = 64 if q == 3 else 3 << q
    small = [8*q, 10*q, 12*q]
    return s, sorted([*small, 2*s, *(s+d for d in small)]), [4*q, 6*q, s]


def membership(q, d):
    """Return the pair (local, global), including zero."""
    s, _, _ = sizes(q)
    if d < 0 or d % 2:
        return False, False
    z = (d//2)*pow(s//2, -1, q) % q
    h = (d-z*s)//(2*q)
    return h >= 0 and h != 1, h >= 8 or h in (4, 5, 6) or (h == 0 and z%2 == 0)


def gaps(q):
    s, _, _ = sizes(q)
    return sorted([z*s+2*q*h for z in range(q) for h in (2, 3, 7)] +
                  [z*s for z in range(1, q, 2)])


def selections(q):
    """Column indices of ones. A comes first, then B."""
    if q == 3:
        for v in product(range(4), repeat=q):
            yield [6*q+4*j+x for j, x in enumerate(v)]
    else:
        for r in range(3):
            for v in product(range(2), repeat=q):
                yield [2*(3*j+r)+x for j, x in enumerate(v)]


def one_on(q, subset, value):
    row = [0]*(10*q)
    for i in subset:
        row[i] = value
    return row


def matrix(q, d):
    """Construct one equivariant matrix for a listed global generator."""
    s, generators, _ = sizes(q)
    if d not in generators:
        raise ValueError("use a global generator")
    a, b = 6*q, 4*q
    A, B = range(a), range(a, a+b)
    if d == 2*s:
        unused = A if q == 3 else B
        h = len(unused)
        for t in selections(q):
            row = one_on(q, t, 5-h//q)
            for i in unused:
                row[i] = 1
            yield tuple(row)
        for t in selections(q):
            yield tuple(one_on(q, t, 5))
        return
    add_s = d > 12*q
    first, second = {8*q:(B, B), 10*q:(A, B), 12*q:(A, A)}[d-s*add_s]
    e_a = a*((first == A)+(second == A))+s*(add_s and q != 3)
    deficit = 3*q*d-5*q*e_a
    off = A if first == B else B
    u = Fraction(deficit if first == B else -deficit, a*b)
    c = u.denominator
    assert c % 2
    for i in first:
        row = one_on(q, off, u.numerator)
        row[i] = c*5*q-len(off)*u.numerator
        yield tuple(x+(1-c)//2 for x in row)
    for i in second:
        yield tuple(x+(1-c)//2 for x in one_on(q, [i], c*5*q))
    if add_s:
        for t in selections(q):
            yield tuple(x+(1-c)//2 for x in one_on(q, t, c*5))


def permutations(q):
    """Rotation and coordinate-zero translation on the union of inputs."""
    return ([2*((i//2+1)%(3*q))+i%2 for i in range(6*q)] +
            [6*q+4*((i//4+1)%q)+i%4 for i in range(4*q)],
            [1, 0, *range(2, 6*q), 6*q+1, 6*q+2, 6*q+3, 6*q, *range(6*q+4, 10*q)])


def verify(q, d, rows):
    """No specified output action needed. Multiplicities give the row action."""
    rows = [tuple(r) for r in rows]
    assert len(rows) == d
    assert all(len(r) == 10*q and all(type(x) is int for x in r)
               and sum(r) == 5*q for r in rows)
    assert all(sum(column) == d//2 for column in zip(*rows))
    reference = Counter(rows)
    for p in permutations(q):
        assert sorted(p) == list(range(10*q))
        assert Counter(tuple(r[j] for j in p) for r in rows) == reference
    return max(abs(x) for r in rows for x in r)


def packet(q):
    return {"q":q, "columns":["A: 3q pairs", "B: q quadruples"],
            "generators":permutations(q),
            "matrices":{str(d):list(matrix(q, d)) for d in sizes(q)[1]}}


def check_packet(obj):
    q = obj["q"]
    assert tuple(obj["generators"]) == permutations(q)
    assert sorted(map(int, obj["matrices"])) == sizes(q)[1]
    return [verify(q, d, obj["matrices"][str(d)]) for d in sizes(q)[1]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="?", type=int, default=3)
    parser.add_argument("--write", type=Path, help="write all seven (possibly large) matrices")
    parser.add_argument("--verify", type=Path, help="verify an exported JSON packet")
    parser.add_argument("--degree", type=int)
    args = parser.parse_args()
    if args.verify:
        print("max absolute entries:", check_packet(json.loads(args.verify.read_text())))
    if args.write:
        args.write.write_text(json.dumps(packet(args.q), separators=(",", ":"))+"\n")
    if args.degree is not None:
        print("local, global:", membership(args.q, args.degree))
    elif not args.verify:
        print("global, local generators:", sizes(args.q)[1:])
        print("local without global:", gaps(args.q))
