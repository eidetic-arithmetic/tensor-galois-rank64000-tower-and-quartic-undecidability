"""Small exact checks for The cost of changing the tags."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

from priority_lifts import PriorityLifts


def reduce_even(w):
    out = []
    for a in w:
        if out and a == out[-1]:
            out.pop()
        else:
            out.append(a)
    return tuple(out)


def paired(w):
    a = []
    for i in range(0, len(w), 2):
        prefix = w[:i + 1]
        a.extend((w[i], y) for y in prefix)
        a.extend((w[i+1], y) for y in reversed(prefix))
    return reduce_even(a)


def check_pairs():
    count = identifications = 0
    for length in range(0, 10, 2):
        for w in product(range(3), repeat=length):
            delta = paired(w)
            assert reduce_even(x for x, _ in delta) == reduce_even(w)
            assert reduce_even(y for _, y in delta) == ()
            assert delta == paired(reduce_even(w))
            count += 1
            for h in product(range(2), repeat=3):
                assert reduce_even((h[x], h[y]) for x, y in delta) == paired(
                    reduce_even(h[x] for x in w))
                identifications += 1
    print(f"Paired lists: {count} words and {identifications} identifications")


def multiply(a, b):
    # Both inputs are homogeneous, so each concatenation has a unique split.
    return Counter({x+y: c*d for x, c in a.items() for y, d in b.items()})


def bracket(a, b):
    c = multiply(a, b)
    c.subtract(multiply(b, a))
    return c


def sharp_switches():
    tests = 0
    # Linear term of a switched traversal for a word of pairs.
    # Project to the specified tag coordinate and sum only steps
    # reaching height one. Other steps have total exponent zero.
    for k in range(1, 9):
        m = []
        for j in range(1, k+1):
            paired_letters = paired(((j, 1), (0, 1), (0, 0), (j, 0)))
            for active in (0, 1):
                value = Counter()
                for i, (x, y) in enumerate(paired_letters):
                    a, b = x if active else y
                    if a and b:
                        value[(a,)] += (-1)**i
                assert value == Counter({(j,): active})
            m.append(value)
        lie = m[-1]
        for x in reversed(m[:-1]):
            lie = bracket(x, lie)
        assert len(lie) == 2**(k-1)
        for l in range(10):
            value = sum((-1)**(l - b.bit_count()) * comb(b.bit_count(), l) *
                        lie[tuple(range(1, k+1))] for b in range(1 << l))
            assert value == 1
            tests += 1
    print(f"Sharp switch witnesses: {tests} pairs of depths through t=9, d=10")


class BalancedTrees(PriorityLifts):
    def priority(self, counts):
        return tuple(sorted(range(len(counts)), key=lambda i: Fraction(counts[i]+1, self.q[i])))


def priorities():
    # Exhaust four-tuples of partitions on three letters and weights
    # 1 or 2. Counts beyond q_h come after both unmet targets, so
    # cannot split their blocks or affect the order before them.
    parts = ((0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0))
    pair_checks = tight = cases = 0
    for q in product((1, 2), repeat=4):
        limit = sum(q) - 2
        for rows in product(parts, repeat=4):
            machine = BalancedTrees(rows, q, 0)
            cases += 1

            @cache
            def transitions(counts):
                tree = machine._tree(machine.priority(counts))
                steps = []
                for edge in tree[1:]:
                    h = edge.label
                    s = edge.support
                    split = {j for j in range(4)
                             if any(rows[j][x] == rows[j][y] for x in s
                                    for y in range(3) if y not in s)}
                    if h is None or counts[h] >= q[h]:
                        assert all(counts[i] >= q[i] for i in split)
                        continue
                    nxt = list(counts)
                    nxt[h] += 1
                    steps.append((tuple(nxt), split))
                return steps

            @cache
            def greatest(counts, i, j):
                scores = [0]
                for nxt, split in transitions(counts):
                    if nxt[i] < q[i] and nxt[j] < q[j]:
                        scores.append((i in split or j in split) + greatest(nxt, i, j))
                return max(scores)

            for i, j in combinations(range(4), 2):
                bound = greatest((0,)*4, i, j)
                assert bound <= limit
                tight += bound == limit
                pair_checks += 1
            greatest.cache_clear()
            transitions.cache_clear()
    print(f"Priority paths: {cases} ordered systems, {pair_checks} pair bounds, "
          f"{tight} attaining Q-2")


if __name__ == "__main__":
    check_pairs()
    sharp_switches()
    priorities()
