"""Finite replays of continuation maxima and both encodings of positions."""
from itertools import product


def depth(k, f):
    # L = { a^n # b^f(n) : n>=0 }.  Enumerate all right languages of
    # prefixes of length <= k.  None is the dead state, ('a',n) is
    # before # and ('b',m) needs exactly m more b's.
    frontier = {("a", 0)}
    states = set(frontier)
    for _ in range(k):
        new = set()
        for state in frontier:
            if state is None:
                new.add(None)
                continue
            kind, n = state
            if kind == "a":
                new.update((None, ("a", n+1), ("b", f(n))))
            elif n:
                new.update((None, ("b", n-1)))
            else:
                new.add(None)
        states.update(new)
        frontier = new

    def first(state):
        if state is None:
            return float("inf")
        kind, n = state
        return n if kind == "b" else 1+f(n)

    def distance(left, right):
        if left == right:
            return 0
        if left is None or right is None or left[0] != right[0] or left[0] == "b":
            return min(first(left), first(right))
        # If both are before #, a distinguishing continuation must
        # be a^h # b^j. Find the first h with unequal requirements.
        n, m = left[1], right[1]
        h = 0
        while f(n+h) == f(m+h):
            h += 1
        return h+1+min(f(n+h), f(m+h))

    return max(distance(left, right) for left, right in product(states, repeat=2))


def markers():
    # Periodic jumps, g(k)=2k+1 for k>=1.
    depths = [depth(k, lambda n: 2*n) for k in range(51)]
    assert depths == [0]+[2*k+1 for k in range(1, 51)]
    print("Continuation maxima for 51 cuts", depths[:7], "...", depths[-1])
    # Replay the endpoint method with plateaux of size B.
    endpoint_rows = 0
    for B in (1, 2, 5, 11):
        for d in range(32):
            y = d+50
            for i in range(d+1):
                z = y+(y-i)//B
                assert [j for j in range(d+1) if j % B == i % B and y+(y-j)//B == z] == [i]
                endpoint_rows += 1
                y = z+3
    print("Rows decoded by endpoint and residue", endpoint_rows)
    # Nonperiodic jumps at squares. Every separating test uses a later
    # position, with no copying or shifting the stored blocks.
    count = tests = 0
    from math import isqrt
    for d in range(27):
        last = d+1
        for i in range(d+1):
            row = []
            for j in range(d+1):
                if i == j:
                    continue
                k = isqrt(last)+d+2
                y = k*k+i
                assert y > last and isqrt(y-j)**2 != y-j
                last = y
                row.append((y, True))
                tests += 1
            if not row:
                last += 1
                row.append((last, isqrt(last-i)**2 == last-i))
            assert [j for j in range(d+1) if all((isqrt(y-j)**2 == y-j) == bit
                                                 for y, bit in row)] == [i]
            count += 1
    print("Rows decoded by nonperiodic jumps", count, "separators", tests)


if __name__ == "__main__":
    markers()
