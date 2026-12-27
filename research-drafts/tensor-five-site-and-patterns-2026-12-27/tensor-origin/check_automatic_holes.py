"""Finite checks for changing depths and the two interchangeable word loops."""

from itertools import product
from math import gcd


def transfer():
    shallower = equal = deeper = drop = 0
    for p in 2, 3, 5, 7:
        for k, new_k, a in product(range(3, 7), range(3, 7), range(3)):
            for u in 0, 1, 2:
                order = p**(k+u)
                A = k+u+a
                if u == 0:
                    # Shrink the primary order to p^H keeping the translation.
                    new_A = a+2
                    assert A > new_A and p**new_k % p**(new_A-a) == 0
                    drop += 1
                    continue
                for N, new_N, B, translation in product(range(1, 9), repeat=4):
                    if N*new_N*B*translation % p == 0:
                        continue
                    new_B = B*new_N*pow(N, -1, p**u) % p**u
                    new_A = new_k+u+a
                    # In Q/Z the p-part of alpha has numerator translation/B
                    # after cancelling p^a from both the action and group size.
                    old = translation*pow(B, -1, order) % order
                    new_order = p**(new_A-a)
                    new = translation*pow(new_B, -1, new_order) % new_order
                    root = old*N*p**k % order
                    new_root = new*new_N*p**new_k % new_order
                    assert root*new_order == new_root*order
                    assert order//gcd(order, root) == p**u
                    shallower += new_k < k
                    equal += new_k == k
                    deeper += new_k > k
    print(f"Changing primary order: {shallower} shallower, {equal} equal, "
          f"{deeper} deeper hits, {drop} drops with trivial torsion.")


def loops():
    counts = covered = 0
    for base in 2, 3, 6, 10, 12:
        # U,V have two digits. Fix three lower loops, then vary later positions.
        L = base**2
        for U, V in [(1, L-2), (0, L-1), (L-1, base), (base, 1)]:
            C = base*(V-U)
            low = 1+base*(V+L*U+L**2*V)
            for D in range(2, 65):
                if gcd(D, base) > 1:
                    continue
                period = 1
                while pow(L, period, D) != 1:
                    period += 1
                # Keep the baseline high digit 1 and W=1. Change some of D
                # equally spaced loops. Compute whole words at finite precision.
                k = 3+D*period
                modulus = D*base**7
                start = low + base*pow(L, k, modulus)
                start += base*U*sum(pow(L, j, modulus) for j in range(3, k))
                residues = set()
                current = start
                for i in range(D):
                    assert (current-low) % base**7 == 0
                    residues.add(current % D)
                    current += C*pow(L, 3+i*period, modulus)
                assert residues == {t for t in range(D) if (t-start) % gcd(C, D) == 0}
                covered += len(residues)
                counts += 1
    print(f"Word loops in bases 2, 3, 6, 10, 12: {counts} congruence tests, "
          f"{covered} residues with the low digits fixed.")


if __name__ == "__main__":
    transfer()
    loops()
