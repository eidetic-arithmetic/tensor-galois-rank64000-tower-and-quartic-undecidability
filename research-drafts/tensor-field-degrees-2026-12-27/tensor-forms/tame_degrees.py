"""Local tensor degree monoids at prime-power gcd. See Tensor-Tame.tex.

CLI input is a list of generators, followed optionally by --residue-degrees
(the list of residue degrees of the places above p) and --cyclotomic-order
([k(mu_p):k]). The defaults describe the rational ground field.
"""
from argparse import ArgumentParser
from functools import lru_cache
from heapq import heappop, heappush
from math import gcd
import json


@lru_cache(maxsize=4096)
def factors(n):
    if n < 1:
        raise ValueError("factor a positive integer")
    out = []
    a = 2
    while a*a <= n:
        k = 0
        while not n%a:
            k += 1
            n //= a
        if k:
            out.append((a, k))
        a += 1 if a == 2 else 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(maxsize=4096)
def divisors(n):
    ds = [1]
    for l, z in factors(n):
        ds = [x*l**i for x in ds for i in range(z+1)]
    return tuple(sorted(ds))


def split(n, p):
    z = 0
    while not n%p:
        n //= p
        z += 1
    return z, n


def mult_order(q, l):
    """Multiplicative order modulo a prime l."""
    if not q%l:
        raise ValueError("residue must be nonzero")
    z = l-1
    for r, _ in factors(z):
        while z%r == 0 and pow(q, z//r, l) == 1:
            z //= r
    return z


def correction(p, w, s, f, x):
    """The factor lambda. Work modulo l, without forming Q**(p**s)."""
    value = 1
    for l, z in factors(x):
        ord_l = mult_order(pow(p, w*p**s, l), l)
        if f % ord_l == 0 and x % ord_l:
            value *= l**max(0, z-split(f, l)[0])
    return value


def costs(p, w, n, s, f, cap=None):
    """One transitive list in the actual degrees, optionally cut off at cap."""
    if n <= 0 or p < 2 or w <= 0 or f <= 0:
        raise ValueError("invalid transitive part")
    a, m = split(n, p)
    if not (0 <= s <= a and m%f == 0):
        raise ValueError("s and f do not fit the part")
    out = []
    for x in divisors(m):
        exponent = s+(a-s)*(m//x)
        if cap is not None and exponent >= cap.bit_length():
            continue
        cost = x*correction(p, w, s, f, x)*p**exponent
        if cap is None or cost <= cap:
            out.append(cost)
    return tuple(sorted(set(out)))


def selections(p, n):
    a, m = split(n, p)
    for s in range(a+1):
        for f in divisors(m):
            yield s, f


class Monoid:
    """Exact membership via least representatives after dividing by the gcd."""
    def __init__(self, generators):
        self.gens = tuple(sorted(set(generators)))
        if not self.gens or self.gens[0] <= 0:
            raise ValueError("expected positive generators")
        self.g = gcd(*self.gens)
        normal = [x//self.g for x in self.gens]
        self.mod = m = normal[0]
        d = [None]*m
        d[0] = 0
        heap = [(0, 0)]
        while heap:
            n, i = heappop(heap)
            if n != d[i]:
                continue
            for t in normal[1:]:
                j = (i+t)%m
                if d[j] is None or d[j] > n+t:
                    d[j] = n+t
                    heappush(heap, (d[j], j))
        self.first = d
        self.last = (max(d)-m)*self.g

    def __contains__(self, n):
        return n >= 0 and n%self.g == 0 and n//self.g >= self.first[(n//self.g)%self.mod]

    def minimal(self):
        used = []
        for n in self.gens:
            if not any(n-t in self for t in used):
                used.append(n)
        return tuple(used)


def away(N, p, A, order):
    if order < 1 or (p-1)%order:
        raise ValueError("cyclotomic order must divide p-1")
    result = {}
    for o in divisors(order)[1:]:
        for u in range(A, -1, -1):
            # a o + b p**u = x requires the least nonnegative b modulo o.
            step = p**u
            inv = pow(step, -1, o)
            if all(x//N.g >= step*((x//N.g)*inv % o) for x in N.gens):
                result[o] = u
                break
    return result


def powers_allowed(n, filters, p):
    return all(n >= p**u*((n*pow(p**u, -1, o)) % o) for o, u in filters.items())


def parameters(generators, residues, order):
    N = Monoid(generators)
    if not residues or any(w <= 0 for w in residues):
        raise ValueError("expected positive residue degrees above p")
    fac = factors(N.g)
    if len(fac) != 1:
        raise ValueError("expected gcd a positive power of a single prime")
    (p, A), = fac
    t = away(N, p, A, p-1 if order is None else order)
    return N, p, A, t


def extend(mask, x, cap):
    """Adjoin a generator to a bit set of sums capped by cap (inclusive)."""
    bound = (1 << (cap+1))-1
    while x <= cap:
        mask |= (mask << x) & bound
        x *= 2
    return mask


def closure(steps, cap):
    mask = 1
    for x in steps:
        if x <= 0:
            raise ValueError("positive steps required")
        if x <= cap and not (mask >> x) & 1:
            mask = extend(mask, x, cap)
    return mask


def minimal_add(bag, mask, proof):
    """Keep only inclusion-minimal masks, each with one certificate."""
    if any((old & mask) == old for old in bag):
        return
    for old in tuple(bag):
        if (old & mask) == mask:
            del bag[old]
    bag[mask] = proof


def local_choices(p, w, generators, cap):
    """Pareto-minimal local profiles, with partitions. One bit per multiple of p."""
    small = [n//p for n in generators if n//p <= cap]
    big = [[(n, 0, 1)] for n in generators if n//p > cap]

    @lru_cache(maxsize=65536)
    def combine(left, right):
        mask = left
        todo = right & ~mask
        while todo:
            x = (todo & -todo).bit_length()-1
            mask = extend(mask, x, cap)
            todo = right & ~mask
        return mask

    def join(first, second):
        result = {}
        for left, witness in first.items():
            for right, extra in second.items():
                minimal_add(result, combine(left, right), witness+extra)
        return result

    # A part prime to p would allow every size. A single transitive part
    # always does at least as well. Every remaining cost is a multiple of p.
    partitions = [{1: []}]
    for i in range(1, max(small, default=0)+1):
        bag = {}
        n = p*i
        for s, f in selections(p, n):
            steps = [t//p for t in costs(p, w, n, s, f, p*cap)]
            minimal_add(bag, closure(steps, cap), [(n, s, f)])
        for j in range(1, i//2+1):
            for mask, cert in join(partitions[j], partitions[i-j]).items():
                minimal_add(bag, mask, cert)
        partitions.append(bag)
    profiles = {1: []}
    for i in small:
        profiles = join(profiles, {m: [part] for m, part in partitions[i].items()})
    combine.cache_clear()
    return {mask:proof+big for mask, proof in profiles.items()}


def decide(generators, residues=(1,), order=None, *, fast=True):
    """Return a finite certificate, or None if no prescription can work."""
    N, p, A, filters = parameters(generators, residues, order)
    gens = N.minimal()
    result = {"p":p, "A":A, "generators":list(gens), "away":filters,
              "residue_degrees":list(residues)}
    if fast and A == 1 and len(residues) == 1 and not any(filters.values()):
        w, = residues
        profile = []
        for n in gens:
            ok = next(((n, s, f) for s, f in selections(p, n)
                       if all(t in N for t in costs(p, w, n, s, f, max(N.last, 0)))), None)
            if ok is None:
                return None
            profile.append([ok])
        return dict(result, profiles=[profile])
    bad = [d//p for d in range(N.g, N.last+1, N.g)
           if d not in N and powers_allowed(d//N.g, filters, p)]
    cap = max(bad, default=0)
    start = sum(1 << i for i in bad)
    states = {start:[]}
    for w in residues:
        profiles = local_choices(p, w, gens, cap)
        after = {}
        for remain, cert in states.items():
            for mask, profile in profiles.items():
                minimal_add(after, remain & mask, cert+[profile])
        states = after
    return dict(result, profiles=states[0]) if 0 in states else None


def verify(cert, generators, residues=(1,), order=None):
    """Replay a positive certificate, including the complete gap test."""
    N, p, A, filters = parameters(generators, residues, order)
    assert (cert["p"], cert["A"]) == (p, A)
    assert cert["generators"] == list(N.minimal())
    assert {int(o):u for o, u in cert["away"].items()} == filters
    assert list(residues) == cert["residue_degrees"]
    assert len(residues) == len(cert["profiles"])
    profiles = []
    for w, parts in zip(residues, cert["profiles"]):
        assert [sum(n for n, _, _ in part) for part in parts] == cert["generators"]
        steps = {price for part in parts for n, s, f in part
                 for price in costs(p, w, n, s, f, max(N.last, 0))}
        if all(t in N for t in steps):
            profiles.append(None)
        elif steps:
            profiles.append(Monoid(steps))
    if None not in profiles:
        assert len(profiles) == len(residues)
        for d in range(N.g, N.last+1, N.g):
            if d not in N and powers_allowed(d//N.g, filters, p):
                assert any(d not in local for local in profiles)
    return True


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("generators", nargs="+", type=int)
    ap.add_argument("--residue-degrees", default="1", help="comma-separated list")
    ap.add_argument("--cyclotomic-order", type=int)
    ap.add_argument("--general", action="store_true", help="skip the one-place shortcut")
    args = ap.parse_args()
    inputs = (args.generators, tuple(map(int, args.residue_degrees.split(","))),
              args.cyclotomic_order)
    cert = decide(*inputs, fast=not args.general)
    if cert is not None:
        verify(cert, *inputs)
    print(json.dumps({"realizable":cert is not None, "certificate":cert}, indent=2))


if __name__ == "__main__":
    main()
