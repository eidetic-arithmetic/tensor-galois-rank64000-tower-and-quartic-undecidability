"""The five-form test on integer sums of two squares, using only exact arithmetic."""
from itertools import product
from math import isqrt


def v3(n):
    assert n
    k = 0
    while n % 3 == 0:
        k += 1
        n //= 3
    return k


def forms(n, x, y):
    return x, y, 4*n+3*x+18*y, 4*n+18*x+3*y, 4*n+9*x+72*y


def prime_table(limit):
    sieve = bytearray(b"\1")*(limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytearray((limit-p*p)//p+1)
    return sieve


def check_primes(nmax=512, bound=2000):
    prime = prime_table(4*nmax+81*bound)
    # Verify the prime representations by actual integer sums of squares.
    reps = {x*x+y*y:(x,y) for x in range(isqrt(len(prime))+1)
            for y in range(x+1) if x*x+y*y < len(prime)}
    primes = [x for x in range(5, bound+1, 4) if prime[x]]
    successes = []
    for n in range(1, nmax+1):
        k = v3(n)
        if k % 2:
            continue
        m = n//3**k
        x, y = next((x,y) for x,y in product(primes,repeat=2)
                    if all(prime[z] for z in forms(m,x,y)))
        values = forms(m,x,y)

        assert all(z % 4 == 1 for z in values)
        for z, lifted in zip(values, forms(n,3**k*x,3**k*y)):
            a,b = reps[z]
            assert lifted == (a*3**(k//2))**2+(b*3**(k//2))**2
        successes.append((max(x,y),n,x,y))
    print(f"Explicit prime witnesses and five lifted square sums for all {len(successes)} "
          f"positive tests among 1..{nmax}. Largest chosen prime witness {max(successes)[0]}.")


def check_local():
    decisions = 0
    for k, i, j in product(range(15), range(0, 16, 2), range(0, 16, 2)):
        for units in product((1,2,4,5,7,8), repeat=3):
            n, x, y = (3**v*u for v,u in zip((k,i,j),units))
            f = forms(n,x,y)
            if k > min(i,j)+1:
                assert v3(f[2 if i <= j else 3]) == min(i,j)+1
            else:
                assert v3(f[4]) == k
            if k % 2:
                assert any(v3(z) % 2 for z in f)
            decisions += 1
    print(f"Checked the valuation alternatives on {decisions} local triples.")
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        for n in range(p):
            if p == 3 and n == 0:
                continue
            assert any(all(t % p for t in forms(n,4*u+1,4*v+1))
                       for u,v in product(range(p), repeat=2))
    print("Simultaneous nonzero residues at each prime through 31.")


if __name__ == "__main__":
    check_local()
    check_primes()
