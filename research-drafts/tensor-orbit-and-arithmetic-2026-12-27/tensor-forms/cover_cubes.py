"""Covering decomposition of subset convolution in any characteristic."""
from fractions import Fraction as Q
from math import comb

from subset_cubes import interpolate


def cost(j,b):
    if not 0<j or not (j+1)//2<=b<=j:
        raise ValueError("Use ceiling(j/2) <= b <= j")
    top = sum(comb(j,s) for s in range(b+1,j+1))
    return ((1<<j)-top)*(3*b-j+1) + top*(3*j+1)


def nodes(j,b,units=None):
    """Return (small,large) lists of (weight,node), excluding the exterior sign."""
    if not 0<j or not (j+1)//2<=b<=j:
        raise ValueError("Use ceiling(j/2) <= b <= j")
    if units is None:
        units = [Q(x) for x in range(1,3*j+2)]
    if len(units)!=3*j+1 or not all(units):
        raise ValueError("Supply 3j+1 distinct nonzero field elements")
    d = 3*b-j
    small = [(c[0]/z**j,z) for z,c in interpolate(d,units[:d+1])]
    low = [sum(w*z**i for w,z in small) for i in range(3*b+1)]
    assert low[j]==1 and not any(low[j+1:])
    large = [(sum(x*y for x,y in zip(low,c)),z)
             for z,c in interpolate(3*j,units)]
    return small,large


def cubes(j,b,units=None):
    small,large = nodes(j,b,units)
    for mask in range(1<<j):
        size = mask.bit_count()
        for w,z in (small if size<=b else large):
            if w:
                yield (-1)**(j-size)*w,[z**i.bit_count() if i&mask==i else 0
                                        for i in range(1<<j)]


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("power",type=int)
    p.add_argument("threshold",type=int)
    a = p.parse_args()
    print(cost(a.power,a.threshold),"cube slots")
