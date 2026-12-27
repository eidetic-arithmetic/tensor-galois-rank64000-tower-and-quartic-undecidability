#!/usr/bin/env python3
"""Exact rational checks for the alternating product sparse swap."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def complex_product(z, w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def matrix_product(A, B):
    cols=tuple(zip(*B))
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in cols) for row in A)


def det(A):
    (a,b),(c,d)=A
    return a*d-b*c


def inverse(A):
    (a,b),(c,d)=A
    v=det(A)
    return ((d/v,-b/v),(-c/v,a/v))


def direct_sum(A,B):
    return tuple(tuple(r)+(0,0) for r in A)+tuple((0,0)+tuple(r) for r in B)


def negate(A):
    return tuple(tuple(-a for a in row) for row in A)


def check_reversers():
    pairing=((0,1),(-1,0))
    omega=direct_sum(pairing,pairing)
    count=0
    for t in range(-35,36):
        D=t*t-4
        if D<=0:
            # The reversal would change sign of diag(1,-D,1,-D).
            assert -D>=0
            continue
        a,c,s,b,d=next((a,c,isqrt(m*D-a*a-c*c),1,m-1)
                       for m in (1,2) for a in range(isqrt(m*D)+1)
                       for c in range(isqrt(m*D-a*a)+1)
                       if isqrt(m*D-a*a-c*c)>0 and isqrt(m*D-a*a-c*c)**2==m*D-a*a-c*c)
        assert a*a+c*c+s*s==D*(b*b+d*d)

        # In the cyclic basis e, (2M-tI)e, this is the Hermitian
        # similitude with columns (z,w), (-bar(w),bar(z)) after conjugation.
        h=tuple(tuple(F(x,s) for x in row) for row in (
            (a,-b*D,-c,-d*D),
            (b,-a,d,c),
            (c,-d*D,a,b*D),
            (d,-c,-b,-a)))
        M=((F(t,2),F(D,2)),(F(1,2),F(t,2)))
        assert det(M)==1
        assert matrix_product(tuple(zip(*h)),matrix_product(omega,h))==omega
        assert matrix_product(h,direct_sum(M,M))==matrix_product(direct_sum(inverse(M),inverse(M)),h)
        count+=1
    print(f"Symplectic reversers verified for {count} integral traces with 2 < |trace| <= 35.")


def check_indexed(length=40):
    xi=(F(3,5),F(4,5))
    eta=(F(5,13),F(12,13))
    phase=(F(8,17),F(15,17))
    xi=complex_product(xi,xi)
    eta=complex_product(eta,eta)
    phase=complex_product(phase,phase)
    p=q=phase
    rows=[]
    c,d=phase
    for _ in range(length):
        x,y=(1+p[0])/2,(1+q[0])/2
        A=((1-64*x*y,8*x),(-8*y,F(1)))
        assert 0<x<1 and 0<y<1 and det(A)==1
        rows.append((x,y,A,p,q))
        p,q=complex_product(p,xi),complex_product(q,eta)
    assert len({r[0] for r in rows})==len({r[1] for r in rows})==length
    counts=[0,0,0,0]
    for n,k in product(range(length),repeat=2):
        x,y,A,p,q=rows[n]
        u,v,B,r,s=rows[k]
        M=matrix_product(inverse(A),B)
        trace=M[0][0]+M[1][1]
        assert trace==2-64*(x-u)*(y-v)
        assert trace!=-2
        assert (trace==2)==(n==k)
        swap=n==k or abs(trace)>2
        assert swap==(not (0<(x-u)*(y-v)<F(1,16)))
        counts[0 if n==k else 1 if trace>2 else 2 if trace < -2 else 3]+=1
        for e,g in ((p[0],r[0]),(q[0],s[0])):
            for sign in (1,-1):
                condition=(sign*g-c*(2*e*e-1))**2==4*d*d*e*e*(1-e*e)
                assert condition==(sign==1 and k==2*n)
    print(f"{length**2} ordered pairs checked. Loops, upper tail, lower tail and nonedges: {counts}.")
    print(f"Both coordinates and both orientations checked on {4*length**2} doubling tests.")
    for axis in (3,4):
        for n in range(length//2):
            e=rows[n][axis][0]
            j=(rows[2*n][axis][0]-c*(2*e*e-1))/(2*d*e)
            assert j==rows[n][axis][1]
        for n,m in product(range(length//2),repeat=2):
            assert complex_product(rows[n][axis],rows[m][axis])==complex_product(phase,rows[n+m][axis])
    print(f"Both addition laws checked on {2*(length//2)**2} sums.")


def check_cut():
    h=F(1,16)
    for k in range(101):
        s=F(k,100)
        a,b=(3-s)/4,(3+s)/4
        middle=(h/a+h/b)/2
        assert 12*(F(3,4)-h/middle)==s*s
    print("Reciprocal averaging verified on 101 rational arguments including endpoints.")


if __name__=='__main__':
    check_reversers()
    check_indexed()
    check_cut()
