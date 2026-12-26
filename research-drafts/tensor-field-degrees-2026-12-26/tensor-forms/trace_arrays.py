"""Two rational format 32^3 trace tensors with exact splitting-degree checks.

Ordered basis of K = Q[z,w] with z^4 = -1, w^2 = w+1:
    1,z,z^2,z^3,w,wz,wz^2,wz^3.
Tensor index 8*h+i uses this i-th scalar times algebra basis element h.
The scalar model uses E00,E01,E10,E11. The quaternion model uses 1,a,b,ab.
"""
from functools import cache
from itertools import product
import json
from pathlib import Path
from sympy import Matrix, Poly, symbols

basis=tuple(tuple(int(i==j) for j in range(8)) for i in range(8))
one,z,w=basis[0],basis[1],basis[4]
zero=(0,)*8
pi=tuple(int(j in [0,1,6]) for j in range(8))


@cache
def mul(x,y):
    """Multiplication in K using the two monic polynomial relations."""
    out=[0]*8
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                q=i%4+j%4
                r=i//4+j//4
                for t in ([r] if r<2 else [0,1]):
                    out[q%4+4*t]+=a*b*(-1 if q>=4 else 1)
    return tuple(out)


def field_trace(x):
    return 8*x[0]+4*x[4]


@cache
def quat(i,j):
    """Product of quaternion basis elements as (scalar, basis index)."""
    val=one
    if i&j&1:
        val=mul(val,z)
    if i&j&2:
        val=mul(val,pi)
    if i&2 and j&1:
        val=tuple(-a for a in val)
    return val,i^j


def matrix_trace(i,j,k):
    return int(i%2==j//2 and j%2==k//2 and k%2==i//2)


def quaternion_trace(i,j,k):
    x,u=quat(i,j)
    y,h=quat(u,k)
    if h:
        return zero
    return tuple(2*a for a in mul(x,y))


def tensors():
    a,b=[],[]
    traces={(i,j,k):quaternion_trace(i,j,k) for i,j,k in product(range(4),repeat=3)}
    scalars={(i,j,k):mul(mul(x,y),z0) for i,x in enumerate(basis)
             for j,y in enumerate(basis) for k,z0 in enumerate(basis)}
    for v in product(range(32),repeat=3):
        h=tuple(i//8 for i in v)
        c=scalars[tuple(i%8 for i in v)]
        a1=matrix_trace(*h)*field_trace(c)
        b1=field_trace(mul(c,traces[h]))
        if a1:
            a.append([*v,a1])
        if b1:
            b.append([*v,b1])
    return {"format":[32,32,32],"entries":"[i,j,k,value] with zero-based indices",
            "field_basis":["1","z","z^2","z^3","w","wz","wz^2","wz^3"],
            "split_basis":["E00","E01","E10","E11"],"twisted_basis":["1","a","b","ab"],
            "split":a,"twisted":b}


def verify_algebra():
    # Verify field associativity on the basis, and multiplication traces.
    for x,y,v in product(basis,repeat=3):
        assert mul(mul(x,y),v)==mul(x,mul(y,v))
    for x in basis+(pi,):
        regular=Matrix([mul(x,y) for y in basis])
        assert field_trace(x)==regular.trace()
    assert int(Matrix([mul(pi,y) for y in basis]).det())==41
    for i,j,k in product(range(4),repeat=3):
        x,r=quat(i,j)
        y,s=quat(r,k)
        u,t=quat(j,k)
        v,h=quat(i,t)
        assert s==h and mul(x,y)==mul(u,v)
    assert quat(1,1)==(z,0) and quat(2,2)==(pi,0)
    assert quat(1,2)==(one,3) and quat(2,1)==(tuple(-a for a in one),3)
    print("Two field relations, associative quaternion multiplication and norm(pi) = 41")


def verify_places():
    assert {a*a%8 for a in range(1,8,2)}=={1}
    assert {(-1)**i*5**j%8 for i,j in product(range(2),repeat=2)}=={1,3,5,7}
    roots=[(a,b) for a,b in product(range(41),repeat=2)
           if (a**4+1)%41==0 and (b*b-b-1)%41==0]
    assert len(roots)==8
    bad=[(a,b) for a,b in roots if (1+a+b*a*a)%41==0]
    assert len(bad)==1 and pow(bad[0][0],20,41)==40
    x=symbols('x')
    quartic=x**4+2*x+2
    sextic=x**6-3*x**4+7*x**2+3
    assert ((x*x-1)**3+4*(x*x-1)+8-sextic).expand()==0
    assert Poly(x**3+x+1,x,modulus=2).is_irreducible
    X=Poly(x,x,modulus=41)
    for polynomial in [quartic,sextic]:
        f=Poly(polynomial,x,modulus=41)
        r=X
        for j in range(1,f.degree()+1):
            r=r**41%f
            if j<=f.degree()//2:
                assert f.gcd(r-X).degree()==0
        assert r==X
    print("Eight primes above 41, one obstruction at (z,w) =",bad[0])
    print("Both witness polynomials irreducible mod 41, cubic unramified at 2")


def verify_tensor(rows,unit,name):
    values={(i,j,k):v for i,j,k,v in rows}
    assert len(values)==len(rows)
    assert all(values[j,k,i]==v for (i,j,k),v in values.items())
    pair=Matrix(32,32,lambda i,j:sum(values.get((i,j,k),0) for k in unit))
    assert pair.rank()==32
    print(name,len(rows),"nonzero entries, cyclic, all singleton ranks 32")


def main():
    verify_algebra()
    verify_places()
    data=tensors()
    verify_tensor(data["split"],[0,24],"Matrix trace")
    verify_tensor(data["twisted"],[0],"Quaternion trace")
    return json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'


if __name__=='__main__':
    import sys
    result=main()
    path=Path(__file__).with_name("degree-arrays.json")
    if sys.argv[1:]==['--write']:
        path.write_text(result)
    else:
        assert path.read_text()==result
