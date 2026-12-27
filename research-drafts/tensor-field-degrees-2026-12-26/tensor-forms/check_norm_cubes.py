"""Replay the maps in norm-maps.json on all entries, with exact arithmetic."""
from functools import lru_cache
from itertools import permutations, product
from math import prod
from pathlib import Path
import json
from sympy import Matrix, Poly, symbols
import norm_cubes as c

x = symbols('x')
directory=Path(__file__).parent


def check_data():
    for name, data in c.package().items():
        assert (directory/name).read_text()==json.dumps(
            data,separators=(',',':'),sort_keys=True)+'\n'
    # Check the primitive generator and the connectedness mark independently.
    j = c.zero+c.w
    powers=[c.one+c.zero]
    for _ in range(15):
        powers.append(c.lmul(j,powers[-1]))
    assert Matrix(powers).rank()==16
    residues=[(z+w*z+z*z)%41 for z,w in product(range(41),repeat=2)
              if not (z**4+1)%41 and not (w*w-w-1)%41]
    assert len(set(residues))==8
    def signature(a,b,e):
        return {(a-e)*(b-d)*pow((a-d)*(b-e),-1,41)%41
                for d in residues if d not in (a,b,e)}
    canonical=signature(*residues[:3])
    maps=[s for s in permutations(residues,3) if signature(*s)==canonical]
    assert maps==[tuple(residues[:3])]
    print("Primitive-generator rank 16. Rigid eight-point set mod 41:",residues)
    print("Cross-ratio test: exactly one of 336 ordered triples survives.")
    # The alternating part is intrinsic, both symmetric parts are nonsingular.
    for a in (c.one,c.pi):
        vals={(i,j):v for i,j,k,v in c.spin(a) if i*j and k==0}
        B=Matrix(16,16,lambda i,j:vals.get((i+1,j+1),0))
        assert B.rank()==(B+B.T).rank()==16
        op=(B+B.T).inv()*(B-B.T)
        assert op == -Matrix([c.lmul(j,y) for y in c.L_basis]).T
    print("Direct quotient of alternating and symmetric readings recovered -wJ twice.")


def arithmetic(f):
    d=len(f)-1

    @lru_cache(maxsize=100000)
    def times(u,v):
        ans=[0]*(2*d-1)
        for i,a in enumerate(u):
            if a:
                for j,b in enumerate(v):
                    if b:
                        ans[i+j]+=a*b
        for i in range(2*d-2,d-1,-1):
            if ans[i]:
                for j in range(d):
                    ans[i-d+j]-=f[j]*ans[i]
        return tuple(ans[:d])

    def linear(rows,axis,M,transpose=False):
        n=len(M[0])
        maps=[[] for _ in range(n)]
        for i,j in product(range(n),repeat=2):
            p=tuple(A[i][j] for A in M)
            if any(p):
                src,dst=(j,i) if transpose else (i,j)
                maps[src].append((dst,p))
        answer={}
        for key,value in rows.items():
            for dest,u in maps[key[axis]]:
                out=key[:axis]+(dest,)+key[axis+1:]
                coeff=times(value,u)
                answer[out]=c.add(answer[out],coeff) if out in answer else coeff
        return {k:v for k,v in answer.items() if any(v)}

    def nonsingular(M,prime=1009):
        # Forget the field structure. Full rank of the resulting rational map
        # follows from full rank of this integer matrix modulo a prime.
        n=len(M[0])
        size=d*n
        a=[[0]*size for _ in range(size)]
        for i,j,h in product(range(n),range(n),range(d)):
            v=times(tuple(A[i][j] for A in M),tuple(int(k==h) for k in range(d)))
            for l,t in enumerate(v):
                a[d*i+l][d*j+h]=t%prime
        for k in range(size):
            pivot=next(i for i in range(k,size) if a[i][k])
            a[pivot],a[k]=a[k],a[pivot]
            factor=pow(a[k][k],-1,prime)
            for i in range(k+1,size):
                if a[i][k]:
                    z=factor*a[i][k]%prime
                    a[i][k:]=[(u-z*v)%prime for u,v in zip(a[i][k:],a[k][k:])]
    return linear,nonsingular


def as_table(entries,d,factor=1):
    result={(i,j,k):(v*factor,)+(0,)*(d-1) for i,j,k,v in entries}
    assert len(entries)==len(result)
    return result


def verify():
    small=json.loads((directory/'norm-17.json').read_text())
    more=json.loads((directory/'norm-slices.json').read_text())
    maps=json.loads((directory/'norm-maps.json').read_text())['maps']
    assert len(maps)==2
    for (f,den,b),data in zip(c.witnesses(),maps):
        d=len(f)-1
        assert data['polynomial']==list(f) and int(data['denominator'])==den
        c.check_norm(f,den,b)
        p=sum(a*x**i for i,a in enumerate(f))
        assert Poly(p,x).is_irreducible
        if d==6:
            assert Poly(p,x,modulus=41).is_irreducible
        print("Degree",d,"norm equation and irreducibility verified.")
        linear,nonsingular=arithmetic(f)
        def read(name):
            return [[[int(x) for x in row] for row in mat] for mat in data['numerators'][name]]
        P=read('common17')
        M=read('algebra32')
        Q=c.pure(M)
        for L in (P,M,Q):
            nonsingular(L)
        print("Full ranks modulo 1009 on restriction to Q:",[d*len(N[0]) for N in (P,M,Q)])
        ans=as_table(small['one'],d)
        for i in [0,1]:
            ans=linear(ans,i,P)
        target=linear(as_table(small['pi'],d,den),2,P,True)
        assert ans==target
        print("17x17x17:",17**3,"entries agree, including all zero entries.")
        for label,U,V in [('32x32x33',M,c.extend(M,1,den)),('32x32x25',M,c.extend(Q,1,den)),
                          ('24x24x26',Q,c.extend(Q,2,den))]:
            ans=as_table(more[label]['split'],d)
            for i,A in enumerate([U,U,V]):
                ans=linear(ans,i,A)
            assert ans==as_table(more[label]['twisted'],d,den**3)
            print(label+":",prod(map(int,label.split('x'))),"entries agree.")
        ans=as_table(c.ta.tensors()['split'],d)
        for i in range(3):
            ans=linear(ans,i,M)
        assert ans==as_table(c.ta.tensors()['twisted'],d,den**3)
        print("Original 32x32x32 from Tensor-Degrees:",32**3,"entries agree.")


if __name__=='__main__':
    check_data()
    verify()
