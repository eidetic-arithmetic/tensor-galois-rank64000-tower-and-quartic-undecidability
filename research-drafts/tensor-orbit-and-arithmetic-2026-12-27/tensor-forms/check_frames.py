"""Exact coefficients plus tests of the pencil and determinant on finite local rings."""
from collections import Counter, defaultdict
import json
from pathlib import Path
from random import Random

from check_limits import random_frame
from exact_stabilizer import cube
from moving_frames import Translation, interpolate
from recover_limits import Matrices, eye, transpose


def replay(T):
    data = T.certificate()
    n, e = data["side"],data["leading_order"]
    left, right = defaultdict(list),defaultdict(list)
    for i,j,q,c in data["inputs"]:
        left[i].append((j,q,c))
        assert q>=0
    for i,j,q,c in data["output"]:
        right[j].append((i,q,c))
        assert q>=0
    inverse = Counter()
    for k in range(n):
        for i,q,c in right[k]:
            for j,r,b in left[k]:
                inverse[i,j,q+r] += c*b
    assert inverse == Counter({(i,i,2*T.radius):1 for i in range(n)})
    result = Counter()
    for i,j,k,a in data["source"]:
        for x,h,b in left[i]:
            for y,l,c in left[j]:
                for z,r,d in right[k]:
                    result[x,y,z,h+l+r] += a*b*c*d
    expected = Counter({(i,j,k,e):c for i,j,k,c in data["target"]})
    expected.update({(i,j,k,e+1):c for i,j,k,c in data["direction"]})
    assert result == expected
    if T.d == 4:
        assert json.loads(Path("frames-73.json").read_text()) == data
    return len(expected), len(result)


def valuation(x,p):
    if x == 0:
        raise ValueError("coefficient vanished beyond tested precision")
    n = 0
    while x%p == 0:
        n += 1
        x //= p
    return n


def local_test(T,p,rng):
    # Set t=p. Supply the projected flags and two hyperplanes from the table.
    # The two inputs and projected output have independent random bases.
    assert p > T.m+1
    F = Matrices(p**(T.radius+4))
    n = T.N-1
    I = eye(n)
    P,Q,R = [random_frame(F,n,rng) for _ in range(3)]
    terms = [(i-1,j-1,k-1,c) for i,j,k,c in cube(T.law(p))["entries"] if i*j*k]
    def slice(v,j,base=0):
        M = [F.times(row,base) for row in I]
        for a,b,k,c in terms:
            x,y = (a,b) if j==0 else (b,a)
            M[k][x] = (M[k][x]+c*v[y]) % F.m
        return F.right(R,F.right(M,(P,Q)[j]))

    def lift(a):
        return [p*rng.randrange(F.m)+int(j==a) for j in range(n)]
    w = 2*T.m
    eps = F.add(Q[w+1],Q[-1])
    y = lift(w)
    y[w+1] = -y[-1]
    u = lift(0)
    c,d = 1+p*rng.randrange(1,20),1+p*rng.randrange(1,20)
    l,r = slice(lift(-1),0,d),slice(lift(-1),1,c)
    A,B = slice(y,0),slice(u,1)
    _,cols = F.reduce(A)
    _,rows = F.reduce(transpose(A))
    assert len(cols)==len(rows)==T.m+1
    minor = lambda M: [[M[a][b] for b in cols] for a in rows]
    inv = F.inv(minor(A))
    fixed = [v+F.times(z,-1) for v,z in zip(l,r)]
    fixed += [[0]*n+eps,[0]*n+Q[w]]
    chi = d*u[0]*pow(c*y[w],-1,F.m) % F.m
    mixed = 0
    for i in T.marked:
        t = (i+1)*chi % F.m
        matrix = fixed+[F.times(v,-t)+z for v,z in zip(A,B)]
        matrix.append([0]*n+Q[i])
        sol = F.solve(matrix,[0]*(len(matrix)-1)+[1])
        assert F.act(matrix,sol) == [0]*(len(matrix)-1)+[1]
        Y = F.act(Q,sol[n:])
        assert Y[w] == (Y[w+1]+Y[-1]) % F.m == 0 and Y[i]==1
        assert Y[0]==Y[2]==0
        if Y[1]:
            assert valuation(Y[1],p)>T.weights[i]
            mixed += 1
        D = F.right(inv,minor(slice(Y,0)))
        g = sum(v[j] for j,v in enumerate(D)) % F.m
        assert valuation(g,p)==T.weights[i]
    return len(T.marked), mixed


if __name__=="__main__":
    assert __debug__
    rng = Random(20261227036)
    for d in (1,2,4,8,16,32,64):
        T = Translation(d)
        a,b = replay(T)
        print("Side",T.N,"order",3*T.radius,"section slope",T.radius,
              "coefficients before/after combining",b,a)
    for j in range(1,101):
        for r in range(j+1):
            assert sum(b*i**r for i,b in interpolate(j)) == int(r==0)
    print("Exact interpolation moment identities:",sum(j+1 for j in range(1,101)))
    tot = mix = 0
    for d in (1,2,4):
        for p in (19,23,29,31):
            k,m = local_test(Translation(d),p,rng)
            tot += k
            mix += m
    print("Pencil solves with simultaneous moving frames:",tot,
          "with nonzero extra a-component:",mix)
