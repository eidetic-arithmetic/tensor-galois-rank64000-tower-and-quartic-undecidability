"""Recover the product in Tensor-Limits over small prime-power rings.

T[i][j] is the column of the product of input basis vectors i,j. Matrices
are row lists acting on columns. A basis passed as a flag is a list of
vectors. No divisions by nonunits or tests over an algebraic closure.
"""
from math import gcd
from exact_stabilizer import cube, table


def transpose(A):
    return [list(r) for r in zip(*A)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def dense(B, m):
    V = B["basis"]
    T = [[[0]*len(V) for _ in V] for _ in V]
    for i, j, k, c in B["entries"]:
        T[i][j][k] = (T[i][j][k]+c) % m
    return T


class Matrices:
    """Linear algebra on locally split matrices modulo a prime power."""
    def __init__(self, m):
        if m < 2:
            raise ValueError("modulus must be at least two")
        self.m = m

    def dot(self, x, y):
        return sum(a*b for a, b in zip(x, y, strict=True)) % self.m

    def act(self, A, x):
        return [self.dot(r, x) for r in A]

    def right(self, A, B):
        cols = transpose(B)
        return [[self.dot(x, y) for y in cols] for x in A]

    def add(self, x, y, factor=1):
        return [(a+factor*b) % self.m for a,b in zip(x, y, strict=True)]

    def times(self, v, k):
        return [k*x % self.m for x in v]

    def reduce(self, A, n=None):
        """Pivot only in the first n columns. Return rows and pivot indices."""
        R = [[a % self.m for a in row] for row in A]
        if n is None:
            n = len(R[0])
        pivots = []
        for col in range(n):
            j = len(pivots)
            q = next((k for k in range(j,len(R)) if gcd(R[k][col],self.m) == 1),None)
            if q is None:
                continue
            R[q],R[j] = R[j],R[q]
            R[j] = self.times(R[j],pow(R[j][col],-1,self.m))
            for k in range(len(R)):
                if j != k and R[k][col]:
                    R[k] = self.add(R[k],R[j],-R[k][col])
            pivots.append(col)
            if len(pivots) == len(R):
                break
        if any(any(row[:n]) for row in R[len(pivots):]):
            raise ValueError("non-split matrix or modulus not a prime power")
        return R,pivots

    def inv(self, A):
        n = len(A)
        R, pivots = self.reduce([a+e for a,e in zip(A,eye(n),strict=True)],n)
        if len(pivots) != n:
            raise ValueError("matrix is singular")
        return [r[n:] for r in R]

    def solve(self,A,b):
        n = len(A[0])
        R,pivots = self.reduce([r+[t] for r,t in zip(A,b,strict=True)],n)
        if any(r[n] for r in R[len(pivots):]):
            raise ValueError("inconsistent system")
        x = [0]*n
        for r,j in zip(R,pivots):
            x[j] = r[n]
        return x

    def kernel(self,A):
        R,pivots = self.reduce(A)
        answer = []
        for j,v in enumerate(eye(len(A[0]))):
            if j not in pivots:
                for r,k in zip(R,pivots):
                    v[k] = -r[j] % self.m
                answer.append(v)
        return answer

    def independent(self,vecs):
        R,pivots = self.reduce(vecs)
        return R[:len(pivots)]

    def complement(self,vecs):
        _,pivots = self.reduce(vecs)
        if len(pivots) != len(vecs):
            raise ValueError("dependent basis")
        return [v for i,v in enumerate(eye(len(vecs[0]))) if i not in pivots]

    def pair(self,T,x,y):
        rows = [self.act(transpose(t),y) for t in T]
        return self.act(transpose(rows),x)

    def transform(self,T,P,Q,W):
        """Apply (x,y) -> W T(P x,Q y), also for rectangular matrices."""
        b = [self.right(W,self.right(transpose(t),Q)) for t in T]
        # b[i][k][j] contains the kth output at (i,j) in the mixed frames.
        flat = [[a for row in lines for a in row] for lines in b]
        a = self.right(transpose(P),flat)
        n = len(Q[0])
        return [transpose([row[k:k+n] for k in range(0,len(row),n)]) for row in a]

    def normalize(self,T,flags):
        """Return full frames of the three sites and the normalized pair b,C."""
        W1,W2,s = flags
        N = len(T)
        u, = self.complement(W1)
        v, = self.complement(W2)
        frame = transpose([s]+self.complement([s]))
        proj = self.inv(frame)[1:]

        def mixed(u,v):
            a = [self.pair(T,x,v) for x in W1]
            b = [self.pair(T,u,y) for y in W2]
            l = self.right(transpose(W1),self.inv(self.right(proj,transpose(a))))
            r = self.right(transpose(W2),self.inv(self.right(proj,transpose(b))))
            return l,r

        def on_hyperplanes(l,r,section):
            P = transpose([u]+transpose(l))
            Q = transpose([v]+transpose(r))
            A = self.transform(T,P,Q,self.inv(section))
            B = [[t[0] for t in row[1:]] for row in A[1:]]
            C = [[t[1:] for t in row[1:]] for row in A[1:]]
            D = self.independent([z for row in C for z in row])
            p = [row[0][0] for row in A[1:]]
            q = [t[0] for t in A[0][1:]]
            return B,C,D,p,q,A[0][0][1:]

        l,r = mixed(u,v)
        B,C,D,p,q,h = on_hyperplanes(l,r,frame)
        eta = self.solve(self.right(D,B),self.act(D,self.add(q,p,-1)))
        diff = self.add(h,eta)
        xi = self.add(self.pair(C,diff,eta),diff,-1)
        u = self.add(u,self.act(l,xi))
        v = self.add(v,self.act(r,eta))
        if any(self.act(proj,self.pair(T,u,v))):
            raise ValueError("product of adjusted lifts misses the line")
        l,r = mixed(u,v)
        section = transpose([s]+[self.pair(T,u,y) for y in transpose(r)])
        B,C,D,p,q,_ = on_hyperplanes(l,r,section)
        if any(q):
            raise ValueError("wrong section")
        K = self.kernel(self.right(D,B))
        sym = [self.add(a,b) for a,b in zip(B,transpose(B))]
        z = self.act(transpose(K),self.solve(self.right(sym,transpose(K)),p))
        u = self.add(u,self.act(l,z))
        v = self.add(v,self.act(r,z),-1)
        l,r = mixed(u,v)
        section = transpose([self.pair(T,u,v)]+[self.pair(T,u,y) for y in transpose(r)])
        B,C,D,p,q,h = on_hyperplanes(l,r,section)
        if len(D) != (N-3)//2 or any(p+q+h):
            raise ValueError("normalization did not recover units")
        return (transpose([u]+transpose(l)),transpose([v]+transpose(r)),section),B,C,D

    def coordinates(self,b,C,D):
        """Build a normalized basis of W and read the product in its first block."""
        L = self.kernel(transpose(b))
        dual = self.kernel(b)
        pairing = lambda x,y: self.dot(x,self.act(b,y))
        ev = lambda x,y,z: pairing(self.pair(C,x,y),z)
        def combine(coeffs,basis):
            return self.act(transpose(basis),coeffs)
        def restrict(forms,basis):
            return [combine(row,basis) for row in self.kernel(forms)]

        ecoord, = self.kernel(self.right(self.right(D,b),transpose(L)))
        e = combine(ecoord,L)
        f = combine(self.solve([[pairing(x,e) for x in dual]],[1]),dual)
        V = [combine(i,L) for i in self.complement([ecoord])]
        J = lambda x,z: ev(x,e,z)
        mat = [[J(x,z) for z in V] for x in V]
        U = restrict(transpose(mat),V)
        Y = restrict(mat,V)
        if not U or len(U) != len(Y):
            raise ValueError("unexpected pairing radicals")
        w, = restrict([[J(y,x) for x in V] for y in Y]+
                      [[J(x,u) for x in V] for u in U],V)
        cross = [[J(y,x) for x in U] for y in Y]
        Y = self.right(self.inv(cross),Y)
        y0,x0 = Y[0],U[0]
        lift = lambda x: self.add(x,e,-ev(y0,x,x0))
        w = lift(w)
        U = list(map(lift,U))
        Y = list(map(lift,Y))
        j0,rho,t0 = J(w,w),ev(y0,f,x0),ev(w,w,w)
        u = j0*j0*rho*pow(t0,-1,self.m) % self.m
        t = j0*pow(u*u,-1,self.m) % self.m
        w = self.times(w,pow(u,-1,self.m))
        e = self.times(e,pow(t,-1,self.m))
        Y = [self.times(y,t) for y in Y]
        basis = U+Y+[w,e]
        dual = self.right(self.inv(self.right(self.right(dual,b),transpose(basis))),dual)
        n = len(U)
        terms = [(i,j,k,ev(x,y,z)) for i,x in enumerate(U)
                 for j,y in enumerate(U) for k,z in enumerate(Y)]
        return table(range(n),terms),basis+dual

    def recover(self,T,flags=None):
        """Return B and site frames a with T = a A(B), checking every entry."""
        n = len(T)
        if n < 9 or (n-5)%4:
            raise ValueError("side must be 4n+5 with n positive")
        if flags is None:
            if self.m != 2 or n > 17:
                raise ValueError("supply the two hyperplanes and output line")
            flags = binary_flags(T)
        frames,b,C,D = self.normalize(T,flags)
        B,basis = self.coordinates(b,C,D)
        cols = [eye(n)[0]]+[[0]+x for x in basis]
        P,Q,R = (self.right(a,transpose(cols)) for a in frames)
        self.inv(P)
        self.inv(Q)
        if self.transform(T,P,Q,self.inv(R)) != dense(cube(B),self.m):
            raise ValueError("re-encoding differs from supplied tensor")
        return B,(P,Q,R)


def binary_flags(T):
    """Obtain the three flags by exhaustive rank tests, over F2 only."""
    def rank(rows):
        pivots = {}
        for v in rows:
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
        return len(pivots)

    def pack(x):
        return sum((a%2)<<j for j,a in enumerate(x))

    def span_test(matrices,bound):
        n = len(matrices)
        good = []
        rows = [0]*len(matrices[0])
        last = 0
        for step in range(1,1<<n):
            mask = step^(step>>1)
            h = (last^mask).bit_length()-1
            rows = [a^b for a,b in zip(rows,matrices[h])]
            last = mask
            if rank(rows) <= bound and rank(good+[mask]) > len(good):
                good.append(mask)
        if len(good) != n-1:
            raise ValueError("the rank tests do not cut out a hyperplane")
        return [[(mask>>j)&1 for j in range(n)] for mask in good]

    n = len(T)
    r = (n-3)//2
    F = Matrices(2)
    left = [[pack(t) for t in row] for row in T]
    W1 = span_test(left,r+2)
    W2 = span_test(transpose(left),r+2)
    small = F.transform(T,transpose(W1),transpose(W2),eye(n))
    slices = [[pack([t[k] for t in row]) for row in small] for k in range(n)]
    dual = span_test(slices,r)
    s, = F.kernel(dual)
    return W1,W2,s


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path,help="sparse table or a JSON object containing one")
    p.add_argument("--key",help="key of the table, e.g. source in exact-13.json")
    p.add_argument("--mod",type=int,default=2,help="prime power, defaults to two")
    p.add_argument("--flags",type=Path,help="JSON with W1,W2,s as lists of basis vectors and one vector")
    p.add_argument("--frames",action="store_true",help="also print the independent frames")
    a = p.parse_args()
    source = json.loads(a.file.read_text())
    if a.key:
        source = source[a.key]
    flags = json.loads(a.flags.read_text()) if a.flags else None
    product,frames = Matrices(a.mod).recover(dense(source,a.mod),flags)
    answer = {"modulus":a.mod,"product":product,"reencoded":True}
    if a.frames:
        answer["frames"] = frames
    print(json.dumps(answer))
