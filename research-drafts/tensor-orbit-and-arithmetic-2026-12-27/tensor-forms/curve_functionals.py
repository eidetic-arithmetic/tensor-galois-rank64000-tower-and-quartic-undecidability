"""Three-factor coefficient extraction at level two of the Garcia-Stichtenoth tower.

The coefficient field is F_49 = F_7[w]/(w^2-3) or F_64 = F_2[w]/(w^6+w+1).
Use integer a+7b for a+bw or binary digits as polynomial coefficients.
The output decomposes [t^L](fgh) into products of three linear forms.
Only the Python standard library is required.
"""
import argparse
from itertools import combinations_with_replacement
import json
from pathlib import Path


def binary_product(a,b):
    x = 0
    for i in range(6):
        if (b >> i)&1:
            x ^= a
        a <<= 1
        if a >= 64:
            a ^= 67
    return x


class Field:
    def __init__(self,r):
        assert r in (7,8)
        self.r = r
        self.n = n = r*r
        if r == 7:
            def add(x,y):
                return (x+y)%7 + 7*((x//7+y//7)%7)
            def mul(x,y):
                b,a = divmod(x,7)
                d,c = divmod(y,7)
                return (a*c+3*b*d)%7 + 7*((b*c+a*d)%7)
        else:
            add = int.__xor__
            mul = binary_product
        self.A = [[add(x,y) for y in range(n)] for x in range(n)]
        self.M = [[mul(x,y) for y in range(n)] for x in range(n)]
        self.ng = [row.index(0) for row in self.A]
        self.iv = [None]+[row.index(1) for row in self.M[1:]]
        self.powers = [[1] for _ in range(n)]
        for x in range(n):
            assert len(set(self.M[x]))==(n if x else 1)
            for _ in range(2*n):
                self.powers[x].append(self.M[x][self.powers[x][-1]])

    def trace(self,x):
        return self.A[x][self.powers[x][self.r]]

    def addmul(self,x,a,y):
        T,A = self.M[a],self.A
        return [A[u][T[v]] for u,v in zip(x,y,strict=True)]

    def solve(self,U,V):
        """Solve U X = V for full row rank U, with zero free entries."""
        n = len(U[0])
        rows = [a+b for a,b in zip(U,V,strict=True)]
        pivots = []
        for i in range(n):
            z = len(pivots)
            p = next((l for l in range(z,len(rows)) if rows[l][i]),None)
            if p is None:
                continue
            rows[p],rows[z] = rows[z],rows[p]
            A = self.M[self.iv[rows[z][i]]]
            rows[z] = [A[v] for v in rows[z]]
            for l in range(len(rows)):
                if l!=z and rows[l][i]:
                    rows[l] = self.addmul(rows[l],self.ng[rows[l][i]],rows[z])
            pivots.append(i)
            if z+1==len(U):
                break
        assert len(pivots)==len(U)
        ans = [[0]*len(V[0]) for _ in range(n)]
        for j,row in zip(pivots,rows,strict=True):
            ans[j] = row[n:]
        return ans

    def product(self,x,y):
        out = [0]*len(x)
        for j,a in enumerate(x):
            if a:
                out[j:] = self.addmul(out[j:],a,y[:len(x)-j])
        return out

    def powers_of_jet(self,x,h):
        ans = [[1]+[0]*(len(x)-1)]
        for _ in range(h):
            ans.append(self.product(ans[-1],x))
        return ans


def transpose(U):
    return list(map(list,zip(*U,strict=True)))

class LevelTwo(Field):
    def __init__(self,r,L):
        super().__init__(r)
        self.L = L
        self.g = (r-1)**2
        self.b = L+2*self.g
        pts = []
        for x in range(self.n):
            if self.trace(x):
                f = self.M[self.powers[x][r+1]][self.iv[self.trace(x)]]
                pts.extend((x,y) for y in range(self.n) if self.trace(y)==f)
        assert len(pts)==(r-1)*r*r and len(pts)>=3*self.b+2
        self.P = pts[0]
        self.samples = pts[1:3*self.b+2]
        # x-x(P) is a local parameter. Solve S(y) = x^r/(1+x^(r-1)).
        X = self.powers_of_jet([self.P[0],1]+[0]*(L-1),3*self.b//r+r)
        den = X[r-1].copy()
        den[0] = self.A[den[0]][1]
        f = [0]*(L+1)
        for k in range(L+1):
            z = X[r][k]
            for i in range(1,k+1):
                z = self.A[z][self.ng[self.M[den[i]][f[k-i]]]]
            f[k] = self.M[z][self.iv[den[0]]]
        y = [self.P[1]]+f[1:]
        for i in range(1,L//r+1):
            y[r*i] = self.A[f[r*i]][self.ng[self.powers[y[i]][r]]]
        Y = self.powers_of_jet(y,r)
        assert self.addmul(Y[r],1,Y[1])==f
        self.X,self.Y,self.den = X,Y,den

    def basis(self,B):
        r = self.r
        terms = [(i,0) for i in range(B//r+1)]
        for j in range(1,r):
            terms.extend((i,j) for i in range((B-j)//r-r+2))
        assert len(terms)==B+1-self.g
        return terms

    def jet(self,i,j):
        if j==0:
            return self.X[i]
        return self.product(self.product(self.X[i],self.den),self.Y[j])

    def evaluate(self,x,y,i,j):
        if j==0:
            return self.powers[x][i]
        a = self.M[self.powers[x][i]][self.A[1][self.powers[x][self.r-1]]]
        return self.M[a][self.powers[y][j]]

    def certificate(self):
        L = self.L
        short,long = self.basis(self.b),self.basis(3*self.b)
        A = [[self.evaluate(x,y,i,j) for x,y in self.samples] for i,j in long]
        target = [[self.jet(i,j)[L]] for i,j in long]
        weights = self.solve(A,target)
        jets = transpose([self.jet(i,j) for i,j in short])
        unit = [[int(i==j) for i in range(L+1)] for j in range(L+1)]
        lifts = self.solve(jets,unit)
        terms = []
        for (x,y),(w,) in zip(self.samples,weights,strict=True):
            v = [0]*(L+1)
            for (i,j),u in zip(short,lifts,strict=True):
                v = self.addmul(v,self.evaluate(x,y,i,j),u)
            if w and any(v):
                terms.append([x,y,w,v])
        return dict(r=self.r, field_order=self.n, jet_length=L+1, point=list(self.P),
                    genus=self.g, pole_bound=self.b, evaluations=len(self.samples),
                    terms=terms)


def check(data):
    F = Field(data["r"])
    L = data["jet_length"]-1
    terms = data["terms"]
    checks = 0
    for a,b,c in combinations_with_replacement(range(L+1),3):
        u = 0
        for x,y,w,v in terms:
            u = F.A[u][F.M[w][F.M[v[a]][F.M[v[b]][v[c]]]]]
        assert u==int(a+b+c==L)
        checks += 1
    return checks


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r",type=int,choices=(7,8))
    parser.add_argument("--write",type=Path)
    opt = parser.parse_args()
    r = opt.r
    proof = LevelTwo(r,25 if r==7 else 43).certificate()
    checks = check(proof)
    print("field",r*r,"coefficient",proof["jet_length"]-1,
          "nonzero terms",len(proof["terms"]),"symmetric coefficients",checks)
    if opt.write:
        opt.write.write_text(json.dumps(proof,separators=(",",":"))+"\n")
