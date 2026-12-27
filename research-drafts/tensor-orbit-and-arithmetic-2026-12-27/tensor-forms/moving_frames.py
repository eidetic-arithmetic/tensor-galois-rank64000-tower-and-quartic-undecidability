"""Exact monomial entries for Tensor-Frames, Python 3.11+ standard library.

Each table entry is [i,j,k,c] for c times basis k in basis i times basis j.
Each matrix entry [i,j,q,c] is c*t^q at row i, column j. Indices start at 0.
"""
import argparse
import json
from math import comb
from pathlib import Path
from exact_stabilizer import table, cube


class Translation:
    def __init__(self,d):
        if type(d) != int or d < 1:
            raise ValueError("d must be a positive integer")
        self.d = d
        self.blocks = [(5,2),(7,d),(7+d,d+2)]
        self.names = ["h","a","b","J","y"]
        self.weights = [0,0,0,1,1]
        for t,(base,n) in zip("XVZ",self.blocks):
            assert base == len(self.names)
            self.names.extend(f"{t}{i}" for i in range(n))
            self.weights.extend(range(1,n+1))
        self.m = len(self.names)
        self.N = 4*self.m+5
        self.marked = range(4,self.m)
        self.radius = d+2

    def law(self,t):
        terms = [(0,0,0,1),(1,1,1,1),(2,2,2,1),(4,4,6,1)]
        terms.extend((0,i,i,i+1) for i in range(1,self.m))

        def term(i,j,k,c):
            terms.extend([(i,j,k,c),(j,i,k,c)])
        term(2,4,3,1)
        term(2,5,3,1)
        for i in range(self.d):
            for j in range(2):
                term(5+j,7+i,7+self.d+i+j+1,1)
        if t:
            for i in self.marked:
                term(1,i,1,t**self.weights[i])
        return table(self.names,terms)

    def direction(self):
        # t coefficient of the translated law, computed directly.
        v = [(4,4,5,1)]
        def term(i,j,k,c):
            v.extend([(i,j,k,c),(j,i,k,c)])
        term(1,4,1,1)
        term(2,6,3,-1)
        for base,n in self.blocks:
            term(1,base,1,1)
            v.extend((0,base+i,base+i-1,i) for i in range(1,n))
        for i in range(self.d):
            for j in range(2):
                term(5+j,7+i,7+self.d+i+j,1)
        # In the encoded table the law outputs are dual to the B* coordinates.
        out = [(1+i,1+j,2*self.m+3+self.m+k,c) for i,j,k,c in v]
        return sorted(map(list,out))

    def change(self):
        g, inv = [], []
        for i in range(5):
            g.append((i,i,-self.weights[i],1))
            inv.append((i,i,self.weights[i],1))
        for base,n in self.blocks:
            for j in range(n):
                for i in range(j+1):
                    g.append((base+i,base+j,-i-1,comb(j,i)))
                    inv.append((base+i,base+j,j+1,comb(j,i)*(-1)**(j-i)))
        return g,inv

    def lift(self,g,inv):
        n = self.m
        v = [(j,j,0,1) for j in (0,2*n+1,2*n+2,4*n+3,4*n+4)]
        for b in (1,3*n+3):
            v.extend((b+i,b+j,q,c) for i,j,q,c in g)
        for b in (n+1,2*n+3):
            v.extend((b+j,b+i,q,c) for i,j,q,c in inv)
        return sorted([i,j,q+self.radius,c] for i,j,q,c in v)

    def certificate(self):
        g,inv = self.change()
        src = cube(self.law(1))
        return dict(d=self.d, side=self.N, section_slope=self.radius,
                    whole_slope=1, leading_order=3*self.radius,
                    basis=src["basis"], source=src["entries"],
                    target=cube(self.law(0))["entries"],
                    direction=self.direction(), inputs=self.lift(inv,g),
                    output=self.lift(g,inv))


def interpolate(j):
    """Pairs of nonzero sample parameter and integer coefficient."""
    if j < 1:
        raise ValueError("use a positive power")
    return [[i, (-1)**(i-1)*comb(j+1,i)] for i in range(1,j+2)]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("d",type=int)
    cli.add_argument("--write",type=Path)
    cli.add_argument("--power",type=int,default=4)
    opt = cli.parse_args()
    T = Translation(opt.d)
    print("side", T.N, "leading order", 3*T.radius,
          "section slope", T.radius, "whole orbit slope", 1)
    print("Parameters and coefficients for power",opt.power,interpolate(opt.power))
    if opt.write:
        opt.write.write_text(json.dumps(T.certificate(),separators=(",",":"))+"\n")
