"""Rational pairs of side 33 and 81 with polynomial field witnesses.

Matrices act on columns. An entry [i,j,d,c] means t^d times the
number-field coefficient vector c at row i and column j, divided by
the common denominator specified with the pair.
"""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json

from exact_stabilizer import cube, table


def laws33(active):
    # h, a, u, u^2, u^3, x_+ + x_-, sqrt(2)(x_+ - x_-).
    entries = [(0,0,0,1)]+[(0,i,i,i+1) for i in range(1,5)]
    entries += [(0,5,6,1),(0,6,5,2),(1,1,1,1),(2,2,3,1),
                (5,5,4,2),(6,6,4,-4)]
    for i,j,k,c in [(2,3,4,1),(1,2,1,active),(1,5,1,2*active)]:
        entries += [(i,j,k,c),(j,i,k,c)]
    return table(["h","a","u","p","v","x","z"],entries)


def laws81(active):
    # h,a,u,u^2,u^4,u^6,u^7 then X_kl with k+3l, Y_k and Z_k.
    entries = [(0,0,0,1)]+[(0,i,i,i+1) for i in range(1,7)]
    def term(i,j,k,c):
        entries.append((i,j,k,c))
        if i!=j:
            entries.append((j,i,k,c))
    term(1,1,1,1)
    term(2,2,3,1)
    term(3,3,4,1)
    term(3,4,5,1)
    term(2,5,6,1)
    term(1,2,1,active)
    term(1,7,1,6*active)
    for k in range(3):
        for base in (7,10,13,16):
            entries.append((0,base+k,base+(k+1)%3,2**((k+1)//3)))
        entries += [(0,7+k,10+k,1),(0,10+k,7+k,-3),
                    (0,13+k,13+k,8),(0,16+k,16+k,9)]
        for j in range(k,3):
            i,c = (k+j)%3,2**((k+j)//3)
            term(7+k,7+j,13+i,2*c)
            term(10+k,10+j,13+i,6*c)
            term(13+k,13+j,16+i,(2 if j==k else -1)*c)
        for j in range(3):
            if (k+j)%3==0:
                term(13+k,16+j,6,3*2**((k+j)//3))
    names = ["h","a","u","p","v","r","s"]
    names += [f"X{k}{l}" for l in range(2) for k in range(3)]
    names += [f"{letter}{k}" for letter in "YZ" for k in range(3)]
    return table(names,entries)

def witnesses(side,q):
    """q is the order of the remaining Galois subgroup."""
    n = (side-5)//4
    den = 4 if side==33 else 36
    degree = 2 if side==33 else 6
    R = (3 if side==33 else 7)*q
    coeff = defaultdict(lambda:[0]*degree)

    def monomial(i,j,w,c,d=0,l=0):
        c = Fraction(c)*den
        if side==33:
            a,k = divmod(d,2)
            c *= Fraction(2)**a
        else:
            a,k = divmod(d,3)
            b,h = divmod(l,2)
            k += 3*h
            c *= Fraction(2)**a*Fraction(-3)**b
        assert c.denominator==1
        coeff[i,j,w][k] += int(c)

    def block(start,size,old,new,kind):
        # Add (t^-new - t^-old) times the indicated projector to t^-old I.
        for j in range(size):
            monomial(start+j,start+j,old,1)
            if new==old:
                continue
            for i in range(size):
                for sign,w in [(1,new),(-1,old)]:
                    if kind=="sqrt":
                        monomial(start+i,start+j,w,Fraction(sign,2),j-i)
                    if kind=="real" and j//3==i//3:
                        monomial(start+i,start+j,w,Fraction(sign,3),j%3-i%3)
                    if kind=="sign" and j%3==i%3:
                        monomial(start+i,start+j,w,Fraction(sign,2),0,j//3-i//3)
                    if kind=="both":
                        monomial(start+i,start+j,w,Fraction(sign,6),j%3-i%3,j//3-i//3)

    if side==33:
        assert q in (1,2)
        for i,t in enumerate((0,0,1,2,3)):
            monomial(i,i,t*q,1)
        if q==1:
            block(5,2,1,2,"sqrt")
        else:
            block(5,2,3,3,"sqrt")
    else:
        assert q in (1,2,3,6)
        for i,t in enumerate((0,0,1,2,4,6,7)):
            monomial(i,i,t*q,1)
        # Previous and distinguished weights on X and Y. Z is complementary.
        old,new,kind,y0,y1 = {
            1:(1,2,"both",2,3),
            2:(1,5,"real",2,10),
            3:(1,6,"sign",7,7),
            6:(7,7,"real",14,14)}[q]
        block(7,6,old,new,kind)
        block(13,3,y0,y1,"real")
        block(16,3,R-y0,R-y1,"real")

    def output(direction):
        out = []
        fixed = set(range(side))
        for (i,j,w),c in coeff.items():
            if not any(c):
                continue
            for b in (1,3*n+3):
                out.append([b+i,b+j,R-direction*w,c])
                fixed.discard(b+i)
            for b in (1+n,2*n+3):
                out.append([b+j,b+i,R+direction*w,c])
                fixed.discard(b+j)
        assert len(fixed)==5
        for i in fixed:
            out.append([i,i,R,[den]+[0]*(degree-1)])
        return sorted(out)
    return {"remaining_degree":q,"minimum":3*R,"denominator":den,
            "input":output(-1),"output":output(1)}

def example(side):
    if side not in (33,81):
        raise ValueError("implemented sides are 33 and 81")
    law = laws33 if side==33 else laws81
    return {
        "field":("basis [1,s] with s^2=2" if side==33 else
                 "basis [1,a,a^2,d,ad,a^2d] with a^3=2 and d^2=-3"),
        "layout":"tables [i,j,k,c] with i*j contributing c to k, starting at 0",
        "layout_maps":"[row,column,t power,coefficient vector] divided by denominator",
        "comparison":"W T(Ux,Uy) = t^minimum (T0 + higher powers of t)",
        "side":side,"source":cube(law(1)),"target":cube(law(0)),
        "maps":[witnesses(side,q) for q in ((2,1) if side==33 else (6,3,2,1))]
    }


if __name__=="__main__":
    for side in (33,81):
        obj = example(side)
        filename = Path(f"valuation-{side}.json")
        filename.write_text(json.dumps(obj,separators=(",",":"))+"\n")
        print(filename,len(obj["source"]["entries"]),"entries in the source")
        for cert in obj["maps"]:
            print("  remaining degree",cert["remaining_degree"],"minimum",cert["minimum"])
