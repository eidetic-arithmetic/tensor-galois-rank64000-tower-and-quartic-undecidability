"""Zero-one arrays and exact polynomial degenerations in Tensor-Order.

A sparse entry [i,j,k,c] means x_i x_j has coefficient c at x_k.
Changes U,V,W are diagonal with entries t to the stored exponents.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
from math import gcd
from exact_stabilizer import cube, table


def build(tree, slot, outputs):
    weights = [1]+sorted(tree)
    assert len(set(weights)) == len(weights) and weights[1] == 2
    at = {v:i+1 for i,v in enumerate(weights)}
    rows = [(0,0,0,1),(0,1,1,1)]
    for v in weights[1:]:
        a,b = tree[v]
        assert a+b == v and a > 0 and b > 0 and (a,b) != (slot,slot)
        rows.append((at[a],at[b],at[v],1))
        if a != b:
            rows.append((at[b],at[a],at[v],1))
    if not outputs or len(set(outputs)) != len(outputs):
        raise ValueError("choose distinct output weights")
    if any(x >= 2*slot or x == slot for x in outputs):
        raise ValueError("outputs must be different from the slot and below twice its weight")
    names = ["h"]+["x"+str(i) for i in range(1,len(at)+1)]
    zero = table(names,rows)
    extra = [(at[slot],at[slot],at[v],1) for v in outputs]
    source = table(names,rows+extra)
    degrees = [2*slot-v for v in outputs]
    R = max(weights)
    g = [0]+[-v for v in weights]
    V = g+[-v for v in g]+[0]
    L = V+[0]
    H = [0]+L+[-v for v in L]
    input_exponents = [R-v for v in H]
    return {
        "layout":"entries [input,input,output,coefficient] with indices from zero",
        "maps":"diagonal monomials, identical input maps U,V. W M(Ux,Vy) divided by t^order",
        "weights":weights,"degrees":degrees,"gcd":gcd(*degrees),
        "order":3*R,"error_degree":max(degrees),"side":len(H),
        "source":cube(source),"target":cube(zero),
        "input_exponents":input_exponents,"output_exponents":[R+v for v in H],
    }


def chain(n,cusp=True):
    if n < 3:
        raise ValueError("n must be at least three")
    return build({2**j:(2**(j-1),)*2 for j in range(1,n)},
                 2**(n-1),[1,2] if cusp else [1])


def curve(degrees):
    """An arbitrary list of positive exponents via shared binary addition chains."""
    if not degrees or min(degrees) <= 0:
        raise ValueError("enter positive degrees")
    slot = max(degrees)+1
    outputs = [2*slot-v for v in sorted(set(degrees))]
    tree = {}
    for end in [slot]+outputs:
        u = 1
        for bit in bin(end)[3:]:
            tree[2*u] = (u,u)
            u *= 2
            if bit == "1":
                tree[u+1] = (u,1)
                u += 1
        assert u == end
    return build(tree,slot,outputs)


def check_maps(data):
    """Group every transformed coefficient by exponent, including the error."""
    X,Y = data["input_exponents"],data["output_exponents"]
    n = data["side"]
    assert len(X)==len(Y)==n and min(X+Y)>=0
    assert all(type(v) is int for v in X+Y)
    layers = {}
    for i,j,k,c in data["source"]["entries"]:
        e = X[i]+X[j]+Y[k]-data["order"]
        assert e>=0 and c == 1
        layers.setdefault(e,[]).append([i,j,k,c])
    assert layers.pop(0)==data["target"]["entries"]
    assert sorted(layers)==sorted(data["degrees"])
    assert all(len(v)==1 for v in layers.values())
    assert max(layers)==data["error_degree"]
    return layers


def main():
    p = ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--chain",type=int,help="number of successive vectors in the squaring chain")
    g.add_argument("--degrees",nargs="+",type=int,help="desired exponents of a monomial curve")
    p.add_argument("--smooth",action="store_true",help="single-term closing square for a chain")
    p.add_argument("--save",type=Path,help="write the data to JSON")
    args = p.parse_args()
    if args.smooth and args.degrees:
        p.error("--smooth requires --chain")
    result = chain(args.chain,not args.smooth) if args.chain is not None else curve(args.degrees)
    check_maps(result)
    for key in ("side","degrees","gcd","order","error_degree"):
        print(key,result[key])
    if args.save:
        args.save.write_text(json.dumps(result,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
