"""Independent frame and descent tests for recover_limits.py."""
from random import Random
from itertools import product
from exact_stabilizer import recover, cube, table, equations
from recover_limits import Matrices, dense, transpose, eye


def random_frame(F,n,rng):
    while True:
        A = [[rng.randrange(F.m) for _ in range(n)] for _ in range(n)]
        try:
            F.inv(A)
        except ValueError:
            continue
        return A


def check(B,F,rng,blind=False):
    N = 4*len(B["basis"])+5
    A = cube(B)
    P,Q,R = [random_frame(F,N,rng) for _ in range(3)]
    T = F.transform(dense(A,F.m),F.inv(P),F.inv(Q),R)
    flags = None if blind else (transpose(P)[1:],transpose(Q)[1:],transpose(R)[0])
    B1,frames = F.recover(T,flags)
    # T = frames A(B1) = (P,Q,R) A(B). Compare by the exact theorem.
    rel = tuple(F.right(F.inv(a),b) for a,b in zip(frames,[P,Q,R]))
    g,_,_ = recover(*rel,F.m)
    assert equations(B,B1,(g,g,g),F.m)
    assert equations(A,cube(B1),rel,F.m)
    # One coefficient changed in normalized frames. An invertible comparison
    # in the original frames would imply a comparison in these frames.
    D = dense(A,F.m)
    D[0][0][0] = (1+F.m//next(p for p in range(2,F.m+1) if F.m%p==0))%F.m
    U = F.transform(D,F.inv(P),F.inv(Q),R)
    try:
        F.recover(U,(transpose(P)[1:],transpose(Q)[1:],transpose(R)[0]))
    except ValueError:
        return N**3
    raise AssertionError("flagged scalar-unit edit was accepted")


def main():
    rng = Random(11235813)
    entries = total = 0
    for m in (2,3,4,5,7,8,9,16,25,27,32,49,101):
        F = Matrices(m)
        for n in (1,2,3,4):
            for _ in range(2):
                B = table(range(n),[(i,j,k,rng.randrange(m)) for i,j,k in product(range(n),repeat=3)])
                entries += check(B,F,rng)
                total += 1
    print("Independent site changes with supplied flags:",total,"products,",entries,"entries.")
    print("All gave the original product up to isomorphism. All scalar-unit edits rejected.")
    N = 0
    for n,reps in ((1,6),(2,8),(3,2)):
        for _ in range(reps):
            B = table(range(n),[(i,j,k,rng.randrange(2)) for i,j,k in product(range(n),repeat=3)])
            check(B,Matrices(2),rng,True)
            N += 3*(2**(4*n+5)-1)
        print("No flags supplied over F2: side",4*n+5,"cases",reps)
    print("Nonzero input vectors and dual slices tested:",N)


if __name__ == "__main__":
    main()
