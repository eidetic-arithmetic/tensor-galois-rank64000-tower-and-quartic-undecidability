"""Explicit quintic trace tensors and field isomorphisms in degrees 10 and 25.

See Tensor-Filters §3. Coefficients are always constant term first.
The map sends the first field generator to a polynomial in the second.
"""
import json
from pathlib import Path
from math import comb
from sympy import Matrix, Rational, eye, zeros, kronecker_product as kron

F = [-2,0,0,0,0,1]
G = [-3,5,0,-5,0,1]
L = [4,0,0,0,0,-6,0,0,0,0,1]


def companion(poly):
    d = len(poly)-1
    t = zeros(d)
    t[1:,0:d-1] = eye(d-1)
    t[:,d-1] = -Matrix(poly[:-1])
    return t


def cube(poly):
    Y = companion(poly)
    traces = [int((Y**i).trace()) for i in range(13)]
    return [[[traces[i+j+k] for k in range(5)] for j in range(5)] for i in range(5)]


def encode(Z,D):
    """Use powers of Z in the certificate field. D acts on E tensor F2."""
    d = Z.rows
    v = eye(d)[:,0]
    basis = []
    for j in range(d):
        basis.append(v)
        v = Z*v
    inv = Matrix.hstack(*basis).inv()
    poly = list(-inv*v)+[1]
    col = eye(5*d)[:,0]
    change = [[None]*5 for _ in range(5)]
    for j in range(5):
        for i in range(5):
            change[i][j] = list(map(str,inv*col[i::5,:]))
        col = D*col
    assert col==2*eye(5*d)[:,0]
    return dict(degree=d,polynomial=list(map(str,poly)),changes=[change]*3)


def witness10():
    z,y = companion(L),companion(G)
    b = 3*eye(10)-z**5/2
    inv = (y**4-3*y**2+eye(5)).inv()
    D = kron(z*b,inv)+kron(z,(y**3-2*y)*inv)
    return encode(z,D)


def witness25():
    X,Y = companion(F),companion(G)
    # With t+t^-1=y, C_i=t^i+t^-i and C_5=3.
    C = [2*eye(5),Y]
    for _ in range(2,10):
        C.append(Y*C[-1]-C[-2])
    assert C[5]==3*eye(5)

    def pair(i):
        # Sum of zeta^j+zeta^-j as a+b*sqrt(5) on the two conjugate roots.
        j = i%5
        return [(2,0),(-Rational(1,2),Rational(1,2)),
                (-Rational(1,2),-Rational(1,2))][min(j,5-j)]

    def moment(r):
        value = zeros(5)
        for h in range((r+1)//2):
            i = r-2*h
            a,b = pair(1+i)
            c,d = pair(2*(i-1))
            value += comb(r,h)*((1+a+c)*C[i]+(b+d)*(C[5+i]-C[5-i]))
        return value

    gram = Matrix(5,5,lambda i,j:(Y**(i+j)).trace())
    gram_inv = gram.inv()
    rhs = [moment(i) for i in range(5)]
    D = zeros(125)
    for j in range(5):
        coefficient = sum((gram_inv[j,r]*rhs[r] for r in range(5)),zeros(5))
        D += kron(kron(X,coefficient),Y**j)
    return encode(kron(X,Y),D)


def generate():
    return (dict(left=cube(F),right=cube(G)),
            dict(minima=[10,25],witnesses=[witness10(),witness25()]))


if __name__ == "__main__":
    cubes,proof = generate()
    for data,name in [(cubes,"quintic-fields"),(proof,"quintic-fields-certificate")]:
        Path(name+".json").write_text(json.dumps(data,separators=(',',':'))+'\n')
    for w in proof["witnesses"]:
        print("field",w["degree"],w["polynomial"])
