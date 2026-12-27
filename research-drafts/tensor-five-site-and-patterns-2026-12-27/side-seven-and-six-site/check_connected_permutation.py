"""Check the doubled planes, the determinant and both arrows over a split basis."""

from itertools import permutations
from collections import defaultdict
from math import prod

from check_permutation_groups import K, E, F, one, colors, sigma, theta, tuples

zero = K.zero
half = one/K.convert(2)


def mul(a, b):
    r = defaultdict(lambda: zero)
    for (i, j), x in a.items():
        for (h, k), y in b.items():
            if h == j:
                r[i,k] += x*y
    return {p: val for p, val in r.items() if val}


def scale(a, x):
    return {p: x*val for p, val in a.items()}


def det(coeff):
    r = defaultdict(lambda: zero)
    for perm in permutations(range(8)):
        terms = [coeff.get((j,i)) for i,j in enumerate(perm)]
        if not all(terms):
            continue
        deg = tuple(sorted(t[0] for t in terms))
        sign = (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        r[deg] += sign*prod(t[1] for t in terms)
    return {indices: v for indices,v in r.items() if v}


# w_i at position i, v_i at position 4+i.
def model():
    q = []
    for i in colors:
        q.append({(4+i,theta(i)): 1+E[i]+F[i],
                  (4+i,theta(sigma(i))): 1+F[i],
                  (i,4+sigma(i)): one})
    coeff = {(i,i): (0,one) for i in range(8)}
    for i, m in enumerate(q):
        for pos,x in m.items():
            assert pos not in coeff
            coeff[pos] = i+1,x
    assert det(coeff) == {(0,)*8: one, (0,0,0,0,1,2,3,4): 6*one,
                          (1,1,2,2,3,3,4,4): 5*one}
    traces = set()
    for i in (0,2):
        for j in (1,3):
            r = mul(mul(q[sigma(j)],q[j]), mul(q[sigma(i)],q[i]))
            traces.add(sum(x for (a,b),x in r.items() if a == b))
    assert traces == {42+2*F[0],42-2*F[0],-45+2*E[0]*F[0],-45-2*E[0]*F[0]}
    print("The determinant has coefficients 1, 6, 5. All four cross-pair traces differ.")
    return q


def planes():
    c = [(-12+7*E[i]+(2-E[i])*F[i])*half for i in colors]
    u = [(1+E[i])*half for i in colors]
    alpha = [5-E[i] for i in colors]
    G = {}
    for i in colors:
        assert alpha[i]*u[i]**2 == alpha[theta(i)]
        assert c[i]*c[sigma(i)] == alpha[i]
        j = theta(i)
        # G sends w_j+w_bar to (w_j-w_bar)/f_j and
        # (w_j-w_bar)/f_j to alpha*(w_j+w_bar).
        G[j,j] = (one/F[j]+F[j]*alpha[i])*half
        G[sigma(j),j] = (-one/F[j]+F[j]*alpha[i])*half
    assert mul(G,G) == {(i,i): alpha[theta(i)] for i in colors}
    return G,c,u,alpha


def verify():
    m = model()
    g,c,u,alpha = planes()
    n = [{} for i in colors]
    for i in colors:
        for j in (theta(i),theta(sigma(i))):
            n[sigma(i)][4+sigma(i),j] = c[i]*sum(
                m[i][4+i,l]*g[l,j] for l in (j,sigma(j)))/alpha[i]
        for j in (i,sigma(i)):
            n[sigma(i)][j,4+i] = g[j,i]/(u[i]*c[sigma(i)])
    count = 0
    for h in tuples():
        lam = [one, h[0]*h[2]/u[0]]*2
        D = {(i,j): x*lam[theta(i)] for (i,j),x in g.items()}
        D.update({(4+sigma(i),4+i): lam[i]*h[i]*c[i] for i in colors})
        for i in colors:
            assert mul(D,m[i]) == scale(mul(n[sigma(i)],D), h[i])
            assert mul(D,n[i]) == scale(mul(m[sigma(i)],D), h[i])
            count += 2
    print(f"Both directions give {count} slice identities for 27 choices of multipliers.")


if __name__ == "__main__":
    verify()
