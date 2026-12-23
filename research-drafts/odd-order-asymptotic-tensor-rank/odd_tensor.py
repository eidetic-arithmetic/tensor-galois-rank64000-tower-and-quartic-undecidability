"""Rational checks for the comparisons in dossiers/odd-rank.md.

The geometric theorems are inputs. No sampling of tensor powers is used.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv


def critical_polynomial(x):
    return 2*x**3 + 5*x**2 - 2*x - 1


def psi(a, b, c):
    x, y, z = sorted((F(a), F(b), F(c)), reverse=True)
    if z == 0:
        return x+y
    return x+y+max((x+y)*z-x*y, 0)**2/(4*x*y*z)


def free_weight():
    """Optimal anchored cuts for a disjoint unit triangle and a heavy edge."""
    edges = [(0, 1), (0, 2), (1, 2)]
    def score(bits):
        return sum(bits[i] != bits[j] for i, j in edges)
    # The anchors lie on opposite sides and outside the triangle.
    opt = max(map(score, product([0, 1], repeat=3)))
    # -1 denotes a freely switchable vertex.
    choices = list(product([-1, 0, 1], repeat=3))
    def good(assignment):
        return all(score(bits) == opt for bits in product(
            *[([0, 1] if a == -1 else [a]) for a in assignment]))
    # Half of the degree of each free vertex equals 1.
    return opt, max(a.count(-1) for a in choices if good(a))


def bounds():
    # Tomar g0 = 1-mu^2. The positive root mu is unique by Descartes.
    lower, upper = F(59476, 100000), F(59477, 100000)
    assert critical_polynomial(lower) < 0 < critical_polynomial(upper)
    assert 1-upper**2 > F(646, 1000)
    assert 1-lower**2 < F(647, 1000)
    g = F(646, 1000)
    assert 3/(4*g) < F(117, 100)
    # Private constants in the weighted three-site proof.
    K = F(7, 60)
    assert F(69, 100)**2 / 4 >= K
    assert (1-F(72, 100)**2) / 4 >= K
    assert F(51, 100) + 1/(4*(K-F(1, 100))) < 3
    assert free_weight() == (2, 1)
    for m in (100, 128, 250, 500, 1000, 10000):
        c = F(1, m)
        rho = 4*c/(g-4*c)
        corner = (5+2*rho)*(1+rho)/4
        assert F(5, 4) < corner < F(137, 100)
        # At the projection, h <= 3/(g*m) when cost exceeds m.
        tau = (5+2*rho)*(1+6*c/g)/16
        assert F(5, 16) < tau < F(5, 16)+4*c
        assert psi(m+1, 1, 1) - (m+2) == F(1,4*(m+1))
        assert psi(c/2, 1-c/2, c/2) == 1+c*c/(16-8*c)
        yield m, str(c), str(rho), str(corner), str(tau)


if __name__ == '__main__':
    dest = Path(__file__).resolve().parent/'evidence'/'odd-tensor.tsv'
    with dest.open('w', newline='') as f:
        out = csv.writer(f, delimiter='\t', lineterminator='\n')
        out.writerow(['m','c','rho_upper','sufficient_corner_coefficient','tau_excess_times_m_upper'])
        out.writerows(bounds())
