"""Independent checks of PUB33 Theorem 1.5 at public commit 91d9b113.

Run: python3 -I pub33_quartic.py   (needs sympy)

(i)  For an instance of the published quartic (eq. universal-quartic, with one
     sample quadratic equation), the radial direction u lies in the Hessian
     kernel at u, and F vanishes on the whole ray.  So no such quartic is
     positive definite on its full Hessian kernel, and the class described in
     the printed Theorem 1.5(i) is empty.  The restriction to the kernel is
     positive only on transverse vectors (z, w) != 0.
(ii) On the paper's own sharpness example G (line 632), where the residual J
     vanishes and curved escape occurs, the split-input addition test of the
     printed (c) holds with C = 1, while the arbitrary-pair test fails on the
     diagonal pair e1 = e2 = (0, 0, t^2, t).
"""
import sympy as sp

t, a, s = sp.symbols('t a s', real=True)
x, y, h, z0, z1 = sp.symbols('x y h z0 z1', real=True)
w = sp.symbols('w1:6', real=True)
X = [x, y, h, z0, z1, *w]

# (i) published construction with the sample system P(z) = z1^2 - z0
N = x**2 - 2*y**2
S = z0**2 + z1**2 + sum(v**2 for v in w)
Q1 = z1**2 - z0*h                      # homogenization to degree two
F = h**4 + 2*(N - h**2)**2 + 2*(S - y*h)**2 + 2*Q1**2 + 2*h**2*(z0 - a*h)**2
u = {x: sp.sqrt(2), y: 1, h: 0, z0: 0, z1: 0, **{v: 0 for v in w}}
H = sp.hessian(F, X).subs(u)
grad = sp.Matrix([sp.diff(F, v) for v in X]).subs(u)
uvec = sp.Matrix([sp.sqrt(2), 1, 0, 0, 0, 0, 0, 0, 0, 0])
print('(i)  F(u) =', sp.simplify(F.subs(u)), '| gradient zero:', all(sp.simplify(g) == 0 for g in grad))
print('     Hessian rank at u:', H.rank())
print('     radial direction in Hessian kernel:', sp.simplify(H * uvec) == sp.zeros(10, 1))
print('     F(u + s u) =', sp.simplify(F.subs({v: u[v] * (1 + s) for v in X})))
Z0, Z1 = sp.symbols('Z0 Z1', real=True)
W = sp.symbols('W1:6', real=True)
kern = {x: sp.sqrt(2) * (1 + t), y: 1 + t, h: 0, z0: Z0, z1: Z1, **dict(zip(w, W))}
Fk = sp.expand(F.subs(kern))
print('     F on u + kernel vector depends on t or a:', bool(Fk.free_symbols & {t, a}))
print('     ... and vanishes when (Z, W) = 0:', Fk.subs({Z0: 0, Z1: 0, **{v: 0 for v in W}}) == 0)

# (ii) sharpness example G at u = (sqrt2, 1, 0, 0); coordinates (x, y, h, w)
ww = sp.symbols('ww', real=True)
G = h**4 + 2*(x**2 - 2*y**2 - h**2)**2 + 2*(ww**2 - y*h)**2 + h**2*ww**2
at = lambda hh, wv: sp.expand(G.subs({x: sp.sqrt(2), y: 1, h: hh, ww: wv}))
Gv, Gw, Gvw = at(t**2, 0), at(0, t), at(t**2, t)
print('(ii) G(u+v) =', Gv, '| G(u+w) =', Gw, '| G(u+v+w) =', Gvw)
print('     split test with C=1 holds for 0<t<=1:', sp.simplify(Gv + Gw - Gvw))
print('     G(u+2e) =', at(2*t**2, 2*t), ' vs  2*G(u+e) =', sp.expand(2*Gvw))
print('     ratio G(u+2e)/(2 G(u+e)) as t->0:', sp.limit(at(2*t**2, 2*t) / (2*Gvw), t, 0))
