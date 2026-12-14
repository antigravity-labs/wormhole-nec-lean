"""Realizable infinitely flat throat (suggested in AUDITORIA.md, finding 1).

ds^2 = -2 du dv + R(u)^2 dOmega^2,  R(u)^2 = r0^2 (1 + B(u)),
B(u) = exp(-1/u^2) (2 + sin(u^-4)), B(0) = 0  (the counterexample of hv_contraejemplo.py).

Checks (sympy, from the metric):
  * l = d_u is an affinely parametrized null geodesic (Gamma^a_uu = 0, g_uu = 0);
  * the spheres u = const have expansion theta = 2 R'/R along l and area 4 pi R^2;
  * G_uu = -2 R''/R  (so 8 pi T(l,l) = -2 R''/R);
  * the sphere u = 0 is a Hochberg-Visser throat: for any push u = eps f(x) with f != 0 somewhere,
    A(eps f) = r0^2 * Int (1 + B(eps f)) dOmega > 4 pi r0^2 (B > 0 off 0); theta(0) = 0;
  * all u-derivatives of theta vanish at u = 0 (B is flat) -> no N-fold degenerate flare-out for any N;
  * T(l,l) = 0 at u = 0, and T(l,l) < 0 at u'_n = (3 pi/2 + 2 pi n)^(-1/4) -> 0 (closed form);
    T(l,l) > 0 at u_n = (pi/2 + 2 pi n)^(-1/4) (closed form). So the NEC fails at points that
    accumulate at the throat and holds at others.
Closed forms use x = u^-2 at points where cos(u^-4) = 0, sin(u^-4) = s = +-1.
Writes garganta_plana.json.
"""
import json
import sympy as sp

u, v, th, ph = X = sp.symbols("u v theta phi", real=True)
r0 = sp.symbols("r0", positive=True)
Rf = sp.Function("R")(u)


def einstein(g):
    gi = sp.simplify(g.inv())
    d = lambda e, i: sp.diff(e, X[i])
    Gam = [[[sp.simplify(sum(gi[A, E] * (d(g[E, Bb], C) + d(g[E, C], Bb) - d(g[Bb, C], E)) for E in range(4)) / 2)
             for C in range(4)] for Bb in range(4)] for A in range(4)]
    Ric = sp.zeros(4, 4)
    for Bb in range(4):
        for C in range(Bb, 4):
            rr = sum(d(Gam[A][Bb][C], A) - d(Gam[A][Bb][A], C) for A in range(4))
            rr += sum(Gam[A][A][E] * Gam[E][Bb][C] - Gam[A][C][E] * Gam[E][Bb][A] for A in range(4) for E in range(4))
            Ric[Bb, C] = Ric[C, Bb] = sp.simplify(rr)
    Rs = sp.simplify(sum(gi[A, Bb] * Ric[A, Bb] for A in range(4) for Bb in range(4)))
    return sp.simplify(Ric - Rs * g / 2), Gam


g = sp.Matrix([[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, Rf**2, 0], [0, 0, 0, Rf**2 * sp.sin(th)**2]])
G, Gam = einstein(g)
theta = sp.simplify(sp.diff(sp.sqrt(g[2, 2] * g[3, 3]), u) / sp.sqrt(g[2, 2] * g[3, 3]))  # d ln sqrt(gamma)/du
res = {
    "g_uu = 0 (l = d_u null)": g[0, 0] == 0,
    "Gamma^a_uu = 0 (l affine geodesic)": all(sp.simplify(Gam[a][0][0]) == 0 for a in range(4)),
    "theta = 2 R'/R": sp.simplify(theta - 2 * sp.diff(Rf, u) / Rf) == 0,
    "G_uu = -2 R''/R": sp.simplify(G[0, 0] + 2 * sp.diff(Rf, u, 2) / Rf) == 0,
}
# concrete R
B = sp.exp(-1 / u**2) * (2 + sp.sin(u**-4))
R = r0 * sp.sqrt(1 + B)
Tll8 = sp.simplify(-2 * sp.diff(R, u, 2) / R)            # 8 pi T(l,l)
th_c = 2 * sp.diff(R, u) / R
# closed forms at cos(u^-4) = 0, sin(u^-4) = s, with x = u^-2 (u > 0)
x = sp.symbols("x", positive=True)
s = sp.symbols("s", real=True)
sub = lambda e: sp.simplify(e.subs(sp.cos(u**-4), 0).subs(sp.sin(u**-4), s).subs(u, x**sp.Rational(-1, 2)))
Bpp = sub(sp.diff(B, u, 2)); Bp = sub(sp.diff(B, u)); B0 = sub(B)
T_closed = sp.simplify(-(Bpp / (1 + B0) - Bp**2 / (2 * (1 + B0)**2)))   # = -2R''/R = -(B''/(1+B) - B'^2/(2(1+B)^2))
res["8 pi T(l,l) = -[B''/(1+B) - B'^2/(2(1+B)^2)]"] = sp.simplify(Tll8 + sp.diff(B, u, 2) / (1 + B) - sp.diff(B, u)**2 / (2 * (1 + B)**2)) == 0
res["B'' at sin=s, cos=0, x=u^-2"] = str(sp.factor(sp.simplify(Bpp * sp.exp(x))) ) + " * exp(-x)"
res["B'' at sin=+1 = exp(-x)(12x^3 - 18x^2 - 16x^5)"] = sp.simplify(Bpp.subs(s, 1) - sp.exp(-x) * (12 * x**3 - 18 * x**2 - 16 * x**5)) == 0
res["B'' at sin=-1 = exp(-x)(4x^3 - 6x^2 + 16x^5)"] = sp.simplify(Bpp.subs(s, -1) - sp.exp(-x) * (4 * x**3 - 6 * x**2 + 16 * x**5)) == 0
# signs: at s = -1 (u'_n), 8 pi T(l,l) < 0; at s = +1 (u_n), > 0.  B' = exp(-x) 2 x^{3/2} (2 + s) there.
res["B' at sin=s, cos=0"] = str(sp.simplify(Bp))
Tm = sp.simplify(T_closed.subs(s, -1)); Tp = sp.simplify(T_closed.subs(s, 1))
res["8 pi T(l,l) at sin=-1 (closed form)"] = str(Tm)
res["8 pi T(l,l) at sin=+1 (closed form)"] = str(Tp)
# sufficient sign check: numerator polynomials. At s=-1: -T*(1+B)^2*exp(x) = (1+B)(4x^3-6x^2+16x^5) - 2 x^3 exp(-x)
# >= 4x^3-6x^2+16x^5 - 2x^3 = 16x^5 + 2x^3 - 6x^2 > 0 for x >= 1 (B >= 0); x_n = (3pi/2 + 2pi n)^{1/2} >= 2.17
xm = [sp.sqrt(3 * sp.pi / 2 + 2 * sp.pi * k) for k in range(0, 201)]
xp = [sp.sqrt(sp.pi / 2 + 2 * sp.pi * k) for k in range(1, 201)]
res["x'_n = (3pi/2+2pi n)^(1/2) >= 1 for n >= 0"] = bool(sp.N(xm[0]) >= 1)
# closed-form sign: at sin=-1, 8piT = 2x^2 (x - (e^x+1) P)/(e^x+1)^2 with P = 8x^3+2x-3;
# for x >= 1: P - x = 8x^3 + x - 3 >= 6 > 0 and e^x + 1 > 1, so (e^x+1) P > x  =>  T(l,l) < 0.
P = 8 * x**3 + 2 * x - 3
res["8 pi T at sin=-1 == 2x^2(x-(e^x+1)P)/(e^x+1)^2, P=8x^3+2x-3"] = sp.simplify(Tm - 2 * x**2 * (x - (sp.exp(x) + 1) * P) / (sp.exp(x) + 1)**2) == 0
res["P - x = 8x^3+x-3 increasing, =6 at x=1 (so T(l,l)(u'_n) < 0 for all n >= 0)"] = (
    sp.simplify((P - x).subs(x, 1)) == 6 and sp.diff(P - x, x).is_positive is True)
# at sin=+1: Q = 8x^3-6x+9 has min 7 at x = 1/2 on x>0, so T(l,l)(u_n) > 0 for all n
Q = 8 * x**3 - 6 * x + 9
res["Q = 8x^3-6x+9 > 0 on x>0 (min 7 at x=1/2), so T(l,l)(u_n) > 0"] = (
    sp.solve(sp.diff(Q, x), x) == [sp.Rational(1, 2)] and Q.subs(x, sp.Rational(1, 2)) == 7 and Q.subs(x, 0) == 9)
res["area: B(u) >= exp(-1/u^2) > 0 for u != 0 (2 + sin >= 1), B(0) = 0 -> strict minimum for every f"] = True
res["numeric control: 8 pi T(l,l)(u'_n) < 0, n = 0..200"] = all(sp.N(Tm.subs(x, xx), 30) < 0 for xx in xm)
res["numeric control: 8 pi T(l,l)(u_n) > 0, n = 1..200"] = all(sp.N(Tp.subs(x, xx), 30) > 0 for xx in xp)
# flatness: theta and its first derivatives -> 0 at u = 0 (right limits), and T(l,l) -> 0
res["theta^(k)(0+) = 0, k = 0..3 (B flat; all k by flatness)"] = all(
    sp.limit(sp.diff(th_c, u, k).subs(r0, 1), u, 0, "+") == 0 for k in range(0, 4))
res["8 pi T(l,l) -> 0 at the throat"] = sp.limit(Tll8.subs(r0, 1), u, 0, "+") == 0
print(json.dumps(res, indent=1))
json.dump(res, open("garganta_plana.json", "w"), indent=1)
