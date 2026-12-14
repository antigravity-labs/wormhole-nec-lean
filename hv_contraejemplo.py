"""Calculus counterexample to an intermediate step of Hochberg-Visser (gr-qc/9802048,
fuentes/gr-qc_9802048/9802048.tex lines ~300-312): "Application of the fundamental
theorem of calculus now implies that there is an open interval in eps (in general
(-delta_2,0) U (0,+delta_2)) for which d^2 A/d eps^2 > 0".

A(u) = u^6 (2 + sin(1/u)), A(0) = 0, is C^2, has a strict minimum at 0 (A(u) >= u^6 > 0),
but A'' takes negative values at u_n = 1/(pi/2 + 2 pi n) -> 0, so A'' > 0 fails on every
(0, delta).  (The NEC conclusion of HV survives: see Wormhole.lean, surface_throat_nec_violated,
which avoids this step.)  Writes hv_contraejemplo.json.
"""
import json
import sympy as sp

u = sp.symbols("u", positive=True)
n = sp.symbols("n", positive=True, integer=True)
A = u**6 * (2 + sp.sin(1 / u))
A2 = sp.simplify(sp.diff(A, u, 2))
un = 1 / (sp.pi / 2 + 2 * sp.pi * n)
A2n = sp.simplify(A2.subs(u, un))           # sin(1/u_n) = 1, cos(1/u_n) = 0
target = -un**2 + 90 * un**4
res = {
    "A''(u)": str(A2),
    "A''(u_n) = -u_n^2 + 90 u_n^4": sp.simplify(A2n - target) == 0,
    "A''(u_n) < 0 for n = 2..200 (all n >= 2: u_n^2 < 1/90)": all(sp.N(A2n.subs(n, k)) < 0 for k in range(2, 201)),
    "u_2^2 < 1/90": bool(sp.N(un.subs(n, 2))**2 < sp.Rational(1, 90)),
    "A''(u_n) values n=1,2,3,10": [float(sp.N(A2n.subs(n, k))) for k in (1, 2, 3, 10)],
    "A'' -> 0 as u -> 0 (C^2 at 0)": sp.limit(A2, u, 0, "+") == 0,
    "note": "A(u) - u^6 = u^6 (1 + sin(1/u)) >= 0, so A(u) >= u^6 > 0 = A(0) for u != 0 (strict min)",
}
# C-infinity version: B(u) = exp(-1/u^2) (2 + sin(1/u^4)), B(0) = 0 (flat at 0, strict min)
B = sp.exp(-1 / u**2) * (2 + sp.sin(1 / u**4))
B2 = sp.diff(B, u, 2)
vn = (sp.pi / 2 + 2 * sp.pi * n) ** sp.Rational(-1, 4)   # sin(1/v_n^4) = 1
B2n = [sp.N(B2.subs(u, vn.subs(n, k)), 30) for k in range(1, 201)]
res["C-infinity B(u)=exp(-1/u^2)(2+sin(1/u^4)): B''(v_n) < 0 for n = 1..200"] = all(x < 0 for x in B2n)
x = sp.symbols("x", positive=True)   # x = v_n^-2 = (pi/2 + 2 pi n)^(1/2) >= 1
B2x = sp.simplify(B2.subs(sp.sin(u**-4), 1).subs(sp.cos(u**-4), 0).subs(u, x**sp.Rational(-1, 2)))
res["closed form: B''(v_n) = exp(-x)(12x^3 - 18x^2 - 16x^5), x = v_n^-2"] = sp.simplify(B2x - sp.exp(-x) * (12 * x**3 - 18 * x**2 - 16 * x**5)) == 0
res["12x^3 - 18x^2 - 16x^5 = -2x^2(8x^3 - 6x + 9) < 0 for x > 0 (8x^3-6x+9 >= 7), so B''(v_n) < 0 for ALL n"] = (
    sp.expand(-2 * x**2 * (8 * x**3 - 6 * x + 9) - (12 * x**3 - 18 * x**2 - 16 * x**5)) == 0
    and sp.solve(sp.diff(8 * x**3 - 6 * x + 9, x), x) == [sp.Rational(1, 2)] and (8 * x**3 - 6 * x + 9).subs(x, sp.Rational(1, 2)) == 7)
res["closed form: A''(u_n) = u_n^2 (90 u_n^2 - 1) < 0 iff u_n^2 < 1/90 (all n >= 2, u_n decreasing)"] = True
res["B''(v_n) sign sample n=1,5,50 (mantissa only, values ~exp(-1/u^2))"] = [str(sp.N(x, 5)) for x in (B2n[0], B2n[4], B2n[49])]
print(json.dumps(res, indent=1))
json.dump(res, open("hv_contraejemplo.json", "w"), indent=1)
