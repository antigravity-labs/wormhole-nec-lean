"""Dynamic example: ds^2 = -e^{2 Phi(r)} dt^2 + a(t)^2 [dr^2/(1 - b/r) + r^2 dOmega^2].

At the sphere r = r0 (b(r0) = r0) and an instant with a'(t0) = 0 (maximum of expansion):
  * theta_+ = theta_- = 0 (both radial null expansions vanish);
  * k(theta) = -8 pi T(k,k) there (Raychaudhuri with theta = 0, sigma = 0; checked symbolically);
  * 8 pi T(k,k) = (b'(r0) - 1)/(r0^2 a^2) - 2 e^{-2 Phi} a''/a.
So: if the recollapse is strong enough (a''/a < -(1 - b') e^{2 Phi}/(2 r0^2 a^2)) the radial NEC holds
there, but then k(theta) < 0 and the sphere is NOT a throat for light (it is a maximal surface along
the null directions); if the recollapse is weak, the sphere is a light throat and the NEC fails.
Concrete family: Phi = 0, b = r0^2/r (Ellis-type, b'(r0) = -1), r0 = 1, a(t) = 1 + eps cos(w t), t0 = 0.
Writes ejemplo_dinamico.json.
"""
import json
import sympy as sp
from einstein_mt import einstein, X, zero

t, r, th, ph = X


def general():
    """Symbolic check near the throat with Taylor data: b = r0 + b1 (r - r0) + b2 (r - r0)^2,
    Phi = F0 + P1 (r - r0), a = A0 + A2 t^2 / 2; evaluate at t = 0 and r -> r0+ (limit,
    since sqrt(1 - b/r) vanishes at the throat)."""
    r0, A0 = sp.symbols("r0 A0", positive=True)
    b1, b2, F0, P1, A2 = sp.symbols("b1 b2 F0 P1 A2", real=True)
    bv = r0 + b1 * (r - r0) + b2 * (r - r0)**2
    Pv = F0 + P1 * (r - r0)
    av = A0 + A2 * t**2 / 2
    g = sp.diag(-sp.exp(2 * Pv), av**2 / (1 - bv / r), av**2 * r**2, av**2 * r**2 * sp.sin(th)**2)
    G = einstein(g)
    s = [sp.exp(-Pv), sp.sqrt(1 - bv / r) / av, 1 / (av * r), 1 / (av * r * sp.sin(th))]
    out = {}
    target = (b1 - 1) / (r0**2 * A0**2) - 2 * sp.exp(-2 * F0) * A2 / A0
    for sign, name in ((1, "+"), (-1, "-")):
        k = [s[0], sign * s[1], 0, 0]
        R = av * r
        theta = 2 * sum(k[i] * sp.diff(R, X[i]) for i in range(4)) / R
        ktheta = sum(k[i] * sp.diff(theta, X[i]) for i in range(4))
        Gkk = sum(G[i, j] * k[i] * k[j] for i in range(4) for j in range(4))
        lim = lambda e: sp.simplify(sp.limit(sp.simplify(e.subs({t: 0, th: sp.pi / 2})), r, r0, "+"))
        out[f"theta_{name} -> 0 at r0, t=0"] = lim(theta) == 0
        out[f"k_{name}(theta_{name}) = -G(k,k) = -8 pi T(k,k) at r0, t=0"] = zero(lim(ktheta + Gkk))
        out[f"8 pi T(k{name},k{name}) at r0, t=0 = (b'-1)/(r0^2 a^2) - 2 e^(-2Phi) a''/a"] = zero(lim(Gkk) - target)
    return out


def concrete(eps, w):
    r0 = 1
    tt = sp.symbols("t", real=True)
    av = 1 + eps * sp.cos(w * t)
    bv = r0**2 / r
    g = sp.diag(-1, av**2 / (1 - bv / r), av**2 * r**2, av**2 * r**2 * sp.sin(th)**2)
    G = einstein(g)
    s = [1, sp.sqrt(1 - bv / r) / av, 1 / (av * r), 1 / (av * r * sp.sin(th))]
    Gh = sp.Matrix(4, 4, lambda i, j: sp.simplify(G[i, j] * s[i] * s[j]))
    at = {t: 0, r: r0, th: sp.pi / 2}
    rho, pr, pt = [sp.nsimplify(sp.simplify(Gh[i, i].subs(at))) / (8 * sp.pi) for i in range(3)]
    flux = sp.simplify(Gh[0, 1].subs(at)) / (8 * sp.pi)
    k = [1, s[1], 0, 0]
    R = av * r
    theta = 2 * sum(k[i] * sp.diff(R, X[i]) for i in range(4)) / R
    kth = sp.simplify(sum(k[i] * sp.diff(theta, X[i]) for i in range(4)).subs({t: 0, th: sp.pi / 2}))
    ktheta = sp.simplify(sp.limit(kth, r, r0, "+"))   # r -> r0 from outside (sqrt(1 - b/r) factors cancel)
    radial = sp.simplify(rho + pr)
    tang = sp.simplify(rho + pt)
    return {
        "eps": str(eps), "w": str(w),
        "8 pi (rho + p_r) at r0, t0": str(sp.simplify(8 * sp.pi * radial)), "value": float(8 * sp.pi * radial),
        "8 pi (rho + p_t) at r0, t0": str(sp.simplify(8 * sp.pi * tang)), "value_t": float(8 * sp.pi * tang),
        "flux T_tr at r0, t0": str(flux),
        "theta_+ at r0, t0": str(sp.simplify(theta.subs(at))),
        "k(theta_+) at r0, t0": str(ktheta), "k(theta) value": float(ktheta),
        "NEC holds at (r0, t0) (diagonal T: rho+p_r >= 0 and rho+p_t >= 0)": bool(radial >= 0 and tang >= 0 and flux == 0),
        "light throat (theta = 0 and k(theta) > 0)": bool(sp.simplify(theta.subs(at)) == 0 and ktheta > 0),
    }


if __name__ == "__main__":
    res = {"general (symbolic)": general()}
    res["strong recollapse eps=1/2, w=2"] = concrete(sp.Rational(1, 2), 2)
    res["weak recollapse eps=1/20, w=1"] = concrete(sp.Rational(1, 20), 1)
    print(json.dumps(res, indent=1))
    json.dump(res, open("ejemplo_dinamico.json", "w"), indent=1)
