"""Einstein tensor of the Morris-Thorne wormhole, computed from the metric with sympy
(no formula copied in), and checks of the orthonormal-frame stress components.

Static metric (G = c = 1):
    ds^2 = -e^{2 Phi(r)} dt^2 + dr^2 / (1 - b(r)/r) + r^2 (dth^2 + sin^2 th dph^2)
Einstein equations G_ab = 8 pi T_ab; orthonormal frame e_t = e^{-Phi} d_t,
e_r = sqrt(1 - b/r) d_r, e_th = d_th / r, e_ph = d_ph / (r sin th).
T_hat = diag(rho, p_r, p_t, p_t).

Checks (True = difference simplifies to 0):
  * off-diagonal orthonormal components vanish;
  * rho = b' / (8 pi r^2)                                    (Morris-Thorne 1988, eq. for rho)
  * p_r = [-b/r^3 + 2 (1 - b/r) Phi'/r] / (8 pi)             (tension tau = -p_r)
  * p_t = (r/2) [(rho - tau) Phi' - tau'] - tau              (MT, conservation form)
  * rho + p_r = [(b' r - b)/r^3 + 2 (1 - b/r) Phi'/r] / (8 pi)   <- used in Wormhole.lean
  * at the throat b(r0) = r0:  8 pi (rho + p_r) = (b'(r0) - 1)/r0^2
  * radial null k = e_t + e_r: G(k,k) = 8 pi (rho + p_r) (so R_ab k^a k^b = 8 pi (rho+p_r))
  * embedding: dz/dr = +-(r/b - 1)^{-1/2}  =>  d^2 r/dz^2 = (b - b' r)/(2 b^2)  (flare-out)
Dynamic extension (optional, reported, not a literature check):
  ds^2 = -e^{2 Phi(r)} dt^2 + a(t)^2 [dr^2/(1 - b/r) + r^2 dOmega^2]:
  8 pi (rho + p_r) along the radial null direction, and its reduction at a = 1.
Writes einstein_mt.json.
"""
import json
import sympy as sp

t, r, th, ph = X = sp.symbols("t r theta phi", real=True)
Phi = sp.Function("Phi")(r)
b = sp.Function("b")(r)
a = sp.Function("a")(t)


def einstein(g):
    gi = sp.simplify(g.inv())
    d = lambda e, i: sp.diff(e, X[i])
    Gam = [[[sp.simplify(sum(gi[A, E] * (d(g[E, B], C) + d(g[E, C], B) - d(g[B, C], E)) for E in range(4)) / 2)
             for C in range(4)] for B in range(4)] for A in range(4)]
    Ric = sp.zeros(4, 4)
    for B in range(4):
        for C in range(B, 4):
            rr = sum(d(Gam[A][B][C], A) - d(Gam[A][B][A], C) for A in range(4))
            rr += sum(Gam[A][A][E] * Gam[E][B][C] - Gam[A][C][E] * Gam[E][B][A] for A in range(4) for E in range(4))
            Ric[B, C] = Ric[C, B] = sp.simplify(rr)
    R = sp.simplify(sum(gi[A, B] * Ric[A, B] for A in range(4) for B in range(4)))
    return sp.simplify(Ric - R * g / 2)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


def static_checks():
    g = sp.diag(-sp.exp(2 * Phi), 1 / (1 - b / r), r**2, r**2 * sp.sin(th)**2)
    G = einstein(g)
    # orthonormal frame: hat components = G_ab e^a e^b with e = (e^{-Phi}, sqrt(1-b/r), 1/r, 1/(r sin))
    s = [sp.exp(-Phi), sp.sqrt(1 - b / r), 1 / r, 1 / (r * sp.sin(th))]
    Gh = sp.Matrix(4, 4, lambda i, j: sp.simplify(G[i, j] * s[i] * s[j]))
    rho = Gh[0, 0] / (8 * sp.pi)
    pr = Gh[1, 1] / (8 * sp.pi)
    pt = Gh[2, 2] / (8 * sp.pi)
    pt2 = Gh[3, 3] / (8 * sp.pi)
    bp, Pp = sp.diff(b, r), sp.diff(Phi, r)
    tau = -pr
    rho_mt = bp / (8 * sp.pi * r**2)
    pr_mt = (-b / r**3 + 2 * (1 - b / r) * Pp / r) / (8 * sp.pi)
    pt_mt = (r / 2) * ((rho_mt + pr_mt) * Pp + sp.diff(pr_mt, r)) + pr_mt  # = (r/2)[(rho-tau)Phi' - tau'] - tau
    nec_r = ((bp * r - b) / r**3 + 2 * (1 - b / r) * Pp / r) / (8 * sp.pi)
    # radial null vector k = e_t + e_r (coordinate components)
    k = [s[0], s[1], 0, 0]
    Gkk = sp.simplify(sum(G[i, j] * k[i] * k[j] for i in range(4) for j in range(4)))
    # throat: substitute b(r0) = r0 symbolically
    r0, b1, P1 = sp.symbols("r0 b1 P1", real=True)
    throat = sp.simplify((8 * sp.pi * nec_r).subs({sp.diff(b, r): b1, sp.diff(Phi, r): P1}).subs(b, r).subs(r, r0))
    # embedding z(r): dr/dz = sqrt(r/b - 1); d^2r/dz^2 = d/dr(dr/dz) * dr/dz
    drdz = sp.sqrt(r / b - 1)
    d2rdz2 = sp.simplify(sp.diff(drdz, r) * drdz)
    # Lobo, arXiv:0710.4474 (fuentes/lobo_0710.4474/Lobo-chapter.tex l. 1218-1234), reproducing Morris-Thorne
    Ppp = sp.diff(Phi, r, 2)
    p_lobo = (1 - b / r) * (Ppp + Pp**2 - (bp * r - b) / (2 * r**2 * (1 - b / r)) * Pp
                            - (bp * r - b) / (2 * r**3 * (1 - b / r)) + Pp / r) / (8 * sp.pi)
    tau_lobo = (b / r**3 - 2 * (1 - b / r) * Pp / r) / (8 * sp.pi)
    P2 = sp.symbols("P2", real=True)
    def thr(e):
        e = e.subs({sp.diff(Phi, r, 2): P2}).subs({sp.diff(b, r): b1, sp.diff(Phi, r): P1}).subs(b, r).subs(r, r0)
        return sp.simplify(e)
    out = {
        "Lobo 0710.4474 eq. tauWH: p_r = -tau": zero(pr + tau_lobo),
        "Lobo 0710.4474 eq. pressureWH: p_t": zero(pt - p_lobo),
        "Lobo throat: tau(r0) = 1/(8 pi r0^2)": zero(thr(-pr) - 1 / (8 * sp.pi * r0**2)),
        "Lobo throat: p(r0) = (1 - b'(r0))(1 + r0 Phi'(r0))/(16 pi r0^2)": zero(thr(pt) - (1 - b1) * (1 + r0 * P1) / (16 * sp.pi * r0**2)),
        "offdiagonal orthonormal components vanish": all(zero(Gh[i, j]) for i in range(4) for j in range(4) if i != j),
        "p_t equal in both angular directions": zero(pt - pt2),
        "rho = b'/(8 pi r^2)": zero(rho - rho_mt),
        "p_r = [-b/r^3 + 2(1-b/r)Phi'/r]/(8 pi)": zero(pr - pr_mt),
        "p_t = (r/2)[(rho - tau)Phi' - tau'] - tau": zero(pt - pt_mt),
        "rho + p_r = [(b'r - b)/r^3 + 2(1-b/r)Phi'/r]/(8 pi)": zero(rho + pr - nec_r),
        "throat b(r0)=r0: 8 pi (rho+p_r) = (b'(r0) - 1)/r0^2": zero(throat - (b1 - 1) / r0**2),
        "G(k,k) = 8 pi (rho + p_r) for k = e_t + e_r": zero(Gkk - 8 * sp.pi * (rho + pr)),
        "embedding d^2r/dz^2 = (b - b' r)/(2 b^2)": zero(d2rdz2 - (b - bp * r) / (2 * b**2)),
    }
    exprs = {
        "rho": str(sp.simplify(rho)), "p_r": str(sp.simplify(pr)), "p_t": str(sp.simplify(pt)),
        "8pi(rho+p_r) at throat (b1 = b'(r0), P1 = Phi'(r0))": str(throat),
    }
    return out, exprs


def dynamic_checks():
    g = sp.diag(-sp.exp(2 * Phi), a**2 / (1 - b / r), a**2 * r**2, a**2 * r**2 * sp.sin(th)**2)
    G = einstein(g)
    s = [sp.exp(-Phi), sp.sqrt(1 - b / r) / a, 1 / (a * r), 1 / (a * r * sp.sin(th))]
    Gh = sp.Matrix(4, 4, lambda i, j: sp.simplify(G[i, j] * s[i] * s[j]))
    rho, pr = Gh[0, 0] / (8 * sp.pi), Gh[1, 1] / (8 * sp.pi)
    flux = Gh[0, 1] / (8 * sp.pi)
    k_plus = sp.simplify(8 * sp.pi * (rho + pr + 2 * flux))   # T(k,k) for k = e_t + e_r
    k_minus = sp.simplify(8 * sp.pi * (rho + pr - 2 * flux))  # T(k,k) for k = e_t - e_r
    static_lim = sp.simplify((8 * sp.pi * (rho + pr)).subs(a, 1).doit())
    bp, Pp = sp.diff(b, r), sp.diff(Phi, r)
    # expansions of the round spheres along k+- = e_t +- e_r (areal radius R = a r): theta = 2 k(R)/R
    R = a * r
    kp = [s[0], s[1], 0, 0]; km = [s[0], -s[1], 0, 0]
    th_p = sp.simplify(2 * sum(kp[i] * sp.diff(R, X[i]) for i in range(4)) / R)
    th_m = sp.simplify(2 * sum(km[i] * sp.diff(R, X[i]) for i in range(4)) / R)
    at_throat = lambda e: sp.simplify(e.subs(sp.diff(b, r), sp.Symbol("b1")).subs(b, r))
    out = {
        "a=1 reduces to static rho + p_r": zero(static_lim - ((bp * r - b) / r**3 + 2 * (1 - b / r) * Pp / r)),
        "theta_+ = theta_- = 2 e^{-Phi} a'/a at b(r)=r (zero iff a' = 0)":
            zero(at_throat(th_p) - 2 * sp.exp(-Phi) * sp.diff(a, t) / a) and zero(at_throat(th_m) - 2 * sp.exp(-Phi) * sp.diff(a, t) / a),
        "8pi T(k+-,k+-) at b(r)=r = (b'-1)/(r^2 a^2) + 2 e^{-2Phi}(a'^2/a^2 - a''/a)":
            zero(at_throat(k_plus) - ((sp.Symbol("b1") - 1) / (r**2 * a**2) + 2 * sp.exp(-2 * Phi) * (sp.diff(a, t)**2 / a**2 - sp.diff(a, t, 2) / a)))
            and zero(at_throat(k_minus) - ((sp.Symbol("b1") - 1) / (r**2 * a**2) + 2 * sp.exp(-2 * Phi) * (sp.diff(a, t)**2 / a**2 - sp.diff(a, t, 2) / a))),
    }
    exprs = {
        "8pi(rho+p_r)": str(sp.simplify(8 * sp.pi * (rho + pr))),
        "8pi T_{t r} (flux)": str(sp.simplify(8 * sp.pi * flux)),
        "8pi T(k+,k+)": str(k_plus), "8pi T(k-,k-)": str(k_minus),
        "theta_+": str(th_p), "theta_-": str(th_m),
    }
    return out, exprs


if __name__ == "__main__":
    res = {}
    res["static checks"], res["static expressions"] = static_checks()
    print(json.dumps(res, indent=1))
    res["dynamic a(t) checks"], res["dynamic expressions"] = dynamic_checks()
    print(json.dumps(res, indent=1))
    json.dump(res, open("einstein_mt.json", "w"), indent=1)
