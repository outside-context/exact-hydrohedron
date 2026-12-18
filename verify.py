"""Standalone zero-dependency verification suite for
'The Full-Disc Hydrohedron: Sharp Diffusion Bounds and Sound Attenuation Near the Light Cone'.

Requires ONLY Python 3 standard library (ast, cmath, decimal, fractions, itertools, json, math, re, sys).
Contains ZERO bare `assert` statements so every check remains fully active under
`python3 -B -O`. Suites 1--5 perform high-precision numerical, exact-rational, and
Lean-integer AST correspondence checks of the analytic results and benchmarks (including
50-digit pure-stdlib reproduction of Table 1); Suite 6 uses exact `Fraction` normalization
and 50-digit directed-rounding `decimal` interval arithmetic (`ROUND_FLOOR`/`ROUND_CEILING`,
`.copy_negate()`, self-proving Machin pi and monotonic series log/atanh enclosures) for
continuum enclosure verification. Raises `VerificationError` on any violation.
"""

import ast
import cmath
import itertools
import json
import math
import re
import sys
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
from pathlib import Path


class VerificationError(Exception):
    """Raised when a mathematical invariant or certificate check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


PI = math.pi


def phi_real(s):
    """Exact harmonic majorant Phi(s) = (2/pi) * (1/sqrt(s) - sqrt(s)) * arctanh(sqrt(s))."""
    if s <= 0.0:
        return 2.0 / PI
    if s >= 1.0:
        return 0.0
    rt = math.sqrt(s)
    return (2.0 / PI) * (1.0 / rt - rt) * math.atanh(rt)


def phi_deriv_real(s):
    rt = math.sqrt(s)
    return (2.0 / PI) * (1.0 / (2.0 * s) - (1.0 + s) / (2.0 * s * rt) * math.atanh(rt))


def poisson_real(s, x1):
    c1 = 1.0 - 2.0 * x1
    return (1.0 - s * s) / (1.0 - 2.0 * s * c1 + s * s)


def poisson_deriv_real(s, x1):
    c1 = 1.0 - 2.0 * x1
    d = 1.0 - 2.0 * s * c1 + s * s
    return (-2.0 * s * d - (1.0 - s * s) * (-2.0 * c1 + 2.0 * s)) / (d * d)


def atanh_poly_lb(r_frac, order_m):
    """Exact rational lower bound sum_{m=0}^{order_m} r^{2m+1}/(2m+1) < arctanh(r) for 0 < r < 1."""
    total = Fraction(0)
    for m in range(order_m + 1):
        total += (r_frac ** (2 * m + 1)) / (2 * m + 1)
    return total


def poly_roots_dk(coeffs, max_iter=500, tol=1e-13):
    """Pure-stdlib Durand-Kerner complex polynomial root finder (leading coeff first)."""
    # Trim leading zeros
    idx = 0
    while idx < len(coeffs) - 1 and abs(coeffs[idx]) == 0.0:
        idx += 1
    c = [complex(v) / complex(coeffs[idx]) for v in coeffs[idx:]]
    deg = len(c) - 1
    if deg <= 0:
        return []
    if deg == 1:
        return [-c[1]]

    def eval_p(z):
        acc = c[0]
        for a in c[1:]:
            acc = acc * z + a
        return acc

    # Cauchy radius bound for initial circle
    rad = 1.0 + max(abs(a) for a in c[1:])
    roots = [rad * cmath.exp(2j * PI * (k + 0.137) / deg) for k in range(deg)]
    for _ in range(max_iter):
        max_step = 0.0
        for i in range(deg):
            denom = 1.0 + 0j
            for j in range(deg):
                if i != j:
                    denom *= (roots[i] - roots[j])
            if abs(denom) < 1e-30:
                denom = 1e-30 + 0j
            delta = eval_p(roots[i]) / denom
            roots[i] -= delta
            if abs(delta) > max_step:
                max_step = abs(delta)
        if max_step < tol:
            break
    max_res = max(abs(eval_p(r)) for r in roots)
    scale = 1.0 + max(abs(a) for a in c[1:])
    require(max_res <= 1e-8 * scale, f"Durand-Kerner did not converge cleanly: max_res={max_res}")
    return roots


def bisect_root(fn, a, b, tol=1e-14, max_iter=200):
    fa = fn(a)
    fb = fn(b)
    require(fa * fb <= 0.0, f"Bisection bracket invalid: f({a})={fa}, f({b})={fb}")
    for _ in range(max_iter):
        mid = 0.5 * (a + b)
        fm = fn(mid)
        if abs(fm) < tol or abs(b - a) < tol:
            return mid
        if fa * fm <= 0.0:
            b, fb = mid, fm
        else:
            a, fa = mid, fm
    return 0.5 * (a + b)


def solve_diff_1atom(lam):
    """Exact 1-atom diffusion dual + 2-atom primal solver at slope lam."""
    def obj(s):
        t = (1.0 - s) ** 2 / (4.0 * s)
        x1 = (lam + 4.0 - 4.0 * t) / 8.0
        c0 = 8.0 * (t + x1) ** 2
        K = c0 - lam - 1.0
        w = 16.0 * (1.0 - s) / (1.0 + s) * (t + x1) ** 2
        return (4.0 / PI) * K - (4.0 / (3.0 * PI)) * lam - 4.0 / (15.0 * PI) - phi_real(s) * w

    def dobj(s):
        # Analytic derivative of obj(s)
        t = (1.0 - s) ** 2 / (4.0 * s)
        dt = -(1.0 - s * s) / (4.0 * s * s)
        x1 = (lam + 4.0 - 4.0 * t) / 8.0
        dx1 = -0.5 * dt
        tx = t + x1
        dtx = dt + dx1
        dK = 16.0 * tx * dtx
        w = 16.0 * (1.0 - s) / (1.0 + s) * (tx * tx)
        dw = 16.0 * ((-2.0 / ((1.0 + s) ** 2)) * (tx * tx) + ((1.0 - s) / (1.0 + s)) * 2.0 * tx * dtx)
        return (4.0 / PI) * dK - phi_deriv_real(s) * w - phi_real(s) * dw

    t_lo = max(1e-11, (lam - 4.0) / 4.0)
    t_hi = max(t_lo + 1e-4, (lam + 4.0) / 4.0)
    s_hi = (math.sqrt(t_lo + 1.0) - math.sqrt(t_lo)) ** 2
    s_lo = (math.sqrt(t_hi + 1.0) - math.sqrt(t_hi)) ** 2
    a_scan = max(1e-8, s_lo + 1e-8)
    b_scan = min(1.0 - 1e-8, s_hi - 1e-8)

    # Scan for sign change of dobj
    n_scan = 400
    prev_s = a_scan
    prev_d = dobj(prev_s)
    bracket = None
    for i in range(1, n_scan + 1):
        cur_s = a_scan + (b_scan - a_scan) * i / n_scan
        cur_d = dobj(cur_s)
        if prev_d <= 0.0 <= cur_d:
            bracket = (prev_s, cur_s)
            break
        prev_s, prev_d = cur_s, cur_d
    require(bracket is not None, f"Failed to bracket diffusion stationary point at lam={lam}")
    s0 = bisect_root(dobj, bracket[0], bracket[1], tol=1e-14)
    dual_val = obj(s0)

    t0 = (1.0 - s0) ** 2 / (4.0 * s0)
    x1 = (lam + 4.0 - 4.0 * t0) / 8.0
    P0 = (1.0 + s0) / (1.0 - s0)
    P1 = poisson_real(s0, x1)
    c1p = (phi_real(s0) - (2.0 / PI) * P0) / (P1 - P0)
    c0p = (2.0 / PI) - c1p
    gp = phi_deriv_real(s0) - c0p * (2.0 / ((1.0 - s0) ** 2)) - c1p * poisson_deriv_real(s0, x1)

    cos1 = 1.0 - 2.0 * x1
    cos2 = 8.0 * x1 * x1 - 8.0 * x1 + 1.0
    b2 = -4.0 / (3.0 * PI) - 2.0 * c0p - 2.0 * c1p * cos1
    b4 = -4.0 / (15.0 * PI) - 2.0 * c0p - 2.0 * c1p * cos2
    primal_val = b4 + lam * b2
    return {
        "lam": lam,
        "s0": s0,
        "x1": x1,
        "c0p": c0p,
        "c1p": c1p,
        "dual": dual_val,
        "primal": primal_val,
        "gap": abs(dual_val - primal_val),
        "gprime_s0": gp,
        "b2": b2,
        "b4": b4,
    }


def check_suite_1_diffusion_primal_dual(params=None):
    """Suite 1: Exact diffusion 1-atom primal-dual zero gap, full-disc admissibility, and small-D pinch."""
    p = params or {}
    lams = p.get("lams", [-2.0, -1.0, 0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0])
    gap_tol = p.get("gap_tol", 1e-12)
    b4_uncond_ref = p.get("b4_uncond_ref", 1.1463286822)
    pinch_x1 = p.get("pinch_x1", 0.8)

    rows = []
    for lam in lams:
        res = solve_diff_1atom(lam)
        require(res["c0p"] > 0.0 and res["c1p"] > 0.0, f"Non-positive primal weights at lam={lam}")
        require(res["gap"] <= gap_tol, f"Duality gap {res['gap']} exceeds {gap_tol} at lam={lam}")
        require(abs(res["gprime_s0"]) <= 1e-9, f"Tangent derivative {res['gprime_s0']} != 0 at lam={lam}")

        # Verify cubic dual slack identity across x in [0, 1]
        t0 = (1.0 - res["s0"]) ** 2 / (4.0 * res["s0"])
        x1 = res["x1"]
        c0 = 8.0 * (t0 + x1) ** 2
        c1 = 8.0 * t0 + 16.0 * x1
        A = 8.0 * t0 * (t0 + x1) ** 2
        for ix in range(101):
            xv = ix / 100.0
            slack = (c0 - c1 * xv + 8.0 * xv * xv) - A / (t0 + xv)
            exact = 8.0 * xv * ((xv - x1) ** 2) / (t0 + xv)
            require(abs(slack - exact) < 1e-11, f"Cubic slack mismatch at lam={lam}, x={xv}")
            require(slack >= -1e-12, f"Negative dual slack {slack} at lam={lam}, x={xv}")

        # Full-disc admissibility check on |k| <= 0.999 (incl. r=0.821 and exact tangency sqrt(s0))
        cos1 = 1.0 - 2.0 * x1
        max_viol = -1e99
        r_tang = math.sqrt(res["s0"])
        r_grid = sorted({0.05, 0.25, 0.5, 0.8, 0.821, r_tang, 0.95, 0.99, 0.999})
        for r in r_grid:
            for it in range(91):
                th = (0.5 * PI) * it / 90.0
                k = r * complex(math.cos(th), math.sin(th))
                z = k * k
                Hz = (2.0 / PI) * (1.0 / k - k) * cmath.atanh(k)
                gz = Hz - res["c0p"] * (1.0 + z) / (1.0 - z) - res["c1p"] * (1.0 - z * z) / (1.0 - 2.0 * cos1 * z + z * z)
                viol = gz.real - abs(k.imag)
                if viol > max_viol:
                    max_viol = viol
        require(max_viol <= 1e-11, f"Full-disc violation {max_viol} at lam={lam}")
        res["max_viol"] = max_viol
        rows.append(res)

        if lam == 0.0:
            require(abs(res["b4"] - b4_uncond_ref) < 1e-8, f"Unconditional b4_max mismatch: {res['b4']} vs {b4_uncond_ref}")
            hssw_max = 56.0 / (15.0 * PI)
            require(res["b4"] < hssw_max - 0.04, f"Expected strict drop below HSSW {hssw_max}")

    # Pure-stdlib 45-digit Decimal reproduction & exact row-by-row check of ALL 8 rows of Table 1
    ctx50 = Context(prec=50)
    pi50 = ctx50.divide(ctx50.add(_PI_LO, _PI_HI), _D2)
    mu0_50 = ctx50.divide(_D2, pi50)
    d1, d2, d4, d8, d16 = Decimal(1), Decimal(2), Decimal(4), Decimal(8), Decimal(16)

    def _ln50(y_d):
        lo_l, hi_l = _dec_ln_point_bounds(y_d)
        return ctx50.divide(ctx50.add(lo_l, hi_l), d2)

    def _psi_and_J_dec50(lam_d, t_d):
        x1_d = ctx50.divide(ctx50.subtract(ctx50.add(lam_d, d4), ctx50.multiply(d4, t_d)), d8)
        r_d = ctx50.sqrt(ctx50.add(d1, t_d))
        L_d = _ln50(ctx50.divide(ctx50.add(r_d, d1), ctx50.sqrt(t_d)))
        I0_d = ctx50.multiply(mu0_50, ctx50.divide(L_d, r_d))
        t1_d = ctx50.add(d1, t_d)
        I1_d = ctx50.divide(
            ctx50.add(ctx50.divide(d1, ctx50.multiply(t_d, t1_d)), ctx50.divide(L_d, ctx50.multiply(t1_d, r_d))),
            pi50,
        )
        int_x_sq = ctx50.subtract(I0_d, ctx50.multiply(t_d, I1_d))
        int_x2_sq = ctx50.add(ctx50.subtract(mu0_50, ctx50.multiply(d2, ctx50.multiply(t_d, I0_d))), ctx50.multiply(ctx50.multiply(t_d, t_d), I1_d))
        psi_d = ctx50.subtract(int_x2_sq, ctx50.multiply(x1_d, int_x_sq))
        tx_d = ctx50.add(t_d, x1_d)
        J_d = ctx50.add(
            ctx50.subtract(
                ctx50.divide(ctx50.multiply(Decimal(-16), lam_d), ctx50.multiply(Decimal(3), pi50)),
                ctx50.divide(Decimal(64), ctx50.multiply(Decimal(15), pi50)),
            ),
            ctx50.multiply(d16, ctx50.multiply(ctx50.multiply(tx_d, tx_d), ctx50.subtract(mu0_50, ctx50.multiply(t_d, I0_d)))),
        )
        return psi_d, J_d, x1_d

    table1_ref = [
        # (lam, printed_M_10dp, printed_Rb2_5dp, printed_R3b4_5dp, printed_HSSW_5dp)
        (-2, Decimal("2.6736440123"), Decimal("-1.06183"), Decimal("0.54998"), Decimal("0.55013")),
        (-1, Decimal("1.7663930967"), Decimal("-0.75681"), Decimal("1.00958"), Decimal("1.01480")),
        (0,  Decimal("1.1463286822"), Decimal("-0.49284"), Decimal("1.14633"), Decimal("1.18100")),
        (1,  Decimal("0.7576031078"), Decimal("-0.29734"), Decimal("1.05494"), Decimal("1.16299")),
        (2,  Decimal("0.5269706853"), Decimal("-0.17494"), Decimal("0.87685"), Decimal("1.09060")),
        (4,  Decimal("0.3043482481"), Decimal("-0.06836"), Decimal("0.57779"), Decimal("0.98922")),
        (8,  Decimal("0.1570881981"), Decimal("-0.01943"), Decimal("0.31252"), Decimal("0.93073")),
        (16, Decimal("0.0785078347"), Decimal("-0.00494"), Decimal("0.15750"), Decimal("0.91196")),
    ]
    table1_dec50_max_gap = Decimal(0)
    for lam_i, ref_M, ref_b2, ref_b4, ref_hssw in table1_ref:
        lam_d = Decimal(lam_i)
        s0_f = solve_diff_1atom(float(lam_i))["s0"]
        t_seed = Decimal(str((1.0 - s0_f) ** 2 / (4.0 * s0_f)))
        dt = ctx50.multiply(t_seed, Decimal("1e-7"))
        a_d, b_d = ctx50.subtract(t_seed, dt), ctx50.add(t_seed, dt)
        fa_d = _psi_and_J_dec50(lam_d, a_d)[0]
        fb_d = _psi_and_J_dec50(lam_d, b_d)[0]
        require(fa_d < _D0 and fb_d > _D0, f"50-digit Table 1 bracket failed at lam={lam_i}")
        # Secant-safeguarded bisection reaches ~45 digits in < 15 iterations
        for _ in range(160):
            if ctx50.subtract(b_d, a_d) <= ctx50.multiply(t_seed, Decimal("1e-44")):
                break
            m_d = ctx50.divide(ctx50.add(a_d, b_d), d2)
            # Try secant step if strictly inside (a_d, b_d)
            if fb_d != fa_d:
                sec_d = ctx50.subtract(b_d, ctx50.divide(ctx50.multiply(fb_d, ctx50.subtract(b_d, a_d)), ctx50.subtract(fb_d, fa_d)))
                if a_d < sec_d < b_d:
                    fsec_d = _psi_and_J_dec50(lam_d, sec_d)[0]
                    if fsec_d == _D0:
                        a_d = b_d = sec_d
                        break
                    if fsec_d < _D0:
                        a_d, fa_d = sec_d, fsec_d
                    else:
                        b_d, fb_d = sec_d, fsec_d
                    continue
            fm_d = _psi_and_J_dec50(lam_d, m_d)[0]
            if fm_d < _D0:
                a_d, fa_d = m_d, fm_d
            else:
                b_d, fb_d = m_d, fm_d
        t0_d = ctx50.divide(ctx50.add(a_d, b_d), d2)
        _, dual50, x1_50 = _psi_and_J_dec50(lam_d, t0_d)
        rt_s0 = ctx50.subtract(ctx50.sqrt(ctx50.add(t0_d, d1)), ctx50.sqrt(t0_d))
        s0_d = ctx50.multiply(rt_s0, rt_s0)
        atanh_r = ctx50.divide(_ln50(ctx50.divide(ctx50.add(d1, rt_s0), ctx50.subtract(d1, rt_s0))), d2)
        phi50 = ctx50.multiply(mu0_50, ctx50.multiply(ctx50.subtract(ctx50.divide(d1, rt_s0), rt_s0), atanh_r))
        P0_50 = ctx50.divide(ctx50.add(d1, s0_d), ctx50.subtract(d1, s0_d))
        cos1_50 = ctx50.subtract(d1, ctx50.multiply(d2, x1_50))
        P1_50 = ctx50.divide(
            ctx50.subtract(d1, ctx50.multiply(s0_d, s0_d)),
            ctx50.add(ctx50.subtract(d1, ctx50.multiply(d2, ctx50.multiply(s0_d, cos1_50))), ctx50.multiply(s0_d, s0_d)),
        )
        c1p_50 = ctx50.divide(ctx50.subtract(phi50, ctx50.multiply(mu0_50, P0_50)), ctx50.subtract(P1_50, P0_50))
        c0p_50 = ctx50.subtract(mu0_50, c1p_50)
        cos2_50 = ctx50.add(ctx50.subtract(ctx50.multiply(d8, ctx50.multiply(x1_50, x1_50)), ctx50.multiply(d8, x1_50)), d1)
        b2_50 = ctx50.subtract(
            ctx50.subtract(ctx50.divide(Decimal(-4), ctx50.multiply(Decimal(3), pi50)), ctx50.multiply(d2, c0p_50)),
            ctx50.multiply(d2, ctx50.multiply(c1p_50, cos1_50)),
        )
        b4_50 = ctx50.subtract(
            ctx50.subtract(ctx50.divide(Decimal(-4), ctx50.multiply(Decimal(15), pi50)), ctx50.multiply(d2, c0p_50)),
            ctx50.multiply(d2, ctx50.multiply(c1p_50, cos2_50)),
        )
        primal50 = ctx50.add(b4_50, ctx50.multiply(lam_d, b2_50))
        gap50 = abs(ctx50.subtract(dual50, primal50))
        if gap50 > table1_dec50_max_gap:
            table1_dec50_max_gap = gap50
        hssw50 = ctx50.divide(
            ctx50.subtract(
                Decimal(256),
                ctx50.multiply(
                    ctx50.multiply(Decimal(15), pi50),
                    ctx50.multiply(b2_50, ctx50.add(d8, ctx50.multiply(Decimal(3), ctx50.multiply(pi50, b2_50)))),
                ),
            ),
            ctx50.multiply(Decimal(90), pi50),
        )
        require(gap50 < Decimal("1e-35"), f"Table 1 50-digit duality gap too large at lam={lam_i}: {gap50}")
        require(abs(dual50 - ref_M) < Decimal("5.5e-11"), f"Table 1 M({lam_i}) mismatch: {dual50} vs {ref_M}")
        require(abs(b2_50 - ref_b2) < Decimal("5.5e-6"), f"Table 1 Rb2({lam_i}) mismatch: {b2_50} vs {ref_b2}")
        require(abs(b4_50 - ref_b4) < Decimal("5.5e-6"), f"Table 1 R3b4({lam_i}) mismatch: {b4_50} vs {ref_b4}")
        require(abs(hssw50 - ref_hssw) < Decimal("5.5e-6"), f"Table 1 HSSW({lam_i}) mismatch: {hssw50} vs {ref_hssw}")

    # Small-D pinching quadratic minimum at x1 = 4/5
    q_min = 105.0 * (pinch_x1 ** 2) - 168.0 * pinch_x1 + 72.0
    require(abs(q_min - 24.0 / 5.0) < 1e-12, f"Pinch quadratic at x1={pinch_x1} is {q_min}, expected 24/5")
    for ix in range(101):
        xv = ix / 100.0
        qv = 105.0 * xv * xv - 168.0 * xv + 72.0
        require(qv >= 24.0 / 5.0 - 1e-12, f"Pinch quadratic violated minimum at x={xv}")
    c_pinch = 2.0 * math.sqrt(2048.0 / (525.0 * PI))
    require(abs(c_pinch - (64.0 / 5.0) * math.sqrt(2.0 / (21.0 * PI))) < 1e-13, "Pinching constant mismatch")
    # Check convergence at lam = 1000
    r1000 = solve_diff_1atom(1000.0)
    require(abs(1000.0 * r1000["dual"] - 2048.0 / (525.0 * PI)) < 5e-4, "lam=1000 asymptotic mismatch")
    return {
        "diffusion_rows": rows,
        "table1_dec50_max_gap": str(table1_dec50_max_gap),
        "pinch_const": c_pinch,
        "lam1000_scaled": 1000.0 * r1000["dual"],
    }


def _eval_lean_int_expr(expr_str, env):
    """Safely evaluate a Lean Int arithmetic expression (exact integer division only)."""
    s = " ".join(expr_str.split())
    s = re.sub(r"\((\d+)\s*:\s*Int\)", r"(\1)", s)
    s = s.replace("^", "**").replace("/", "//")
    try:
        tree = ast.parse(s, mode="eval")
    except SyntaxError as exc:
        raise VerificationError(f"Failed to parse Lean Int expression {expr_str!r}: {exc}") from exc

    def _ev(node):
        if isinstance(node, ast.Expression):
            return _ev(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return node.value
        if isinstance(node, ast.Name):
            require(node.id in env, f"Unknown Lean identifier {node.id!r}")
            return env[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -_ev(node.operand)
        if isinstance(node, ast.BinOp):
            lv, rv = _ev(node.left), _ev(node.right)
            if isinstance(node.op, ast.Add):
                return lv + rv
            if isinstance(node.op, ast.Sub):
                return lv - rv
            if isinstance(node.op, ast.Mult):
                return lv * rv
            if isinstance(node.op, ast.Pow):
                require(rv >= 0, f"Negative exponent in Lean Int expression: {rv}")
                return lv ** rv
            if isinstance(node.op, ast.FloorDiv):
                require(rv != 0 and lv % rv == 0, f"Non-exact Lean Int division: {lv} / {rv}")
                return lv // rv
        raise VerificationError(f"Unsupported Lean AST node: {ast.dump(node)}")

    return _ev(tree)


def _parse_lean_decide_theorem(src, thm_name):
    """Extract `let` bindings and final proposition from `theorem <name> : ... := by decide`."""
    m = re.search(rf"theorem\s+{re.escape(thm_name)}\s*:\s*(.*?):=\s*by\s+decide", src, re.S)
    require(m is not None, f"Lean theorem {thm_name!r} not found")
    lines = [re.sub(r"--.*", "", ln) for ln in m.group(1).splitlines()]
    clean = "\n".join(ln for ln in lines if ln.strip())
    parts = re.split(r"\blet\s+", clean)
    env = {}
    body_expr = None
    for idx, part in enumerate(parts):
        part = part.strip()
        if not part:
            continue
        if idx == 0:
            body_expr = part
            continue
        m_let = re.match(r"([A-Za-z0-9_]+)\s*:\s*Int\s*:=\s*(.*)", part, re.S)
        require(m_let is not None, f"Cannot parse Lean let binding in {thm_name}: {part[:80]}")
        var, rhs = m_let.group(1), m_let.group(2).strip()
        if idx == len(parts) - 1:
            rhs_lines = rhs.splitlines()
            split_at = None
            for li, rl in enumerate(rhs_lines):
                if re.search(r"(?<![:=<>])[<>](?![=])|(?<![:=<>])=(?![=])", rl):
                    split_at = li
                    break
            require(split_at is not None, f"No comparison proposition found in Lean theorem {thm_name}")
            env[var] = _eval_lean_int_expr("\n".join(rhs_lines[:split_at]).strip(), env)
            body_expr = "\n".join(rhs_lines[split_at:]).strip()
        else:
            env[var] = _eval_lean_int_expr(rhs, env)
    require(body_expr is not None, f"Empty proposition in Lean theorem {thm_name}")
    return env, body_expr


def _verify_lean_int_certificates(diff_src, sound_src, alg_margins):
    """Mechanically cross-check all 5 zero-axiom Lean integer certificates against exact Fraction formulas."""
    # 0. diff_pinch_rational_exact
    env0, body0 = _parse_lean_decide_theorem(diff_src, "diff_pinch_rational_exact")
    conj0 = [c.strip() for c in body0.split("∧")]
    require(len(conj0) == 2, "Lean diff_pinch_rational_exact structure changed")
    for cj in conj0:
        ls, rs = cj.split("=")
        require(_eval_lean_int_expr(ls, env0) == _eval_lean_int_expr(rs, env0), f"Lean pinch identity failed: {cj}")

    # 1. hssw_diffusion_max_b4_interior_instability_witness
    env1, body1 = _parse_lean_decide_theorem(diff_src, "hssw_diffusion_max_b4_interior_instability_witness")
    require(env1.get("D_S") == 315 * (10 ** 9), "Lean HSSW witness denominator D_S mismatch")
    ls1, rs1 = body1.split(">")
    lv1, rv1 = _eval_lean_int_expr(ls1, env1), _eval_lean_int_expr(rs1, env1)
    require(lv1 > rv1, "Lean HSSW witness inequality failed")
    clear1 = 25 * 90 * env1["D_S"] * 16561
    require(
        Fraction(lv1 - rv1, clear1) == alg_margins["hssw_witness"],
        "Lean-to-Fraction correspondence mismatch in hssw_diffusion_max_b4_interior_instability_witness",
    )

    # 2. unconditional_diff_b4_strictly_below_hssw
    env2, body2 = _parse_lean_decide_theorem(diff_src, "unconditional_diff_b4_strictly_below_hssw")
    require(env2.get("D6") == 45045 * (50 ** 13) and env2.get("tx_d") == 33620000, "Lean diff_uncond denominator mismatch")
    c2a, c2b = [c.strip() for c in body2.split("∧")]
    ls2a, rs2a = c2a.split("<")
    ls2b, rs2b = c2b.split("<")
    lv2a, rv2a = _eval_lean_int_expr(ls2a, env2), _eval_lean_int_expr(rs2a, env2)
    require(lv2a < rv2a and _eval_lean_int_expr(ls2b, env2) < _eval_lean_int_expr(rs2b, env2), "Lean diff_uncond inequality failed")
    clear2 = 300 * (env2["tx_d"] ** 2) * 2050 * 4181 * env2["D6"]
    require(
        Fraction(rv2a - lv2a, clear2) == alg_margins["diff_uncond"],
        "Lean-to-Fraction correspondence mismatch in unconditional_diff_b4_strictly_below_hssw",
    )

    # 3. sound_1atom_strict_cs_090
    env3, body3 = _parse_lean_decide_theorem(sound_src, "sound_1atom_strict_cs_090")
    require(env3.get("D7") == 45045 * (5 ** 15), "Lean sound_cs_090 denominator D7 mismatch")
    ls3, rs3 = body3.split("<")
    lv3, rv3 = _eval_lean_int_expr(ls3, env3), _eval_lean_int_expr(rs3, env3)
    require(lv3 < rv3, "Lean sound_1atom_strict_cs_090 inequality failed")
    clear3 = 164 * (10 ** 12) * env3["D7"]
    require(
        Fraction(rv3 - lv3, clear3) == alg_margins["sound_090"],
        "Lean-to-Fraction correspondence mismatch in sound_1atom_strict_cs_090",
    )

    # 4. sound_1atom_strict_cs_080
    env4, body4 = _parse_lean_decide_theorem(sound_src, "sound_1atom_strict_cs_080")
    require(env4.get("D11") == 334639305 * (10 ** 23) and env4.get("S2") == 518400 * 518400, "Lean sound_cs_080 denominator mismatch")
    ls4, rs4 = body4.split("<")
    lv4, rv4 = _eval_lean_int_expr(ls4, env4), _eval_lean_int_expr(rs4, env4)
    require(lv4 < rv4, "Lean sound_1atom_strict_cs_080 inequality failed")
    clear4 = 8145 * env4["S2"] * (10 ** 10) * env4["D11"]
    require(
        Fraction(rv4 - lv4, clear4) == alg_margins["sound_080"],
        "Lean-to-Fraction correspondence mismatch in sound_1atom_strict_cs_080",
    )


def check_suite_2_exact_rational_certs(params=None):
    """Suite 2: Zero-float exact Fraction certificates + mechanical Lean-integer AST correspondence."""
    p = params or {}
    pi_lo = p.get("pi_lo", Fraction(314159, 100000))
    pi_hi = p.get("pi_hi", Fraction(314160, 100000))
    require(pi_lo < pi_hi, "Invalid pi enclosure")
    require(_frac_to_dec_bounds(pi_lo)[1] < _PI_LO and _PI_HI < _frac_to_dec_bounds(pi_hi)[0], "pi not inside [pi_lo, pi_hi]")

    # 2a. Exact pinching constant rational arithmetic
    require(Fraction(256, 315) * Fraction(24, 5) == Fraction(2048, 525), "Pinch fraction identity failed")
    require(4 * Fraction(2048, 525) == Fraction(64, 5) ** 2 * Fraction(2, 21), "Pinch sqrt identity failed")

    # 2b. HSSW diffusion2 max-b4 interior real-axis instability witness (x1 = 1/2, r = 9/10, M = 4)
    r_w = p.get("hssw_witness_r", Fraction(9, 10))
    s_w = r_w * r_w
    phi_lb_w = (Fraction(1) / r_w - r_w) * atanh_poly_lb(r_w, 4)
    p_hssw_w = (1 - s_w * s_w) / (1 + s_w * s_w)
    margin_w = phi_lb_w - p_hssw_w
    require(margin_w > Fraction(2, 25), f"HSSW instability witness margin {float(margin_w)} <= 2/25")

    # 2c. Unconditional diffusion upper bound strictly below HSSW's 28/15 = (pi/2) * 56/(15*pi)
    r0 = p.get("diff_uncond_r0", Fraction(41, 50))
    s0 = r0 * r0
    t0 = (1 - s0) ** 2 / (4 * s0)
    x1_0 = (4 - 4 * t0) / 8
    K0 = 8 * (t0 + x1_0) ** 2 - 1
    w0 = 16 * (1 - s0) / (1 + s0) * (t0 + x1_0) ** 2
    ub_pi2 = 2 * K0 - Fraction(2, 15) - (Fraction(1) / r0 - r0) * atanh_poly_lb(r0, 6) * w0
    require(ub_pi2 < Fraction(181, 100) < Fraction(28, 15), f"Unconditional diff rational cert failed: {float(ub_pi2)}")

    # 2d. Sound 1-atom strict tightening over HSSW at cs = 7/10, 4/5, 9/10
    sound_cases = p.get(
        "sound_rational_cases",
        [
            (Fraction(7, 10), Fraction(191, 200), Fraction(11, 20), 22),
            (Fraction(4, 5), Fraction(9, 10), Fraction(16, 25), 11),
            (Fraction(9, 10), Fraction(4, 5), Fraction(3, 4), 7),
        ],
    )
    sound_margins = {}
    sound_margins_exact = {}
    for cs_f, r_s, u2_s, M in sound_cases:
        s_s = r_s * r_s
        t_s = (1 - s_s) ** 2 / (4 * s_s)
        u1_s = t_s / u2_s
        B_s = 4 * (u1_s + u2_s)
        K_s = 1 + 2 * (u1_s**2 + 3 * u1_s * u2_s + u2_s**2)
        w_s = 4 * ((1 - s_s) / (1 + s_s)) * ((u1_s + u2_s) ** 2)
        pt_lb = (Fraction(1) / r_s - r_s) * atanh_poly_lb(r_s, M)
        ub_s = 4 * K_s + Fraction(4, 3) - pi_lo * cs_f * B_s - 2 * pt_lb * w_s
        hssw_lb = Fraction(16, 3) - (pi_hi**2 / 2) * (cs_f**2)
        margin = hssw_lb - ub_s
        require(margin > 0, f"Sound rational cert failed at cs={float(cs_f)}: margin={float(margin)}")
        sound_margins[str(cs_f)] = float(margin)
        sound_margins_exact[str(cs_f)] = margin

    # 2e. Mechanical Lean-source AST cross-check of all 5 cleared integer certificates
    if p.get("check_lean_correspondence", True) and "sound_rational_cases" not in p:
        lean_root = Path(__file__).resolve().parent / "lean" / "ExactHydrohedron"
        diff_src = p.get("diff_lean_src")
        if diff_src is None:
            diff_src = (lean_root / "DiffusionDual.lean").read_text(encoding="utf-8")
        sound_src = p.get("sound_lean_src")
        if sound_src is None:
            sound_src = (lean_root / "SoundDual.lean").read_text(encoding="utf-8")
        _verify_lean_int_certificates(
            diff_src,
            sound_src,
            {
                "hssw_witness": margin_w - Fraction(2, 25),
                "diff_uncond": Fraction(181, 100) - ub_pi2,
                "sound_090": sound_margins_exact["9/10"],
                "sound_080": sound_margins_exact["4/5"],
            },
        )

    return {
        "hssw_instab_margin": float(margin_w),
        "diff_uncond_pi2_ub": float(ub_pi2),
        "sound_margins": sound_margins,
    }


def check_suite_3_bottom_edge(params=None):
    """Suite 3: Exact bottom-edge sharpness R^3*b4 >= -64/(15*pi) across R*b2 in [-16/(3*pi), 0]."""
    p = params or {}
    alpha_max = p.get("alpha_max", 2.0 / 3.0)
    # Check 2-atom measure dsigma = (1-alpha)*delta_0 + alpha*delta_{pi/2}
    for ia in range(21):
        alpha = alpha_max * ia / 20.0
        b2 = -4.0 / (3.0 * PI) - (4.0 / PI) * (1.0 - 2.0 * alpha)
        b4 = -4.0 / (15.0 * PI) - (4.0 / PI) * 1.0
        require(b2 <= 1e-12, f"Positive b2={b2} at alpha={alpha}")
        require(abs(b4 + 64.0 / (15.0 * PI)) < 1e-13, f"Bottom-edge b4 mismatch: {b4}")
        for js in range(1, 200):
            s = js / 200.0
            lhs = (2.0 / PI) * ((1.0 - alpha) * (1.0 + s) / (1.0 - s) + alpha * (1.0 - s) / (1.0 + s))
            rhs = phi_real(s)
            require(lhs >= rhs - 1e-12, f"Bottom-edge Poisson violation at alpha={alpha}, s={s}: {lhs} < {rhs}")
    return {"bottom_edge_verified_alpha_max": alpha_max}


def check_suite_4_sound_quartic_and_global_bound(params=None):
    """Suite 4: Exact 1-atom sound quartic dual & 3-line global continuous-Stieltjes bound."""
    p = params or {}
    c2_factor = p.get("c2_factor", 64.0 * PI / 45.0)
    # 4a. Check exact quartic identity and strict tightening over HSSW
    test_points = [
        (0.50, 0.000009, 0.392700),
        (1.0 / math.sqrt(3.0), 0.000195, 0.453470),
        (0.70, 0.003929, 0.550354),
        (0.80, 0.019954, 0.631913),
        (0.85, 0.039860, 0.675366),
        (0.90, 0.077825, 0.723141),
    ]
    sound_1atom_vals = {}
    for cs, u1, u2 in test_points:
        t = u1 * u2
        B = 4.0 * (u1 + u2)
        c0 = 2.0 * (u1 * u1 + 3.0 * u1 * u2 + u2 * u2)
        K = 1.0 + c0
        A = 2.0 * t * ((u1 + u2) ** 2)
        for iu in range(101):
            u = iu / 100.0
            lhs = (t + u * u) * (2.0 * u * u - B * u + c0) - A
            rhs = 2.0 * ((u - u1) ** 2) * ((u - u2) ** 2)
            require(abs(lhs - rhs) < 1e-11, f"Sound quartic identity mismatch at cs={cs}, u={u}")
            require(lhs >= -1e-12, f"Negative quartic slack at cs={cs}, u={u}")
        rt_s0 = math.sqrt(t + 1.0) - math.sqrt(t)
        s0 = rt_s0 * rt_s0
        w = 4.0 * ((1.0 - s0) / (1.0 + s0)) * ((u1 + u2) ** 2)
        val = (4.0 / PI) * K + 4.0 / (3.0 * PI) - cs * B - phi_real(s0) * w
        hssw = 16.0 / (3.0 * PI) - 0.5 * PI * cs * cs
        require(val < hssw, f"1-atom sound dual did not strictly beat HSSW at cs={cs}: {val} >= {hssw}")
        sound_1atom_vals[f"{cs:.4f}"] = {"1atom": val, "hssw": hssw, "gap": hssw - val}

    # 4b. Verify Stieltjes integral identity g(v) = (8/pi^2) int_0^{pi/2} sin^3(th)/(v^2 + sin^2(th)) dth
    # and global non-asymptotic tail bound 16/(3*pi) - B * int_{B/pi}^inf g(v) dv <= 64*pi/(45*B^2)!
    def simpson(fn, a, b, n=400):
        h = (b - a) / n
        s = fn(a) + fn(b)
        for i in range(1, n):
            s += (4.0 if i % 2 == 1 else 2.0) * fn(a + i * h)
        return s * h / 3.0

    for v in [0.2, 0.5, 1.0, 3.0, 10.0]:
        g_int = (8.0 / (PI * PI)) * simpson(lambda th: (math.sin(th) ** 3) / (v * v + math.sin(th) ** 2), 0.0, 0.5 * PI, 1600)
        rt_s = 1.0 / (math.sqrt(v * v + 1.0) + v)
        s = rt_s * rt_s
        g_closed = (8.0 / (PI * PI)) - (2.0 / PI) * (v * v) * phi_real(s) * (8.0 * s / (1.0 - s * s))
        require(abs(g_int - g_closed) < 1e-11, f"Stieltjes identity mismatch at v={v}: {g_int} vs {g_closed}")

    # Exact tail integral int_{V}^inf g(v) dv = (8/pi^2) int_0^{pi/2} sin^2(th) arctan(sin(th)/V) dth
    for B in [0.5, 1.0, 2.0, 5.0, 10.0, 50.0]:
        V = B / PI
        tail = (8.0 / (PI * PI)) * simpson(
            lambda th: (math.sin(th) ** 2) * math.atan(math.sin(th) / V), 0.0, 0.5 * PI, 400
        )
        rem = 16.0 / (3.0 * PI) - B * tail
        ub = c2_factor / (B * B)
        require(rem > 0.0 and rem <= ub, f"Global Stieltjes bound failed at B={B}: {rem} > {ub}")

    # Global bound 2 * (48*pi/5)^(1/3) * (1 - cs)^(2/3) >= 1-atom sound bound at cs = 0.85, 0.90
    global_const = 2.0 * ((48.0 * PI / 5.0) ** (1.0 / 3.0))
    for cs in [0.85, 0.90]:
        g_exact = 2.0 * sound_1atom_vals[f"{cs:.4f}"]["1atom"]
        g_ub = global_const * ((1.0 - cs) ** (2.0 / 3.0))
        require(g_exact <= g_ub, f"Global (1-cs)^(2/3) bound violated at cs={cs}: {g_exact} > {g_ub}")

    return {"sound_1atom": sound_1atom_vals, "global_c2": c2_factor, "global_gamma_const": global_const}


def exact_diff_upper_at_b2(b2_val):
    """Evaluate exact full-disc diffusion upper bound at given R*b2 in (-1.2, 0] via Legendre bisection."""
    if b2_val >= 0.0:
        return 0.0
    lo, hi = -2.5, 250.0
    while solve_diff_1atom(hi)["b2"] < b2_val:
        hi *= 2.0
    lam_star = bisect_root(lambda l: solve_diff_1atom(l)["b2"] - b2_val, lo, hi, tol=1e-10)
    return solve_diff_1atom(lam_star)["b4"]


def check_suite_5_physical_benchmarks(params=None):
    """Suite 5: Physical model verification (N=4 SYM, RTA, MIS, BDNK, Boosted MC, 3x3 SH)."""
    p = params or {}
    v_mc_max = p.get("v_mc_max", 1.0)
    b4_bot = -64.0 / (15.0 * PI)
    sound_cft_min_b2 = -1.17403086  # 1-atom quartic dual bound at cs = 1/sqrt(3) (R*Gamma_s <= 2.348062)

    # 5a. N=4 SYM shear & sound (exact GKST 1904.12862)
    Rq_sh = math.sqrt(2.224)
    Rb2_sym = Rq_sh * (-0.5)
    R3b4_sym = (Rq_sh ** 3) * (-(1.0 - math.log(2.0)) / 4.0)
    ub_sym = exact_diff_upper_at_b2(Rb2_sym)
    require(b4_bot <= R3b4_sym <= ub_sym, f"N=4 SYM shear out of bounds: {R3b4_sym}")

    Rq_snd = math.sqrt(2.0)
    Rb2_sym_snd = Rq_snd * (-1.0 / 3.0)
    require(sound_cft_min_b2 <= Rb2_sym_snd <= 0.0, f"N=4 SYM sound out of bounds: {Rb2_sym_snd}")

    # 5b. Conformal RTA kinetic theory (Romatschke 1512.02641; HSSSW 2012.15393)
    # Charge diffusion: w = i*(k*cot(k) - 1), exact complex-k cut radius R = pi/2 (cot(pi/2+iy)=-i*tanh(y) in i*(-1,1)), pole R = pi
    for R_rta in [0.5 * PI, PI]:
        Rb2_r = R_rta * (-1.0 / 3.0)
        R3b4_r = (R_rta ** 3) * (-1.0 / 45.0)
        require(b4_bot <= R3b4_r <= exact_diff_upper_at_b2(Rb2_r), f"RTA charge out of bounds at R={R_rta}")
    # Shear: b2 = -1/5, b4 = +1/175 > 0; exact complex-k convergence radius R = 3/2 (imaginary-axis cut a = kap = 3/2)
    # Verify cut-endpoint integral limit (3/4)*int_{-1}^1 (1-mu^2)/(a - kap*mu) dmu = 3/(2*a) = 1 => a = 3/2
    R_rta_sh = 1.5
    Rb2_rsh = R_rta_sh * (-0.2)
    R3b4_rsh = (R_rta_sh ** 3) * (1.0 / 175.0)
    ub_rsh = exact_diff_upper_at_b2(Rb2_rsh)
    require(b4_bot <= R3b4_rsh <= ub_rsh, f"RTA shear out of bounds: {R3b4_rsh} > {ub_rsh}")
    # Sound: cs = 1/sqrt(3), b2 = -2/15. Coefficient-level check at the analytically continued
    # Taylor convergence radius R = |k_{c,1}| ~ 0.74104 on the n=-1 Riemann sheet (HSSSW 2012.15393,
    # Fig. 9 & Eqs. (30)-(35)). Note that along this ray the hydrodynamic pole crosses the
    # principal-sheet logarithmic branch cut slightly earlier at K ~ 0.736745 before reaching k_{c,1}.
    def rta_sound_det_m1_and_dw(w_val, k_val):
        a_v = 1.0 - 1j * w_val
        da = -1j
        y_v = 1j * k_val / a_v
        dy = -y_v * da / a_v
        L_v = (cmath.atanh(y_v) - 1j * PI) / y_v
        dL = (1.0 / (1.0 - y_v * y_v) - L_v) / y_v * dy
        I0 = L_v / a_v
        dI0 = (dL * a_v - L_v * da) / (a_v * a_v)
        I1 = (1.0 - L_v) / (1j * k_val)
        dI1 = -dL / (1j * k_val)
        I2 = (L_v - 1.0) / (a_v * y_v * y_v)
        dI2 = -(dL * a_v + (L_v - 1.0) * da) / (k_val * k_val)
        det = (1.0 - I0) * (1.0 / 3.0 - I2) - I1 * I1
        ddet = -dI0 * (1.0 / 3.0 - I2) - (1.0 - I0) * dI2 - 2.0 * I1 * dI1
        return det, ddet

    # 2D complex Newton on (det(w,k)=0, d(det)/dw(w,k)=0) from HSSSW 2012.15393 neighborhood
    w_bp, k_bp = complex(-0.014, -0.256), complex(-0.010, 0.741)
    h_fd = 1e-6
    rta_converged = False
    for _ in range(30):
        f1, f2 = rta_sound_det_m1_and_dw(w_bp, k_bp)
        if abs(f1) < 1e-13 and abs(f2) < 1e-11:
            rta_converged = True
            break
        df1_dw = f2
        f1_kp, f2_kp = rta_sound_det_m1_and_dw(w_bp, k_bp + h_fd)
        f1_km, f2_km = rta_sound_det_m1_and_dw(w_bp, k_bp - h_fd)
        _, f2_wp = rta_sound_det_m1_and_dw(w_bp + h_fd, k_bp)
        _, f2_wm = rta_sound_det_m1_and_dw(w_bp - h_fd, k_bp)
        df1_dk = (f1_kp - f1_km) / (2.0 * h_fd)
        df2_dw = (f2_wp - f2_wm) / (2.0 * h_fd)
        df2_dk = (f2_kp - f2_km) / (2.0 * h_fd)
        jac = df1_dw * df2_dk - df1_dk * df2_dw
        dw = (df2_dk * f1 - df1_dk * f2) / jac
        dk = (-df2_dw * f1 + df1_dw * f2) / jac
        w_bp -= dw
        k_bp -= dk
    require(rta_converged, f"RTA sound branch-point Newton did not converge: |f1|={abs(f1)}, |f2|={abs(f2)}")
    R_rta_snd = abs(k_bp)
    rta_sound_r_ref = p.get("rta_sound_r_ref", 0.7410387282)
    require(abs(R_rta_snd - rta_sound_r_ref) < 1e-7, f"RTA sound complex-k radius mismatch: {R_rta_snd}")
    # Also verify the principal-sheet logarithmic branch-cut crossing K ~ 0.736745 < |k_{c,1}|
    # along the same ray arg(k_{c,1}) (Heller et al. 2012.15393, Fig. 9 & Eqs. (25), (30)-(35)):
    # P = 2 k (k^2 + 3 i w) + i [k^2 + 3 w (i + w)] L = 0 with w = -i + r k, L = ln((1-r)/(1+r)) + i pi.
    ray_u = complex(0.0102873, 0.7409673)
    ray_u /= abs(ray_u)

    def rta_cut_eq(kv_r, rv):
        k_c = kv_r * ray_u
        w_c = -1j + rv * k_c
        L_c = math.log((1.0 - rv) / (1.0 + rv)) + 1j * PI
        P_c = 2.0 * k_c * (k_c * k_c + 3j * w_c) + 1j * (k_c * k_c + 3.0 * w_c * (1j + w_c)) * L_c
        return P_c.real, P_c.imag

    k_cut, r_cut = 0.7367, 0.9974
    cut_ok = False
    for _ in range(30):
        g1, g2 = rta_cut_eq(k_cut, r_cut)
        if abs(g1) < 1e-13 and abs(g2) < 1e-13:
            cut_ok = True
            break
        dk_c, dr_c = 1e-8, 1e-8
        g1_k, g2_k = rta_cut_eq(k_cut + dk_c, r_cut)
        g1_r, g2_r = rta_cut_eq(k_cut, r_cut + dr_c)
        j11, j21 = (g1_k - g1) / dk_c, (g2_k - g2) / dk_c
        j12, j22 = (g1_r - g1) / dr_c, (g2_r - g2) / dr_c
        det_j = j11 * j22 - j12 * j21
        k_cut -= (j22 * g1 - j12 * g2) / det_j
        r_cut -= (-j21 * g1 + j11 * g2) / det_j
    require(cut_ok and abs(k_cut - 0.73674487) < 1e-6 and k_cut < R_rta_snd, f"RTA sound cut-crossing check failed: K={k_cut}, r={r_cut}")
    Rb2_rsnd = R_rta_snd * (-2.0 / 15.0)
    require(sound_cft_min_b2 <= Rb2_rsnd <= 0.0, f"RTA sound out of bounds: {Rb2_rsnd}")

    def _match_roots_bijective(prev_roots, new_roots):
        """Exact minimum-cost bijective root assignment over all n! permutations (n <= 4)."""
        best_perm = min(
            itertools.permutations(new_roots),
            key=lambda perm: sum(abs(a - b) for a, b in zip(prev_roots, perm)),
        )
        return list(best_perm)

    # 5c. Conformal MIS shear & sound (pure-stdlib cubic discriminant root finder + bijective branch continuation)
    for v in [0.25, 0.5, 0.75, v_mc_max]:
        require(v <= 1.0, f"Acausal MIS velocity v={v} > 1")
        Rb2_mc, R3b4_mc = -0.5 * v, -0.125 * v
        require(b4_bot <= R3b4_mc <= exact_diff_upper_at_b2(Rb2_mc), f"MIS shear violation at v={v}")
    # Conformal MIS sound: w^3 + i w^2 - (1/3 + 4/3 r) z w - (i/3) z = 0, r = D/tau in (0, 1/2]
    for r_mis in [0.05, 0.25, 0.50]:
        q1 = -(1.0 / 3.0 + (4.0 / 3.0) * r_mis)
        # Exact discriminant of w^3 + i w^2 + q1*z*w - (i/3)*z = 0 divided by z:
        # -4*q1^3 * z^2 + (-q1^2 + 6*q1 + 3) * z + 4/3 = 0
        roots_z = poly_roots_dk([-4.0 * (q1 ** 3), -q1 * q1 + 6.0 * q1 + 3.0, 4.0 / 3.0])
        z_near = min(roots_z, key=lambda rt: abs(rt))
        R_mis = math.sqrt(abs(z_near))
        # Radial branch continuation with exact 3-root bijective matching from z=0 to z_near
        tracked = sorted(poly_roots_dk([1.0, 1j, q1 * (1e-6 * z_near), (-1j / 3.0) * (1e-6 * z_near)]), key=lambda r: abs(r))
        for st in range(1, 81):
            zc = z_near * (st / 80.0)
            tracked = _match_roots_bijective(tracked, poly_roots_dk([1.0, 1j, q1 * zc, (-1j / 3.0) * zc]))
        # tracked[0], tracked[1] are the two hydro sound roots; tracked[2] is the gapped mode
        pair_gaps = [(abs(tracked[i] - tracked[j]), i, j) for i in range(3) for j in range(i + 1, 3)]
        min_gap_end, ci, cj = min(pair_gaps)
        require(min_gap_end < 1e-4, f"MIS sound discriminant root is not a root collision at r={r_mis}")
        require(ci in (0, 1) or cj in (0, 1), f"MIS sound nearest discriminant root is not a hydro collision at r={r_mis}")
        Rb2_mis = R_mis * (-(2.0 / 3.0) * r_mis)
        require(sound_cft_min_b2 <= Rb2_mis <= 0.0, f"MIS sound violation at r={r_mis}: {Rb2_mis}")

    # 5d. Conformal BDNK sound (Serantes 2612.02945 Eq. (7.49), units bar_eta = 1, c_s^2 = 1/3):
    # directly solve quartic P(s, k) = 0 in pure stdlib!
    # P(s, z) = s^4 + (1/a1 + 1/a2) s^3 + (1/(a1 a2) + (1/3 + phi2 + chi2) z) s^2
    #           + ((4 + a1 + a2)/(3 a1 a2) z) s + (1/(3 a1 a2) z + (1/3) chi2 z^2) = 0.
    for (a1, a2) in [(25.0, 25.0), (10.0, 10.0), (6.0, 12.0), (8.0, 8.0)]:
        phi2 = (4.0 / 3.0) * (1.0 / a1 + 1.0 / a2)
        chi2 = (1.0 / 3.0) * (1.0 - 4.0 / a1)
        tr = 1.0 / 3.0 + phi2 + chi2
        det = (1.0 / 3.0) * chi2
        vmax2 = 0.5 * (tr + math.sqrt(tr * tr - 4.0 * det))
        require(vmax2 <= 1.0 + 1e-12, f"BDNK frame ({a1},{a2}) acausal")

        def bdnk_roots(z_val):
            c4 = 1.0
            c3 = 1.0 / a1 + 1.0 / a2
            c2 = 1.0 / (a1 * a2) + tr * z_val
            c1 = ((4.0 + a1 + a2) / (3.0 * a1 * a2)) * z_val
            c0 = (1.0 / (3.0 * a1 * a2)) * z_val + det * (z_val * z_val)
            return poly_roots_dk([c4, c3, c2, c1, c0])

        # Verify sound Taylor expansion at small real k = 1e-3: w = +- k/sqrt(3) - (2i/3) k^2 + ...
        k_sm = 1e-3
        rts_sm = sorted(bdnk_roots(k_sm * k_sm), key=lambda r: abs(r))
        w_sm = 1j * rts_sm[0]
        if w_sm.real < 0.0:
            w_sm = 1j * rts_sm[1]
        cs_est = w_sm.real / k_sm
        b2_est = w_sm.imag / (k_sm * k_sm)
        require(abs(cs_est - 1.0 / math.sqrt(3.0)) < 1e-4, f"BDNK cs mismatch: {cs_est}")
        require(abs(b2_est + 2.0 / 3.0) < 1e-3, f"BDNK b2 mismatch: {b2_est}")

        # Verify causal lower-half-plane stability + microcausality Im(w) <= |Im(k)| on complex k grid
        for kr in [0.0, 0.05, 0.2, 1.0]:
            for ki in [-0.5, -0.1, 0.0, 0.1, 0.5]:
                kv = complex(kr, ki)
                for sr in bdnk_roots(kv * kv):
                    wv = 1j * sr
                    require(wv.imag <= abs(ki) + 1e-9, f"BDNK microcausality violation at ({a1},{a2}), k={kv}")

        # Compute exact quartic discriminant polynomial Disc_s(P(s, z)) = 0 in z (zero angle-grid heuristic)
        def _pmul(pa, pb):
            res = [0.0] * (len(pa) + len(pb) - 1)
            for ia, ca in enumerate(pa):
                for ib, cb in enumerate(pb):
                    res[ia + ib] += ca * cb
            return res

        def _padd(pa, pb, sc=1.0):
            res = [0.0] * max(len(pa), len(pb))
            for ia, ca in enumerate(pa):
                res[ia] += ca
            for ib, cb in enumerate(pb):
                res[ib] += sc * cb
            return res

        pa = [1.0]
        pb = [1.0 / a1 + 1.0 / a2]
        pc = [1.0 / (a1 * a2), tr]
        pd = [0.0, (4.0 + a1 + a2) / (3.0 * a1 * a2)]
        pe = [0.0, 1.0 / (3.0 * a1 * a2), det]
        disc_terms = [
            (256, [pa, pa, pa, pe, pe, pe]), (-192, [pa, pa, pb, pd, pe, pe]),
            (-128, [pa, pa, pc, pc, pe, pe]), (144, [pa, pa, pc, pd, pd, pe]),
            (-27, [pa, pa, pd, pd, pd, pd]), (144, [pa, pb, pb, pc, pe, pe]),
            (-6, [pa, pb, pb, pd, pd, pe]), (-80, [pa, pb, pc, pc, pd, pe]),
            (18, [pa, pb, pc, pd, pd, pd]), (16, [pa, pc, pc, pc, pc, pe]),
            (-4, [pa, pc, pc, pc, pd, pd]), (-27, [pb, pb, pb, pb, pe, pe]),
            (18, [pb, pb, pb, pc, pd, pe]), (-4, [pb, pb, pb, pd, pd, pd]),
            (-4, [pb, pb, pc, pc, pc, pe]), (1, [pb, pb, pc, pc, pd, pd]),
        ]
        disc_z = [0.0]
        for coef, facs in disc_terms:
            prod = [float(coef)]
            for fpoly in facs:
                prod = _pmul(prod, fpoly)
            disc_z = _padd(disc_z, prod)
        while len(disc_z) > 1 and abs(disc_z[-1]) < 1e-22:
            disc_z.pop()
        while len(disc_z) > 1 and abs(disc_z[0]) < 1e-20:
            disc_z.pop(0)
        z_crit = [rt for rt in poly_roots_dk(list(reversed(disc_z))) if abs(rt) > 1e-12]
        require(len(z_crit) >= 1, f"No non-zero discriminant roots for BDNK ({a1},{a2})")
        z_near_b = min(z_crit, key=lambda rt: abs(rt))
        R_disc = math.sqrt(abs(z_near_b))
        # Radial branch continuation with exact 4-root bijective matching for ALL 4 BDNK frames
        tracked_b = sorted(bdnk_roots(1e-6 * z_near_b), key=lambda r: abs(r))
        for step_i in range(1, 81):
            z_cur = z_near_b * (step_i / 80.0)
            tracked_b = _match_roots_bijective(tracked_b, bdnk_roots(z_cur))
        # tracked_b[0], tracked_b[1] are the two hydro sound roots; tracked_b[2], tracked_b[3] are the two gapped modes
        bgaps = [(abs(tracked_b[i] - tracked_b[j]), i, j) for i in range(4) for j in range(i + 1, 4)]
        min_bgap, bi, bj = min(bgaps)
        require(min_bgap < 1e-3, f"BDNK ({a1},{a2}) nearest discriminant root is not a collision: gap={min_bgap}")
        if (a1, a2) == (6.0, 12.0):
            # Non-Table-3 frame (6,12): nearest discriminant root z* ~ +0.006409 is a gapped (2,3) collision
            require(abs(z_near_b.real - 0.0064092) < 1e-5 and abs(z_near_b.imag) < 1e-6, f"BDNK (6,12) z* mismatch: {z_near_b}")
            require((bi, bj) == (2, 3), f"Expected gapped (2,3) collision for BDNK (6,12), got {(bi, bj)}")
        else:
            # Frames (25,25), (10,10), (8,8): nearest discriminant root is a genuine hydro/non-hydro collision
            require(bi in (0, 1) or bj in (0, 1), f"BDNK ({a1},{a2}) nearest discriminant root is not a hydro collision: {(bi, bj)}")
        if (a1, a2) == (8.0, 8.0):
            # Exact analytic factorization for a1=a2=8: setting s=y/8, z=Z/64, Y=y(y+1) gives
            # Y^2 + (5/6)ZY + Z/3 + Z^2/18 = 0; hydro/non-hydro double root Y=-1/4 gives (4Z+3)(2Z+3)=0 => R=sqrt(3)/16.
            R_exact_88 = math.sqrt(3.0) / 16.0
            require(abs(R_disc - R_exact_88) < 1e-11, f"BDNK (8,8) exact radius mismatch: {R_disc} vs {R_exact_88}")
            s_star, z_star = -1.0 / 16.0, -3.0 / 256.0
            p_val = s_star**4 + 0.25 * s_star**3 + (1.0 / 64.0 + (5.0 / 6.0) * z_star) * s_star**2 + (5.0 / 48.0) * z_star * s_star + (1.0 / 192.0) * z_star + (1.0 / 18.0) * z_star**2
            dp_val = 4.0 * s_star**3 + 0.75 * s_star**2 + 2.0 * (1.0 / 64.0 + (5.0 / 6.0) * z_star) * s_star + (5.0 / 48.0) * z_star
            require(abs(p_val) < 1e-14 and abs(dp_val) < 1e-14, f"BDNK (8,8) double-root check failed: {p_val}, {dp_val}")
            require(min(abs(tracked_b[0] - s_star), abs(tracked_b[1] - s_star)) < 1e-4, f"BDNK (8,8) hydro branch missed s*=-1/16: {tracked_b}")
            # Exact third-order sound dispersion for BDNK (8,8): alpha_3 = -2/(3 sqrt(3)), R^2 alpha_3 = -sqrt(3)/384 ~ -0.00451055
            a3_exact_88 = -2.0 / (3.0 * math.sqrt(3.0))
            a3_est_88 = (w_sm.real - (1.0 / math.sqrt(3.0)) * k_sm) / (k_sm ** 3)
            require(abs(a3_est_88 - a3_exact_88) < 1e-3, f"BDNK (8,8) alpha_3 mismatch: {a3_est_88} vs {a3_exact_88}")
            r2_a3_88 = (R_exact_88 ** 2) * a3_exact_88
            require(abs(r2_a3_88 + math.sqrt(3.0) / 384.0) < 1e-12 and -1.0 < r2_a3_88 < 1.0, f"BDNK (8,8) R^2 alpha_3 mismatch: {r2_a3_88}")
        Rb2_b = R_disc * (-2.0 / 3.0)
        require(sound_cft_min_b2 <= Rb2_b <= 0.0, f"BDNK sound violation for ({a1},{a2}): {Rb2_b}")

    # 5e. Boosted Maxwell-Cattaneo (c_f = 1) up to v = 0.999 derived directly from w^2 - k^2 + i*gamma*(w - v*k) = 0
    # Discriminant Delta_w(k) = 4*k^2 + 4*i*gamma*v*k - gamma^2 = (2*k + i*gamma*v)^2 - 1 => R = |k_c| = gamma/2, R*Gamma_s = 1 - v^2
    global_b2_const = (48.0 * PI / 5.0) ** (1.0 / 3.0)
    # Tight outward-rounded Table 2 certified dual upper bounds on R*Gamma_s (independently verified in Suite 6)
    cert_rg_ub_map = {0.5: 2.609906, 0.8: 1.373550, 0.9: 0.798451, 0.95: 0.452960, 0.99: 0.114578, 0.999: 0.014759}
    boosted_mc_r_scale = p.get("boosted_mc_r_scale", 1.0)
    for v in [0.5, 0.8, 0.9, 0.95, 0.99, 0.999]:
        gam = 1.0 / math.sqrt(1.0 - v * v)
        # Solve discriminant 4*k^2 + 4i*gam*v*k - gam^2 = 0 directly via Durand-Kerner
        kc_roots = poly_roots_dk([4.0, complex(0.0, 4.0 * gam * v), -(gam * gam)])
        R_b = min(abs(rt) for rt in kc_roots)
        require(abs(R_b - 0.5 * gam * boosted_mc_r_scale) < 1e-11, f"Boosted MC branch radius mismatch at v={v}: {R_b} vs {0.5*gam*boosted_mc_r_scale}")
        # Extract beta_2 directly from small-k hydro root of w^2 + i*gam*w - (k^2 + i*gam*v*k) = 0
        k_sm = 1e-4
        w_rts = poly_roots_dk([1.0, complex(0.0, gam), complex(-(k_sm * k_sm), -gam * v * k_sm)])
        w_h = min(w_rts, key=lambda r: abs(r))
        b2_est = w_h.imag / (k_sm * k_sm)
        require(abs(b2_est + (1.0 - v * v) ** 1.5) < 1e-6, f"Boosted MC beta_2 mismatch at v={v}: {b2_est}")
        neg_Rb2 = R_b * (-b2_est)
        require(abs(2.0 * neg_Rb2 - (1.0 - v * v)) < 1e-5, f"Boosted MC R*Gamma_s mismatch at v={v}: {2*neg_Rb2}")
        ub_v = global_b2_const * ((1.0 - v) ** (2.0 / 3.0))
        require(0.0 < neg_Rb2 <= ub_v, f"Boosted MC global bound violation at v={v}: {neg_Rb2} > {ub_v}")
        require(2.0 * neg_Rb2 <= cert_rg_ub_map[v], f"Boosted MC certified dual UB violation at v={v}: {2*neg_Rb2} > {cert_rg_ub_map[v]}")

    # 5f. Cross-check Table 3 paper Eq. (4) (HSSW Eq. (5)) arithmetic
    def hssw_diff_ub(rb2):
        return (256.0 - 15.0 * PI * rb2 * (8.0 + 3.0 * PI * rb2)) / (90.0 * PI)

    require(abs(hssw_diff_ub(-0.5 * PI / 3.0) - 1.172904) < 1e-5, "Table 3 RTA charge HSSW mismatch")
    require(abs(hssw_diff_ub(-0.5) - 1.179382) < 1e-5, "Table 3 MIS shear HSSW mismatch")
    require(abs(hssw_diff_ub(-0.3) - 1.164043) < 1e-5, "Table 3 RTA shear HSSW mismatch")

    # 5g. Causal 3x3 symmetric-hyperbolic diffusion with positive beta_4 > 0
    for (v1, v2, a) in [(0.30, 0.95, 0.10), (0.20, 0.97, 0.05), (0.10, 0.99, 0.02)]:
        require(v1 * v1 + v2 * v2 <= 1.0 + 1e-12, "Acausal 3x3 SH speeds")
        b2 = -(v1 * v1)
        b4 = (v1 * v1 / a) * (v2 * v2 - a * v1 * v1)
        require(b4 > 0.0, "Expected positive b4 > 0 benchmark")
        # Cubic discriminant in z of y^3 - (1+a)y^2 + (a + s2*z)y - a*v1^2*z = 0 (s2 = v1^2 + v2^2):
        s2 = v1 * v1 + v2 * v2
        p_c = -(1.0 + a)
        # Expand p^2*(a+s2*z)^2 - 4*(a+s2*z)^3 - 4*p^3*(-a*v1^2*z) - 27*(a*v1^2*z)^2 + 18*p*(a+s2*z)*(-a*v1^2*z)
        c3 = -4.0 * (s2 ** 3)
        c2 = (p_c * p_c) * (s2 * s2) - 12.0 * a * (s2 * s2) - 27.0 * ((a * v1 * v1) ** 2) - 18.0 * p_c * s2 * a * v1 * v1
        c1 = 2.0 * (p_c * p_c) * a * s2 - 12.0 * (a * a) * s2 + 4.0 * (p_c ** 3) * a * v1 * v1 - 18.0 * p_c * (a * a) * v1 * v1
        c0 = (p_c * p_c) * (a * a) - 4.0 * (a ** 3)
        roots_z = poly_roots_dk([c3, c2, c1, c0])
        z_near_sh = min(roots_z, key=lambda rt: abs(rt))
        R_sh = math.sqrt(abs(z_near_sh))
        # Radial branch continuation with exact 3-root bijective matching confirming the hydro root (y(0)=0) collides at z_near_sh
        tracked_sh = sorted(poly_roots_dk([1.0, p_c, a + s2 * (1e-6 * z_near_sh), -a * v1 * v1 * (1e-6 * z_near_sh)]), key=lambda r: abs(r))
        for st in range(1, 61):
            zc = z_near_sh * (st / 60.0)
            tracked_sh = _match_roots_bijective(tracked_sh, poly_roots_dk([1.0, p_c, a + s2 * zc, -a * v1 * v1 * zc]))
        other_gap = min(abs(tracked_sh[0] - tracked_sh[1]), abs(tracked_sh[0] - tracked_sh[2]))
        require(other_gap < 1e-3, f"3x3 SH nearest discriminant root is not a hydro collision: gap={other_gap}")
        Rb2_sh, R3b4_sh = R_sh * b2, (R_sh ** 3) * b4
        ub_sh = exact_diff_upper_at_b2(Rb2_sh)
        require(b4_bot <= R3b4_sh <= ub_sh, f"3x3 SH violation: {R3b4_sh} > {ub_sh}")

    return {"sym_shear_ub": ub_sym, "rta_shear_ub": ub_rsh, "benchmarks_passed": 6}


def g_stieltjes_stdlib(v):
    """Exact dual cost density g(v) = (8/pi^2) int_0^{pi/2} sin^3(th)/(v^2 + sin^2(th)) dth in pure stdlib.

    Uses the closed-form identity (8/pi^2)*(1 - (v^2/sqrt(1+v^2))*ln((1+sqrt(1+v^2))/v)) for v <= 10
    and the convergent alternating Wallis series (8/pi^2) * sum_{m>=0} (-1)^m I_{2m+3} / v^{2m+2} for v > 10.
    """
    if v == 0.0:
        return 8.0 / (PI * PI)
    if v <= 10.0:
        rt = math.sqrt(v * v + 1.0)
        return (8.0 / (PI * PI)) * (1.0 - (v * v / rt) * math.log((1.0 + rt) / v))
    # Large-v alternating series: I_{2m+3} = int_0^{pi/2} sin^{2m+3}(th) dth, I_3 = 2/3, I_{2m+3} = I_{2m+1} * (2m+2)/(2m+3)
    inv_v2 = 1.0 / (v * v)
    I_m = 2.0 / 3.0
    pow_v = inv_v2
    acc = 0.0
    for m in range(14):
        term = I_m * pow_v
        acc += term if (m % 2 == 0) else -term
        I_m *= (2.0 * m + 4.0) / (2.0 * m + 5.0)
        pow_v *= inv_v2
    return (8.0 / (PI * PI)) * acc


# ==============================================================================
# RIGOROUS 50-DIGIT DIRECTED-ROUNDING INTERVAL ENGINE (PURE STDLIB DECIMAL+FRACTION)
# Uses ROUND_FLOOR (-inf) and ROUND_CEILING (+inf) everywhere, .copy_negate() for
# exact sign flip independent of ambient precision, and monotonic 1 - 2/(m+1).
# ==============================================================================
_CTX_DN = Context(prec=50, rounding=ROUND_FLOOR)
_CTX_UP = Context(prec=50, rounding=ROUND_CEILING)
_D0, _D1, _D2, _D3, _D4, _D8, _D16, _D32 = (Decimal(k) for k in (0, 1, 2, 3, 4, 8, 16, 32))
_DHALF = Decimal("0.5")


def _frac_to_dec_bounds(fr):
    return (
        _CTX_DN.divide(Decimal(fr.numerator), Decimal(fr.denominator)),
        _CTX_UP.divide(Decimal(fr.numerator), Decimal(fr.denominator)),
    )


def _atan_inv_bounds(k, n_terms=40):
    """Self-proving alternating-series enclosure for atan(1/k) (k >= 5)."""
    s_even = Fraction(0)
    for m in range(2 * n_terms + 1):
        term = Fraction(1, (2 * m + 1) * (k ** (2 * m + 1)))
        s_even += term if (m % 2 == 0) else -term
    s_odd = s_even - Fraction(1, (4 * n_terms + 3) * (k ** (4 * n_terms + 3)))
    return (
        _CTX_DN.divide(Decimal(s_odd.numerator), Decimal(s_odd.denominator)),
        _CTX_UP.divide(Decimal(s_even.numerator), Decimal(s_even.denominator)),
    )


def _build_certified_pi_and_ln2():
    """Self-proving 50-digit outward enclosures for pi (Machin) and ln(2) = 2*atanh(1/3)."""
    a5_lo, a5_hi = _atan_inv_bounds(5, 40)
    a239_lo, a239_hi = _atan_inv_bounds(239, 20)
    pi_lo = _CTX_DN.subtract(_CTX_DN.multiply(_D16, a5_lo), _CTX_UP.multiply(_D4, a239_hi))
    pi_hi = _CTX_UP.subtract(_CTX_UP.multiply(_D16, a5_hi), _CTX_DN.multiply(_D4, a239_lo))
    M = 55
    s_lo = Fraction(0)
    for m in range(M):
        s_lo += Fraction(2, (2 * m + 1) * (3 ** (2 * m + 1)))
    tail = Fraction(9, 4 * (2 * M + 1) * (3 ** (2 * M + 1)))
    ln2_lo, _ = _frac_to_dec_bounds(s_lo)
    _, ln2_hi = _frac_to_dec_bounds(s_lo + tail)
    return pi_lo, pi_hi, ln2_lo, ln2_hi


_PI_LO, _PI_HI, _LN2_LO, _LN2_HI = _build_certified_pi_and_ln2()
_LO_THR = _CTX_UP.divide(_D2, _D3)
_HI_THR = _CTX_DN.divide(_D4, _D3)


def _dec_sqrt_dn(x):
    """Self-checked lower bound on sqrt(x) (guards against Decimal.sqrt half-even rounding)."""
    r = _CTX_DN.sqrt(x)
    while _CTX_UP.multiply(r, r) > x:
        r = _CTX_DN.next_minus(r)
    require(_CTX_UP.multiply(r, r) <= x, "sqrt lower bound check failed")
    return r


def _dec_sqrt_up(x):
    """Self-checked upper bound on sqrt(x) (guards against Decimal.sqrt half-even rounding)."""
    r = _CTX_UP.sqrt(x)
    while _CTX_DN.multiply(r, r) < x:
        r = _CTX_UP.next_plus(r)
    require(_CTX_DN.multiply(r, r) >= x, "sqrt upper bound check failed")
    return r


def _dec_ln_point_bounds(y):
    """Certified directed-rounding bounds [lo, hi] containing ln(y) for y > 0 via range-reduced atanh series."""
    require(y > _D0, f"ln domain error: y={y}")
    k = 0
    m = y
    while m > _HI_THR:
        m = _CTX_DN.multiply(m, _DHALF)
        k += 1
    while m < _LO_THR:
        m = _CTX_DN.multiply(m, _D2)
        k -= 1
    if k >= 0:
        pow2 = Decimal(1 << k)
        m_lo = _CTX_DN.divide(y, pow2)
        m_hi = _CTX_UP.divide(y, pow2)
    else:
        pow2 = Decimal(1 << (-k))
        m_lo = _CTX_DN.multiply(y, pow2)
        m_hi = _CTX_UP.multiply(y, pow2)
    # Universally monotonic form (m - 1)/(m + 1) = 1 - 2/(m + 1) (valid for both m < 1 and m >= 1):
    z_lo = _CTX_DN.subtract(_D1, _CTX_UP.divide(_D2, _CTX_DN.add(m_lo, _D1)))
    z_hi = _CTX_UP.subtract(_D1, _CTX_DN.divide(_D2, _CTX_UP.add(m_hi, _D1)))

    def _atanh2(z):
        if z == _D0:
            return _D0, _D0
        neg = z < _D0
        # Exact context-free sign flip (avoids silent 28-digit ambient truncation of unary `-`)
        za = z.copy_negate() if neg else z
        z2_dn = _CTX_DN.multiply(za, za)
        z2_up = _CTX_UP.multiply(za, za)
        p_dn, p_up = za, za
        s_dn, s_up = _D0, _D0
        M = 34  # |z| <= 0.21 => |z|^69 / 69 < 1e-48
        for j in range(M):
            den = Decimal(2 * j + 1)
            s_dn = _CTX_DN.add(s_dn, _CTX_DN.divide(p_dn, den))
            s_up = _CTX_UP.add(s_up, _CTX_UP.divide(p_up, den))
            p_dn = _CTX_DN.multiply(p_dn, z2_dn)
            p_up = _CTX_UP.multiply(p_up, z2_up)
        one_m_z2_dn = _CTX_DN.subtract(_D1, z2_up)
        require(one_m_z2_dn > _D0, "atanh series contraction check failed")
        tail_up = _CTX_UP.divide(p_up, _CTX_DN.multiply(Decimal(2 * M + 1), one_m_z2_dn))
        r_lo = _CTX_DN.multiply(_D2, s_dn)
        r_hi = _CTX_UP.multiply(_D2, _CTX_UP.add(s_up, tail_up))
        return (r_hi.copy_negate(), r_lo.copy_negate()) if neg else (r_lo, r_hi)

    l_lo, _ = _atanh2(z_lo)
    _, l_hi = _atanh2(z_hi)
    if k >= 0:
        kd = Decimal(k)
        return _CTX_DN.add(l_lo, _CTX_DN.multiply(kd, _LN2_LO)), _CTX_UP.add(l_hi, _CTX_UP.multiply(kd, _LN2_HI))
    kd = Decimal(-k)
    return _CTX_DN.subtract(l_lo, _CTX_UP.multiply(kd, _LN2_HI)), _CTX_UP.subtract(l_hi, _CTX_DN.multiply(kd, _LN2_LO))


def _dec_g_stieltjes_up(v_fr):
    """Certified UPPER bound on g(v) = (8/pi^2)*(1 - (v^2/sqrt(1+v^2))*ln((1+sqrt(1+v^2))/v))."""
    c8_hi = _CTX_UP.divide(_D8, _CTX_DN.multiply(_PI_LO, _PI_LO))
    if v_fr == 0:
        return c8_hi
    v_lo, v_hi = _frac_to_dec_bounds(v_fr)
    v2_lo = _CTX_DN.multiply(v_lo, v_lo)
    v2_hi = _CTX_UP.multiply(v_hi, v_hi)
    rt_lo = _dec_sqrt_dn(_CTX_DN.add(_D1, v2_lo))
    rt_hi = _dec_sqrt_up(_CTX_UP.add(_D1, v2_hi))
    arg_lo = _CTX_DN.divide(_CTX_DN.add(_D1, rt_lo), v_hi)
    ln_lo, _ = _dec_ln_point_bounds(arg_lo)
    term_lo = _CTX_DN.multiply(_CTX_DN.divide(v2_lo, rt_hi), ln_lo)
    return _CTX_UP.multiply(c8_hi, _CTX_UP.subtract(_D1, term_lo))


def _dec_rhs_primal_t_up(t_lo):
    """Certified UPPER bound on R(t) = ln((sqrt(1+t)+1)^2 / t) / (2 sqrt(1+t)) at t = t_lo."""
    rt_lo = _dec_sqrt_dn(_CTX_DN.add(_D1, t_lo))
    rt_hi = _dec_sqrt_up(_CTX_UP.add(_D1, t_lo))
    num_hi = _CTX_UP.multiply(_CTX_UP.add(rt_hi, _D1), _CTX_UP.add(rt_hi, _D1))
    arg_hi = _CTX_UP.divide(num_hi, t_lo)
    _, ln_hi = _dec_ln_point_bounds(arg_hi)
    return _CTX_UP.divide(ln_hi, _CTX_DN.multiply(_D2, rt_lo))


def _dec_phi_lo(s_hi):
    """Certified LOWER bound on Phi(s) = (2/pi)*(1/sqrt(s) - sqrt(s))*atanh(sqrt(s)) at s = s_hi."""
    r_lo = _dec_sqrt_dn(s_hi)
    r_hi = _dec_sqrt_up(s_hi)
    fac_lo = _CTX_DN.subtract(_CTX_DN.divide(_D1, r_hi), r_hi)
    arg_lo = _CTX_DN.divide(_CTX_DN.add(_D1, r_lo), _CTX_UP.subtract(_D1, r_lo))
    ln_lo, _ = _dec_ln_point_bounds(arg_lo)
    atanh_lo = _CTX_DN.divide(ln_lo, _D2)
    return _CTX_DN.multiply(_CTX_DN.divide(_D2, _PI_HI), _CTX_DN.multiply(fac_lo, atanh_lo))


CANONICAL_DUAL_CS = {
    "0.9": Fraction(9, 10),
    "0.95": Fraction(19, 20),
    "0.99": Fraction(99, 100),
    "0.999": Fraction(999, 1000),
}

CANONICAL_PRIMAL_CS = {
    "0.5": Fraction(1, 2),
    "1/sqrt(3)": None,
    "0.7": Fraction(7, 10),
    "0.8": Fraction(4, 5),
    "0.9": Fraction(9, 10),
    "0.95": Fraction(19, 20),
    "0.99": Fraction(99, 100),
    "0.999": Fraction(999, 1000),
}


def _dec_diff_J_ub(lam_fr, s0_fr):
    """50-digit ROUND_CEILING certified upper bound on M(lam) <= J_lam(s0) (Theorem 3.2)."""
    t0_fr = ((1 - s0_fr) ** 2) / (4 * s0_fr)
    x1_fr = (lam_fr + 4 - 4 * t0_fr) / 8
    require(0 < x1_fr < 1, f"Diffusion dual x1={x1_fr} out of (0,1) at lam={lam_fr}")
    K_fr = 8 * ((t0_fr + x1_fr) ** 2) - lam_fr - 1
    w_fr = 16 * ((1 - s0_fr) / (1 + s0_fr)) * ((t0_fr + x1_fr) ** 2)
    lin_fr = 4 * K_fr - Fraction(4, 3) * lam_fr - Fraction(4, 15)
    lin_lo, lin_hi = _frac_to_dec_bounds(lin_fr)
    if lin_hi >= _D0:
        first_hi = _CTX_UP.divide(lin_hi, _PI_LO)
    else:
        first_hi = _CTX_UP.divide(lin_hi, _PI_HI)
    w_lo, _ = _frac_to_dec_bounds(w_fr)
    _, s0_hi = _frac_to_dec_bounds(s0_fr)
    phi_lo = _dec_phi_lo(s0_hi)
    return _CTX_UP.subtract(first_hi, _CTX_DN.multiply(w_lo, phi_lo))


def check_suite_6_certified_sound_brackets_and_a3_touch(params=None):
    """Suite 6: Pure-stdlib exact-Fraction + 50-digit ROUND_FLOOR/ROUND_CEILING Decimal continuum
    certification of 1-atom quartic and multi-atom sound dual UBs, exact-unit-mass primal LBs,
    all printed Table 2 outward-rounded bounds & percentages (incl. conformal improvement interval),
    M(0) and all 6 Table 3 diffusion UBs & tightening lower bounds, exact c_s = 8/(3*pi) contact in
    (c_s, R^2 alpha_3), and the exact negative-remainder kernel identity for H(t) in Theorem 3.2."""
    p = params or {}
    cert_path = p.get(
        "cert_path",
        Path(__file__).resolve().parent / "certs" / "sound_continuum_certificates.json",
    )
    # 6-0. Directed-rounding & ambient-precision invariance self-checks
    require(_CTX_UP.divide(Decimal(-1), _D3) > Decimal("-0.33333333333333333333333333333333333333333333333334"), "ROUND_CEILING negative check failed")
    require(_CTX_DN.divide(Decimal(-1), _D3) < Decimal("-0.33333333333333333333333333333333333333333333333333"), "ROUND_FLOOR negative check failed")
    ln15_exact_lo = 2 * atanh_poly_lb(Fraction(1, 5), 35)
    ln15_exact_hi = ln15_exact_lo + Fraction(2, 73 * (5 ** 73)) * Fraction(25, 24)
    old_prec = getcontext().prec
    try:
        getcontext().prec = 12
        ln15_lo, ln15_hi = _dec_ln_point_bounds(Decimal("1.5"))
    finally:
        getcontext().prec = old_prec
    require(ln15_lo <= _frac_to_dec_bounds(ln15_exact_lo)[0] and _frac_to_dec_bounds(ln15_exact_hi)[1] <= ln15_hi, "Directed-rounding ln(1.5) enclosure failed under prec=12")
    require(_CTX_UP.subtract(ln15_hi, ln15_lo) < Decimal("1e-45"), f"Directed-rounding ln(1.5) lost precision: width={ln15_hi - ln15_lo}")

    # Parse JSON floats directly as exact decimal strings (zero intermediate binary64 rounding!)
    data = json.loads(Path(cert_path).read_text(encoding="utf-8"), parse_float=str)
    r0_scale = Fraction(str(p.get("dual_r0_scale", 1)))
    dual_atom_scale = Fraction(str(p.get("dual_atom_scale", 1)))
    dual_cs_override = p.get("dual_cs_override", {})
    primal_cs_shift = Fraction(str(p.get("primal_cs_shift", 0)))
    primal_mass_shortfall = Fraction(str(p.get("primal_mass_shortfall", 0)))
    table2_ub_override = p.get("table2_ub_override", {})
    table3_diff_ub_override = p.get("table3_diff_ub_override", {})

    # Enforce exact canonical label key sets in JSON
    require(set(data["dual_multi_atom"].keys()) == set(CANONICAL_DUAL_CS.keys()), "Dual cert key set mismatch")
    require(set(data["primal_admissible"].keys()) == set(CANONICAL_PRIMAL_CS.keys()), "Primal cert key set mismatch")

    # 6a. Exact 50-digit outward-rounded verification of 1-atom quartic dual UBs for cs <= 0.90
    quartic_cases = [
        ("0.5", Fraction(1, 2), False, Fraction("0.000009"), Fraction("0.392700")),
        ("1/sqrt(3)", None, True, Fraction("0.000195"), Fraction("0.453470")),
        ("0.7", Fraction(7, 10), False, Fraction("0.003929"), Fraction("0.550354")),
        ("0.8", Fraction(4, 5), False, Fraction("0.019954"), Fraction("0.631913")),
        ("0.9", Fraction(9, 10), False, Fraction("0.077825"), Fraction("0.723141")),
    ]
    quartic_verified = {}
    quartic_pct_lo = {}
    for label, cs_fr, is_cft, u1_fr, u2_fr in quartic_cases:
        require(0 < u1_fr < u2_fr < 1, f"Invalid quartic (u1,u2) at {label}")
        t_fr = u1_fr * u2_fr
        B_fr = 4 * (u1_fr + u2_fr)
        K_fr = 1 + 2 * (u1_fr * u1_fr + 3 * u1_fr * u2_fr + u2_fr * u2_fr)
        t_lo, t_hi = _frac_to_dec_bounds(t_fr)
        r_tp1_lo, r_tp1_hi = _dec_sqrt_dn(_CTX_DN.add(t_lo, _D1)), _dec_sqrt_up(_CTX_UP.add(t_hi, _D1))
        r_t_lo, r_t_hi = _dec_sqrt_dn(t_lo), _dec_sqrt_up(t_hi)
        rts_hi = _CTX_UP.divide(_D1, _CTX_DN.add(r_tp1_lo, r_t_lo))
        s0_hi = _CTX_UP.multiply(rts_hi, rts_hi)
        u12_sq_lo = _frac_to_dec_bounds((u1_fr + u2_fr) ** 2)[0]
        w_lo = _CTX_DN.multiply(
            _D4,
            _CTX_DN.multiply(_CTX_DN.divide(_CTX_DN.subtract(_D1, s0_hi), _CTX_UP.add(_D1, s0_hi)), u12_sq_lo),
        )
        if is_cft:
            cs_lo = _CTX_DN.divide(_D1, _dec_sqrt_up(_D3))
            cs2_lo, cs2_hi = _frac_to_dec_bounds(Fraction(1, 3))
        else:
            cs_lo, _ = _frac_to_dec_bounds(cs_fr)
            cs2_lo, cs2_hi = _frac_to_dec_bounds(cs_fr * cs_fr)
        num_hi = _frac_to_dec_bounds(4 * K_fr + Fraction(4, 3))[1]
        B_lo, _ = _frac_to_dec_bounds(B_fr)
        phi_lo = _dec_phi_lo(s0_hi)
        D_ub = _CTX_UP.subtract(_CTX_UP.subtract(_CTX_UP.divide(num_hi, _PI_LO), _CTX_DN.multiply(cs_lo, B_lo)), _CTX_DN.multiply(w_lo, phi_lo))
        RG_ub = _CTX_UP.multiply(_D2, D_ub)
        hssw_lo = _CTX_DN.subtract(_CTX_DN.divide(_D32, _CTX_UP.multiply(_D3, _PI_HI)), _CTX_UP.multiply(_PI_HI, cs2_hi))
        hssw_hi = _CTX_UP.subtract(_CTX_UP.divide(_D32, _CTX_DN.multiply(_D3, _PI_LO)), _CTX_DN.multiply(_PI_LO, cs2_lo))
        require(RG_ub < hssw_lo, f"1-atom quartic UB not strictly below HSSW at {label}")
        pct_lo = _CTX_DN.divide(_CTX_DN.multiply(Decimal(100), _CTX_DN.subtract(hssw_lo, RG_ub)), hssw_hi)
        quartic_verified[label] = RG_ub
        quartic_pct_lo[label] = pct_lo

    # 6b. Independently verify ALL 4 multi-atom dual continuum UBs on [0, 1] via 50-digit outward-rounded worklist:
    # S(u) = (2/pi)*r0 + (2/pi)*sum r_j * u^2/(v_j^2+u^2) + 2*u^2 - B*u >= 0 for ALL u in [0, 1].
    dual_verified = {}
    dual_pct_lo = {}
    two_pi_lo = _CTX_DN.divide(_D2, _PI_HI)
    for label, entry in data["dual_multi_atom"].items():
        cs_fr = Fraction(str(dual_cs_override[label])) if label in dual_cs_override else Fraction(str(entry["cs"]))
        require(cs_fr == CANONICAL_DUAL_CS[label], f"Dual cert {label} cs mismatch: {cs_fr} != {CANONICAL_DUAL_CS[label]}")
        B_fr = Fraction(str(entry["B"]))
        r0_fr = Fraction(str(entry["r0"])) * r0_scale
        atoms_fr = [(Fraction(str(vj)), Fraction(str(rj)) * (dual_atom_scale if idx_a == 0 else 1)) for idx_a, (vj, rj) in enumerate(entry["atoms"])]
        require(B_fr > 0 and r0_fr > 0, f"Dual cert {label} must have B > 0 and r0 > 0 (got r0={r0_fr})")
        require(all(vj > 0 and rj > 0 for vj, rj in atoms_fr), f"Dual cert {label} invalid atoms")

        B_lo, B_hi = _frac_to_dec_bounds(B_fr)
        r0_lo, r0_hi = _frac_to_dec_bounds(r0_fr)
        c0_lo = _CTX_DN.multiply(two_pi_lo, r0_lo)
        v2_hi_list = [(_CTX_UP.multiply(_frac_to_dec_bounds(vj)[1], _frac_to_dec_bounds(vj)[1]), _frac_to_dec_bounds(rj)[0]) for vj, rj in atoms_fr]

        c0_hi = _CTX_UP.multiply(_CTX_UP.divide(_D2, _PI_LO), r0_hi)
        two_pi_hi = _CTX_UP.divide(_D2, _PI_LO)
        v2_lo_list = [(_CTX_DN.multiply(_frac_to_dec_bounds(vj)[0], _frac_to_dec_bounds(vj)[0]), _frac_to_dec_bounds(rj)[1]) for vj, rj in atoms_fr]

        # Localize fast decimal context methods for tight inner loops (still 100% directed-rounded at 50 digits)
        dn_add, dn_sub, dn_mul, dn_div = _CTX_DN.add, _CTX_DN.subtract, _CTX_DN.multiply, _CTX_DN.divide
        up_add, up_sub, up_mul, up_div = _CTX_UP.add, _CTX_UP.subtract, _CTX_UP.multiply, _CTX_UP.divide

        def eval_S_lb_dec(a, b):
            a2 = dn_mul(a, a)
            val = dn_add(c0_lo, dn_mul(_D2, a2))
            for v2_hi, rj_lo in v2_hi_list:
                val = dn_add(val, dn_mul(two_pi_lo, dn_mul(rj_lo, dn_div(a2, up_add(v2_hi, a2)))))
            return dn_sub(val, up_mul(B_hi, b))

        def eval_S_ub_point(u):
            u2 = up_mul(u, u)
            val = up_add(c0_hi, up_mul(_D2, u2))
            for v2_lo, rj_hi in v2_lo_list:
                val = up_add(val, up_mul(two_pi_hi, up_mul(rj_hi, up_div(u2, dn_add(v2_lo, u2)))))
            return up_sub(val, dn_mul(B_lo, u))

        pts = [_D0]
        for exp in range(-8, -1):
            for mult in (1, 2, 5):
                pts.append(Decimal(mult) * (Decimal(10) ** exp))
        for idx_p in range(1, 101):
            pts.append(Decimal(idx_p) / Decimal(100))
        pts = sorted(set(pts))
        pending = list(zip(pts[:-1], pts[1:]))
        certified_ivs = []
        for _ in range(28):
            nxt = []
            for a, b in pending:
                if eval_S_lb_dec(a, b) >= _D0:
                    certified_ivs.append((a, b))
                else:
                    m = dn_mul(dn_add(a, b), _DHALF)
                    require(eval_S_ub_point(m) >= _D0, f"Dual continuum enclosure failed: strict violation S({m}) < 0 at cs={label}")
                    require(m > a and m < b, f"Dual enclosure underflow at cs={label}, u={a}")
                    require(_CTX_DN.subtract(b, a) > Decimal("1e-16"), f"Dual continuum enclosure failed to close at cs={label}, u={a}")
                    nxt.append((a, m))
                    nxt.append((m, b))
            pending = nxt
            if not pending:
                break
        require(not pending, f"Dual continuum enclosure did not converge for cs={label}")
        certified_ivs.sort(key=lambda iv: iv[0])
        require(certified_ivs[0][0] == _D0 and certified_ivs[-1][1] == _D1, f"Dual partition endpoints wrong for cs={label}")
        for idx in range(len(certified_ivs) - 1):
            require(certified_ivs[idx][1] == certified_ivs[idx + 1][0], f"Dual partition gap for cs={label}")

        # Outward-rounded certified objective UB
        cs_lo, _ = _frac_to_dec_bounds(cs_fr)
        cs2_lo, cs2_hi = _frac_to_dec_bounds(cs_fr * cs_fr)
        acc_hi = _CTX_UP.subtract(_CTX_UP.divide(_D16, _CTX_DN.multiply(_D3, _PI_LO)), _CTX_DN.multiply(cs_lo, B_lo))
        acc_hi = _CTX_UP.add(acc_hi, _CTX_UP.multiply(_dec_g_stieltjes_up(Fraction(0)), r0_hi))
        for vj_fr, rj_fr in atoms_fr:
            _, rj_hi = _frac_to_dec_bounds(rj_fr)
            acc_hi = _CTX_UP.add(acc_hi, _CTX_UP.multiply(_dec_g_stieltjes_up(vj_fr), rj_hi))
        RG_ub = _CTX_UP.multiply(_D2, acc_hi)
        hssw_lo = _CTX_DN.subtract(_CTX_DN.divide(_D32, _CTX_UP.multiply(_D3, _PI_HI)), _CTX_UP.multiply(_PI_HI, cs2_hi))
        hssw_hi = _CTX_UP.subtract(_CTX_UP.divide(_D32, _CTX_DN.multiply(_D3, _PI_LO)), _CTX_DN.multiply(_PI_LO, cs2_lo))
        require(RG_ub < hssw_lo, f"Dual certified UB not tighter than HSSW at cs={label}: {RG_ub} >= {hssw_lo}")
        dual_verified[label] = RG_ub
        dual_pct_lo[label] = _CTX_DN.divide(_CTX_DN.multiply(Decimal(100), _CTX_DN.subtract(hssw_lo, RG_ub)), hssw_hi)
    # Explicit check on archival c_s=0.90 2-atom dual witness stated in Section 4.1
    require(dual_verified["0.9"] <= Decimal("0.798458"), f"Archival cs=0.90 2-atom dual UB exceeded 0.798458: {dual_verified['0.9']}")

    # 6c. Independently verify ALL 8 primal admissible continuum LBs on (0, infty) via exact Fraction unit mass
    # and 50-digit outward-rounded worklist:
    primal_verified = {}
    for label, entry in data["primal_admissible"].items():
        raw_atoms = [(Fraction(str(x)), Fraction(str(pw))) for x, pw in entry["atoms_xp"]]
        require(len(raw_atoms) >= 2 and raw_atoms[0][0] == 0 and raw_atoms[0][1] > 0, f"Primal {label} missing atom at x=0")
        require(all(0 <= x <= 1 and pw > 0 for x, pw in raw_atoms), f"Primal {label} invalid atoms")
        raw_sum = sum(pw for _, pw in raw_atoms)
        require(abs(raw_sum - 1) < Fraction(1, 10**11), f"Primal {label} raw weights do not sum to 1: {raw_sum}")
        # Exact unit-mass normalization: set p0 = 1 - sum_{i>=1} p_i EXACTLY in Fraction arithmetic!
        rest = raw_atoms[1:]
        p0_exact = Fraction(1) - sum(pw for _, pw in rest) - primal_mass_shortfall
        require(p0_exact > 0, f"Primal {label} non-positive exact p0")
        atoms_fr = [(Fraction(0), p0_exact)] + rest
        require(sum(pw for _, pw in atoms_fr) == Fraction(1), f"Primal {label} exact unit-mass check failed")

        entry_cs_fr = Fraction(str(entry["cs"]))
        if label == "1/sqrt(3)":
            require(entry_cs_fr > 0 and abs(entry_cs_fr * entry_cs_fr - Fraction(1, 3)) < Fraction(1, 10**15), f"Primal {label} cs mismatch: {entry_cs_fr}")
            cs_target_hi = _CTX_UP.add(_CTX_UP.divide(_D1, _dec_sqrt_dn(_D3)), _frac_to_dec_bounds(primal_cs_shift)[1])
        else:
            require(entry_cs_fr == CANONICAL_PRIMAL_CS[label], f"Primal {label} cs mismatch: {entry_cs_fr} != {CANONICAL_PRIMAL_CS[label]}")
            _, cs_target_hi = _frac_to_dec_bounds(CANONICAL_PRIMAL_CS[label] + primal_cs_shift)
        cs_sum_lo = _D0
        for x_fr, p_fr in atoms_fr:
            if x_fr > 0:
                x_lo, _ = _frac_to_dec_bounds(x_fr)
                p_lo, _ = _frac_to_dec_bounds(p_fr)
                cs_sum_lo = _CTX_DN.add(cs_sum_lo, _CTX_DN.multiply(_dec_sqrt_dn(x_lo), p_lo))
        cs_ach_lo = _CTX_DN.multiply(_CTX_DN.divide(_D4, _PI_HI), cs_sum_lo)
        require(cs_ach_lo >= cs_target_hi, f"Primal {label} infeasible c_s: {cs_ach_lo} < {cs_target_hi}")

        # Analytic origin (0, t_min]: (t/2)*ln(4/t + 2) is strictly increasing on (0, infty), <= p0 at t_min
        p0_lo, _ = _frac_to_dec_bounds(p0_exact)
        t_min_fr = Fraction(1, 10)
        for _ in range(80):
            t_lo, t_hi = _frac_to_dec_bounds(t_min_fr)
            arg_hi = _CTX_UP.add(_CTX_UP.divide(_D4, t_lo), _D2)
            _, ln_hi = _dec_ln_point_bounds(arg_hi)
            if _CTX_UP.multiply(_CTX_UP.divide(t_hi, _D2), ln_hi) <= p0_lo:
                break
            t_min_fr /= 2
        t_min_lo, t_min_hi = _frac_to_dec_bounds(t_min_fr)
        require(t_min_lo == t_min_hi, f"Primal {label} t_min not exact decimal")
        arg_hi = _CTX_UP.add(_CTX_UP.divide(_D4, t_min_lo), _D2)
        _, ln_hi = _dec_ln_point_bounds(arg_hi)
        require(_CTX_UP.multiply(_CTX_UP.divide(t_min_hi, _D2), ln_hi) <= p0_lo, f"Primal {label} origin tail failed")
        t_min = t_min_lo

        # Analytic infinity [t_max, infty): exact Fraction check gap_inf = 2/3 - sum x_i p_i > 0, t_max >= (8/15)/gap_inf
        mean_x_fr = sum(x_fr * p_fr for x_fr, p_fr in atoms_fr)
        gap_inf_fr = Fraction(2, 3) - mean_x_fr
        require(gap_inf_fr > 0, f"Primal {label} has beta_2 >= 0")
        t_max_int = int(Fraction(8, 15) / gap_inf_fr) + 2
        require(Fraction(8, 15) <= gap_inf_fr * t_max_int, f"Primal {label} infinity tail check failed")
        t_max = Decimal(t_max_int)

        atoms_dec = [(_frac_to_dec_bounds(x_fr)[1], _frac_to_dec_bounds(p_fr)[0]) for x_fr, p_fr in atoms_fr]

        def lhs_t_dn(b):
            acc = _D0
            for x_hi, p_lo in atoms_dec:
                acc = _CTX_DN.add(acc, _CTX_DN.divide(p_lo, _CTX_UP.add(b, x_hi)))
            return acc

        n0 = 200
        ratio = (float(t_max) / float(t_min)) ** (1.0 / n0)
        pts = [t_min]
        for idx_p in range(1, n0):
            v_dec = Decimal(f"{float(t_min) * (ratio ** idx_p):.6g}")
            if v_dec > pts[-1] and v_dec < t_max:
                pts.append(v_dec)
        pts.append(t_max)
        pending = list(zip(pts[:-1], pts[1:]))
        certified_ivs = []
        for _ in range(28):
            nxt = []
            for a, b in pending:
                if lhs_t_dn(b) >= _dec_rhs_primal_t_up(a):
                    certified_ivs.append((a, b))
                else:
                    m = _CTX_DN.multiply(_CTX_DN.add(a, b), _DHALF)
                    require(m > a and m < b, f"Primal enclosure underflow at cs={label}, t={a}")
                    require(_CTX_DN.subtract(b, a) > _CTX_UP.multiply(Decimal("1e-16"), max(_D1, a)), f"Primal continuum enclosure failed to close at cs={label}, t={a}")
                    nxt.append((a, m))
                    nxt.append((m, b))
            pending = nxt
            if not pending:
                break
        require(not pending, f"Primal continuum enclosure did not converge for cs={label}")
        certified_ivs.sort(key=lambda iv: iv[0])
        require(certified_ivs[0][0] == t_min and certified_ivs[-1][1] == t_max, f"Primal partition endpoints wrong for cs={label}")
        for idx in range(len(certified_ivs) - 1):
            require(certified_ivs[idx][1] == certified_ivs[idx + 1][0], f"Primal partition gap for cs={label}")

        # Outward-rounded primal LB: RG_lb = (8/pi) * (4/3 - 2*mean_x)
        coeff_fr = Fraction(4, 3) - 2 * mean_x_fr
        require(coeff_fr > 0, f"Primal {label} non-positive attenuation")
        coeff_lo, _ = _frac_to_dec_bounds(coeff_fr)
        RG_lb = _CTX_DN.multiply(_CTX_DN.divide(_D8, _PI_HI), coeff_lo)
        if label in dual_verified:
            require(RG_lb <= dual_verified[label], f"Bracket inverted at cs={label}: {RG_lb} > {dual_verified[label]}")
        if label in quartic_verified:
            require(RG_lb <= quartic_verified[label], f"Quartic bracket inverted at cs={label}: {RG_lb} > {quartic_verified[label]}")
        primal_verified[label] = RG_lb

    # 6d. Assert EVERY printed Table 2 outward-rounded Primal LB, Dual UB, and guaranteed >= tightening %!
    table2_printed = {
        # label: (printed_LB_down, printed_UB_up, printed_pct_down, ub_source)
        "0.5":       (Decimal("2.609821"), Decimal("2.609906"), Decimal("0.0000516"), "quartic"),
        "1/sqrt(3)": (Decimal("2.347944"), Decimal("2.348062"), Decimal("0.00196"),   "quartic"),
        "0.7":       (Decimal("1.854165"), Decimal("1.854327"), Decimal("0.086"),     "quartic"),
        "0.8":       (Decimal("1.373323"), Decimal("1.373550"), Decimal("0.804"),     "quartic"),
        "0.9":       (Decimal("0.798125"), Decimal("0.798451"), Decimal("6.13"),      "quartic"),
        "0.95":      (Decimal("0.452098"), Decimal("0.452960"), Decimal("19.11"),     "multi"),
        "0.99":      (Decimal("0.113216"), Decimal("0.114578"), Decimal("63.76"),     "multi"),
        "0.999":     (Decimal("0.013733"), Decimal("0.014759"), Decimal("94.32"),     "multi"),
    }
    for label, (pr_lb, pr_ub, pr_pct, src) in table2_printed.items():
        pr_ub_chk = Decimal(str(table2_ub_override[label])) if label in table2_ub_override else pr_ub
        cert_lb = primal_verified[label]
        cert_ub = quartic_verified[label] if src == "quartic" else dual_verified[label]
        cert_pct = quartic_pct_lo[label] if src == "quartic" else dual_pct_lo[label]
        require(pr_lb <= cert_lb, f"Table 2 printed LB not outward-rounded at {label}: {pr_lb} > {cert_lb}")
        require(cert_ub <= pr_ub_chk, f"Table 2 printed UB not outward-rounded at {label}: {cert_ub} > {pr_ub_chk}")
        require(pr_pct <= cert_pct, f"Table 2 printed >= pct overstated at {label}: {pr_pct}% > {cert_pct}%")

    # Also certify conformal c_s = 1/sqrt(3) relative-improvement upper endpoint <= 0.00695%
    cs2_cft_lo, cs2_cft_hi = _frac_to_dec_bounds(Fraction(1, 3))
    hssw_cft_lo = _CTX_DN.subtract(_CTX_DN.divide(_D32, _CTX_UP.multiply(_D3, _PI_HI)), _CTX_UP.multiply(_PI_HI, cs2_cft_hi))
    hssw_cft_hi = _CTX_UP.subtract(_CTX_UP.divide(_D32, _CTX_DN.multiply(_D3, _PI_LO)), _CTX_DN.multiply(_PI_LO, cs2_cft_lo))
    cft_pct_hi = _CTX_UP.divide(_CTX_UP.multiply(Decimal(100), _CTX_UP.subtract(hssw_cft_hi, primal_verified["1/sqrt(3)"])), hssw_cft_lo)
    require(cft_pct_hi <= Decimal("0.00695"), f"Conformal relative improvement UB exceeded 0.00695%: {cft_pct_hi}")

    # 6e. Exact c_s = 8/(3*pi) lower-boundary touch in (c_s, R^2 alpha_3) in exact Fraction arithmetic
    # Setting p = pi * c_s = 8/3 cancels pi identically: -(128 - 3 p (4 + 3 p)) / (9 (4 - p)) == -8/3
    p_touch = Fraction(8, 3)
    pi_a3_hssw_lo = -(128 - 3 * p_touch * (4 + 3 * p_touch)) / (9 * (4 - p_touch))
    require(pi_a3_hssw_lo == Fraction(-8, 3), f"c_s=8/(3*pi) exact Fraction lower touch mismatch: {pi_a3_hssw_lo}")

    # 6f. Cross-check of the exact negative-remainder kernel identity for H(t) (Theorem 3.2) in exact Fraction
    for (t_f, t0_f, x_f, x1_f) in [
        (Fraction(1, 10), Fraction(1, 25), Fraction(3, 10), Fraction(12, 25)),
        (Fraction(17, 10), Fraction(1, 4), Fraction(4, 5), Fraction(63, 100)),
    ]:
        lhs_f = (
            Fraction(1) / (t_f + x_f)
            - (t0_f * t0_f * (x1_f - x_f)) / (t_f * x1_f * ((t0_f + x_f) ** 2))
            - (((t0_f + x1_f) ** 2) * x_f) / ((t_f + x1_f) * x1_f * ((t0_f + x_f) ** 2))
        )
        pref_f = ((t_f - t0_f) ** 2) / (t_f * ((t_f + x1_f) ** 2))
        rhs_f = pref_f * (x_f * (x_f - x1_f) / ((t0_f + x_f) ** 2)) - pref_f * (x_f * ((x_f - x1_f) ** 2) / (((t0_f + x_f) ** 2) * (t_f + x_f)))
        require(lhs_f == rhs_f, f"Negative-remainder kernel exact Fraction mismatch: {lhs_f} != {rhs_f}")

    # 6g. 50-digit directed-rounding certification of M(0) (Eq. 22), lower edge -64/(15*pi),
    # and all 6 outward-rounded Table 3 diffusion upper bounds (via R^3 beta_4 <= lam * RD + J_lam(s0))
    m0_ub = _dec_diff_J_ub(Fraction(0), Fraction("0.6742197331"))
    require(m0_ub <= Decimal("1.1463286823"), f"50-digit M(0) UB exceeded 1.1463286823: {m0_ub}")
    # Dividing a negative numerator (-64) by a positive denominator (15*pi): to bound from BELOW
    # (more negative), use the SMALLEST positive denominator _CTX_DN.multiply(15, _PI_LO) and ROUND_FLOOR.
    b4_bot_lo = _CTX_DN.divide(Decimal(-64), _CTX_DN.multiply(Decimal(15), _PI_LO))
    require(b4_bot_lo >= Decimal("-1.3582"), f"50-digit lower edge below -1.3582: {b4_bot_lo}")

    def _certify_3x3_sh_RD_bounds(v1_fr, v2_fr, a_fr):
        """Certify exact 50-digit [RD_lo, RD_hi] for 3x3 SH diffusion directly from the exact rational
        cubic discriminant P(z) = c3*z^3 + c2*z^2 + c1*z + c0 via exact Fraction bisection of its
        unique real root z3 and Vieta's exact product identity |z1|^2 * z3 = -c0 / c3."""
        s2 = v1_fr * v1_fr + v2_fr * v2_fr
        p_c = -(1 + a_fr)
        c3 = -4 * (s2 ** 3)
        c2 = (p_c * p_c) * (s2 * s2) - 12 * a_fr * (s2 * s2) - 27 * ((a_fr * v1_fr * v1_fr) ** 2) - 18 * p_c * s2 * a_fr * v1_fr * v1_fr
        c1 = 2 * (p_c * p_c) * a_fr * s2 - 12 * (a_fr * a_fr) * s2 + 4 * (p_c ** 3) * a_fr * v1_fr * v1_fr - 18 * p_c * (a_fr * a_fr) * v1_fr * v1_fr
        c0 = (p_c * p_c) * (a_fr * a_fr) - 4 * (a_fr ** 3)
        require(c3 < 0 and c0 > 0, "3x3 SH cubic discriminant unexpected signs")
        # Exact cubic discriminant Delta_3 < 0 proves strictly 1 real root z3 and 1 complex conjugate pair (z1, conj(z1))
        disc3 = 18 * c3 * c2 * c1 * c0 - 4 * (c2 ** 3) * c0 + (c2 ** 2) * (c1 ** 2) - 4 * c3 * (c1 ** 3) - 27 * (c3 ** 2) * (c0 ** 2)
        require(disc3 < 0, f"3x3 SH cubic discriminant Delta_3 >= 0: {disc3}")

        def eval_cubic(z_fr):
            return ((c3 * z_fr + c2) * z_fr + c1) * z_fr + c0

        lo_fr, hi_fr = Fraction(0), Fraction(1)
        require(eval_cubic(lo_fr) > 0 and eval_cubic(hi_fr) < 0, "3x3 SH real root not bracketed in (0, 1)")
        for _ in range(150):
            mid_fr = (lo_fr + hi_fr) / 2
            if eval_cubic(mid_fr) > 0:
                lo_fr = mid_fr
            else:
                hi_fr = mid_fr
        # Vieta: |z1|^2 = (-c0 / c3) / z3, and check |z1| < z3 (i.e., (-c0/c3) < lo_fr^3)
        prod_fr = -c0 / c3
        require(prod_fr < lo_fr ** 3, "Complex conjugate pair is not strictly smaller in modulus than real root z3")
        z1_sq_lo, _ = _frac_to_dec_bounds(prod_fr / hi_fr)
        _, z1_sq_hi = _frac_to_dec_bounds(prod_fr / lo_fr)
        # R = (|z1|^2)^(1/4) = sqrt(sqrt(|z1|^2)), RD = R * v1^2
        r_lo = _dec_sqrt_dn(_dec_sqrt_dn(z1_sq_lo))
        r_hi = _dec_sqrt_up(_dec_sqrt_up(z1_sq_hi))
        v1_sq_lo, v1_sq_hi = _frac_to_dec_bounds(v1_fr * v1_fr)
        return _CTX_DN.multiply(r_lo, v1_sq_lo), _CTX_UP.multiply(r_hi, v1_sq_hi)

    # Table 3 diffusion models: (name, lam_fr, s0_fr, RD_lo, RD_hi, printed_ub_ceil4, printed_pct_dn)
    # For N=4 SYM shear, certify BOTH at the stated 4-digit reference coordinate |q_c|^2 = 2.224
    # AND over the GKST Eq. (89) enclosure [2.2239, 2.2241].
    rd_sym_lo = _CTX_DN.multiply(_DHALF, _dec_sqrt_dn(Decimal("2.2239")))
    rd_sym_hi = _CTX_UP.multiply(_DHALF, _dec_sqrt_up(Decimal("2.2241")))
    rd_sym_ref_lo = _CTX_DN.multiply(_DHALF, _dec_sqrt_dn(Decimal("2.224")))
    rd_rtac_lo = _CTX_DN.divide(_PI_LO, Decimal(6))
    rd_rtac_hi = _CTX_UP.divide(_PI_HI, Decimal(6))
    rd_sh1_lo, rd_sh1_hi = _certify_3x3_sh_RD_bounds(Fraction(3, 10), Fraction(19, 20), Fraction(1, 10))
    rd_sh2_lo, rd_sh2_hi = _certify_3x3_sh_RD_bounds(Fraction(1, 10), Fraction(99, 100), Fraction(1, 50))
    diff_t3_certs = [
        ("N=4 SYM shear",           Fraction("-0.96140767"), Fraction("0.8279442285"), rd_sym_lo,  rd_sym_hi,  Decimal("1.0206"), Decimal("0.55")),
        ("RTA charge (R=pi/2)",     Fraction("-0.12949592"), Fraction("0.6954008526"), rd_rtac_lo, rd_rtac_hi, Decimal("1.1444"), Decimal("2.4")),
        ("RTA shear (R=3/2)",       Fraction("0.98315026"),  Fraction("0.5211623999"), Decimal("0.3"), Decimal("0.3"), Decimal("1.0576"), Decimal("9.1")),
        ("MC shear (v=1)",          Fraction("-0.03058195"), Fraction("0.6792170115"), Decimal("0.5"), Decimal("0.5"), Decimal("1.1463"), Decimal("2.8")),
        ("3x3 SH (0.30,0.95,0.10)", Fraction("6.55146200"),  Fraction("0.1543996699"), rd_sh1_lo,  rd_sh1_hi,  Decimal("0.3776"), Decimal("59.9")),
        ("3x3 SH (0.10,0.99,0.02)", Fraction("29.75985940"), Fraction("0.0339827999"), rd_sh2_lo,  rd_sh2_hi,  Decimal("0.0844"), Decimal("90.6")),
    ]

    def _hssw_diff_bounds(rd_lo_d, rd_hi_d):
        # Paper Eq. (4) (HSSW Eq. (5)): f(RD) = 256/(90*pi) + (4/3)*RD - (pi/2)*RD^2 = 128/(45*pi) + RD*(4/3 - (pi/2)*RD).
        # Conservative outward-rounded interval extension over the monotonic terms of f(RD).
        def _pt_bounds(rd_a, rd_b):
            # lower bound at rd in [rd_a, rd_b] using monotonic pieces
            t1_lo = _CTX_DN.divide(Decimal(128), _CTX_UP.multiply(Decimal(45), _PI_HI))
            t1_hi = _CTX_UP.divide(Decimal(128), _CTX_DN.multiply(Decimal(45), _PI_LO))
            t2_lo = _CTX_DN.divide(_CTX_DN.multiply(_D4, rd_a), _D3)
            t2_hi = _CTX_UP.divide(_CTX_UP.multiply(_D4, rd_b), _D3)
            t3_lo = _CTX_DN.divide(_CTX_DN.multiply(_PI_LO, _CTX_DN.multiply(rd_a, rd_a)), _D2)
            t3_hi = _CTX_UP.divide(_CTX_UP.multiply(_PI_HI, _CTX_UP.multiply(rd_b, rd_b)), _D2)
            return _CTX_DN.subtract(_CTX_DN.add(t1_lo, t2_lo), t3_hi), _CTX_UP.subtract(_CTX_UP.add(t1_hi, t2_hi), t3_lo)

        return _pt_bounds(rd_lo_d, rd_hi_d)

    diff_t3_verified = {}
    for dname, lam_fr, s0_fr, rd_lo, rd_hi, pr_ub, pr_pct in diff_t3_certs:
        pr_ub_chk = Decimal(str(table3_diff_ub_override[dname])) if dname in table3_diff_ub_override else pr_ub
        j_ub = _dec_diff_J_ub(lam_fr, s0_fr)
        lam_lo, lam_hi = _frac_to_dec_bounds(lam_fr)
        # lam * RD upper bound: if lam >= 0 use lam_hi * rd_hi; if lam < 0 use lam_hi * rd_lo (since lam_hi < 0, smaller rd gives larger product!)
        prod_hi = _CTX_UP.multiply(lam_hi, rd_hi) if lam_fr >= 0 else _CTX_UP.multiply(lam_hi, rd_lo)
        b4_ub = _CTX_UP.add(prod_hi, j_ub)
        require(b4_ub <= pr_ub_chk, f"Table 3 diffusion UB not outward-rounded for {dname}: {b4_ub} > {pr_ub_chk}")
        h_lo, h_hi = _hssw_diff_bounds(rd_lo, rd_hi)
        pct_lo_t3 = _CTX_DN.divide(_CTX_DN.multiply(Decimal(100), _CTX_DN.subtract(h_lo, b4_ub)), h_hi)
        require(pct_lo_t3 >= pr_pct, f"Table 3 diffusion tightening % overstated for {dname}: {pr_pct}% > {pct_lo_t3}%")
        diff_t3_verified[dname] = b4_ub
    # Also explicitly check SYM at exact 2.224 reference coordinate
    j_sym = _dec_diff_J_ub(Fraction("-0.96140767"), Fraction("0.8279442285"))
    _, lam_sym_hi = _frac_to_dec_bounds(Fraction("-0.96140767"))
    require(_CTX_UP.add(_CTX_UP.multiply(lam_sym_hi, rd_sym_ref_lo), j_sym) <= Decimal("1.0206"), "SYM exact 2.224 UB failed")

    return {
        "dual_certified_ub": {k: float(v) for k, v in dual_verified.items()},
        "dual_certified_ub_dec": dual_verified,
        "quartic_certified_ub": {k: float(v) for k, v in quartic_verified.items()},
        "primal_certified_lb": {k: float(v) for k, v in primal_verified.items()},
        "primal_certified_lb_dec": primal_verified,
        "conformal_pct_interval": (quartic_pct_lo["1/sqrt(3)"], cft_pct_hi),
        "diff_m0_ub_dec": m0_ub,
        "diff_table3_ub_dec": diff_t3_verified,
    }


def run_all():
    results = {
        "suite_1_diffusion_primal_dual": check_suite_1_diffusion_primal_dual(),
        "suite_2_exact_rational_certs": check_suite_2_exact_rational_certs(),
        "suite_3_bottom_edge": check_suite_3_bottom_edge(),
        "suite_4_sound_quartic_and_global": check_suite_4_sound_quartic_and_global_bound(),
        "suite_5_physical_benchmarks": check_suite_5_physical_benchmarks(),
        "suite_6_certified_sound_brackets": check_suite_6_certified_sound_brackets_and_a3_touch(),
    }
    print("verify.py: ALL 6 SUITES VERIFIED CLEANLY (0 third-party deps, 0 bare asserts).")
    print(f"  Table 1 50-digit max duality gap       = {results['suite_1_diffusion_primal_dual']['table1_dec50_max_gap']}")
    print(f"  Unconditional diffusion max R^3*beta_4 = {results['suite_1_diffusion_primal_dual']['diffusion_rows'][2]['b4']:.10f} (50-digit UB <= {results['suite_6_certified_sound_brackets']['diff_m0_ub_dec'].quantize(Decimal('0.0000000001'), rounding=ROUND_CEILING)}, HSSW = {56/(15*PI):.10f})")
    print(f"  Exact small-D pinching constant        = {results['suite_1_diffusion_primal_dual']['pinch_const']:.10f}")
    print(f"  Global sound bound 2*(48*pi/5)^(1/3)   = {results['suite_4_sound_quartic_and_global']['global_gamma_const']:.10f}")
    d6 = results["suite_6_certified_sound_brackets"]["dual_certified_ub_dec"]
    p6 = results["suite_6_certified_sound_brackets"]["primal_certified_lb_dec"]
    q6 = Decimal("0.000001")
    print(
        "  Certified outward-rounded sound brackets: "
        f"c_s=0.95 [{p6['0.95'].quantize(q6, rounding=ROUND_FLOOR)}, {d6['0.95'].quantize(q6, rounding=ROUND_CEILING)}], "
        f"c_s=0.99 [{p6['0.99'].quantize(q6, rounding=ROUND_FLOOR)}, {d6['0.99'].quantize(q6, rounding=ROUND_CEILING)}], "
        f"c_s=0.999 [{p6['0.999'].quantize(q6, rounding=ROUND_FLOOR)}, {d6['0.999'].quantize(q6, rounding=ROUND_CEILING)}]"
    )
    return results


if __name__ == "__main__":
    run_all()
