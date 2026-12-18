#!/usr/bin/env python3
"""Optional reproducibility script for exploratory LP tables and Figures 1--2.

Clearly separated from the zero-dependency verification suite (`verify.py`), which
runs 6 suites in pure Python 3 stdlib (including 50-digit directed-rounding
certification of the Table 2 sound brackets, Table 3 diffusion upper bounds, and
exact rational/Lean-integer certificate checks). This script uses standard scientific
Python (`numpy`, `scipy`, `matplotlib`) to:

  1. Regenerate `fig1_diffusion_hydrohedron.pdf` (Theorem 3.2 exact boundary,
     real-axis stability profile, and physical diffusion benchmarks).
  2. Regenerate `fig2_sound_hydrohedron.pdf` (discretized LP curves for sound
     attenuation `(c_s, R Gamma_s)` and third-order dispersion `(c_s, R^2 alpha_3)`).
  3. Print the discretized LP tables reported in Table 2 (`LP Est.`), Section 5.1
     (`(c_s, R^2 alpha_3)` tightening at c_s in {0.90, 0.95, 0.99, 0.999}), and
     Conjecture 4.3 (`Delta(B)` bounded-kernel scaling across B in [4, 9] under
     explicit 1e-9 HiGHS feasibility tolerances).

Usage:
    python3 -B scripts/reproduce_lp_and_figures.py [--no-figures] [--output-dir DIR]
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, linprog


ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
HIGHS_OPTS = {
    "primal_feasibility_tolerance": 1e-9,
    "dual_feasibility_tolerance": 1e-9,
}


def phi_np(s: np.ndarray | float) -> np.ndarray:
    """Real-axis majorant Phi(s) = (2/pi) (1/sqrt(s) - sqrt(s)) arctanh(sqrt(s))."""
    s_arr = np.asarray(s, dtype=float)
    out = np.empty_like(s_arr)
    m0 = s_arr < 1e-12
    m1 = s_arr > 1.0 - 1e-12
    mid = ~(m0 | m1)
    out[m0] = (2.0 / np.pi) * (1.0 - (2.0 / 3.0) * s_arr[m0])
    out[m1] = 0.0
    rt = np.sqrt(s_arr[mid])
    out[mid] = (2.0 / np.pi) * (1.0 / rt - rt) * np.arctanh(rt)
    return out


def g_stieltjes_scalar(v: float) -> float:
    """Exact dual cost density g(v) = (8/pi^2) int_0^{pi/2} sin^3(th)/(v^2+sin^2(th)) dth."""
    if v == 0.0:
        return 8.0 / (np.pi * np.pi)
    if v > 12.0:
        # Convergent alternating Wallis expansion for large v (avoids cancellation)
        total = 0.0
        wallis = 2.0 / 3.0  # int_0^{pi/2} sin^3(th) dth
        v2 = v * v
        denom = v2
        sign = 1.0
        for m in range(12):
            total += sign * wallis / denom
            wallis *= (2 * m + 4) / (2 * m + 5)
            denom *= v2
            sign = -sign
        return (8.0 / (np.pi * np.pi)) * total
    r = math.sqrt(1.0 + v * v)
    return (8.0 / (np.pi * np.pi)) * (1.0 - (v * v / r) * math.log((1.0 + r) / v))


def diff_psi_and_J(lam: float, t: float) -> tuple[float, float, float]:
    """Closed-form evaluation of (Psi(t), J_lam(t), x1(t)) for Theorem 3.2.

    Uses exact Stieltjes integrals against d mu(x) = dx / (pi sqrt(1 - x)):
      I0(t) = int_0^1 dmu / (t + x) = (2/pi) ln((sqrt(1+t)+1)/sqrt(t)) / sqrt(1+t)
      I1(t) = int_0^1 dmu / (t + x)^2 = -I0'(t)
            = (2/pi) [ (1/(2 t (1+t))) + ln((sqrt(1+t)+1)/sqrt(t)) / (2 (1+t)^(3/2)) ]
    """
    x1 = (lam + 4.0 - 4.0 * t) / 8.0
    r = math.sqrt(1.0 + t)
    L = math.log((r + 1.0) / math.sqrt(t))
    # I0 = int dmu/(t+x), I1 = int dmu/(t+x)^2
    # Check: d/dt [ln((r+1)/sqrt(t)) / r] = (-1/(2 t r^2) - L / (2 r^3))
    I0 = (2.0 / np.pi) * (L / r)
    I1 = (1.0 / np.pi) * (1.0 / (t * (1.0 + t)) + L / ((1.0 + t) * r))
    mu0 = 2.0 / np.pi
    # int x/(t+x) dmu = mu0 - t * I0
    # int x/(t+x)^2 dmu = I0 - t * I1
    # int x^2/(t+x)^2 dmu = mu0 - 2 t I0 + t^2 I1
    int_x_over_sq = I0 - t * I1
    int_x2_over_sq = mu0 - 2.0 * t * I0 + (t * t) * I1
    psi = int_x2_over_sq - x1 * int_x_over_sq
    J_val = -16.0 * lam / (3.0 * np.pi) - 64.0 / (15.0 * np.pi) + 16.0 * ((t + x1) ** 2) * (mu0 - t * I0)
    return psi, J_val, x1


def solve_diff_point(lam: float) -> tuple[float, float, float, float, float, float]:
    """Solve unique stationary point Psi(t0) = 0 of Theorem 3.2 in pure scipy."""
    t_min = max(0.0, (lam - 4.0) / 4.0)
    t_max = (lam + 4.0) / 4.0
    eps = min(1e-9, 1e-4 * (t_max - t_min))
    t_hi = t_max - eps
    if t_min > 0.0:
        t_lo = t_min + eps
    else:
        # For -4 < lam <= 4, Psi(t) -> -inf logarithmically as t -> 0^+; descend until Psi(t_lo) < 0.
        t_lo = min(1e-8, 0.1 * t_hi)
        while diff_psi_and_J(lam, t_lo)[0] >= 0.0 and t_lo > 1e-250:
            t_lo *= 1e-4
    t0 = brentq(lambda tv: diff_psi_and_J(lam, tv)[0], t_lo, t_hi, xtol=1e-15, rtol=1e-13)
    s0 = (math.sqrt(t0 + 1.0) - math.sqrt(t0)) ** 2
    x1 = (lam + 4.0 - 4.0 * t0) / 8.0
    P0 = (1.0 + s0) / (1.0 - s0)
    cos_phi1 = 1.0 - 2.0 * x1
    P1 = (1.0 - s0 * s0) / (1.0 - 2.0 * s0 * cos_phi1 + s0 * s0)
    phi_s0 = float(phi_np(s0))
    c1p = (phi_s0 - (2.0 / np.pi) * P0) / (P1 - P0)
    c0p = (2.0 / np.pi) - c1p
    b2 = -4.0 / (3.0 * np.pi) - 2.0 * c0p - 2.0 * c1p * cos_phi1
    b4 = -4.0 / (15.0 * np.pi) - 2.0 * c0p - 2.0 * c1p * (8.0 * x1 * x1 - 8.0 * x1 + 1.0)
    return b2, b4, s0, x1, c0p, c1p


def solve_sound_and_a3_grid(cs_values: np.ndarray, n_u: int = 320, n_s: int = 320) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Solve discretized primal LPs on a clustered (u, s) grid for R Gamma_s and (c_s, R^2 alpha_3)."""
    t_u = np.linspace(0.0, 1.0, n_u)
    u_grid = np.sin(0.5 * np.pi * t_u) ** 2
    th_grid = np.arcsin(np.clip(u_grid, 0.0, 1.0))
    s1 = np.sin(th_grid)
    s3 = np.sin(3.0 * th_grid)
    cos2 = 1.0 - 2.0 * (u_grid ** 2)

    t_s = np.linspace(1e-4, 1.0 - 1e-4, n_s)
    s_grid = np.sin(0.5 * np.pi * t_s) ** 2
    P = (1.0 - s_grid[:, None] ** 2) / (
        (1.0 - s_grid[:, None]) ** 2 + 4.0 * s_grid[:, None] * (u_grid[None, :] ** 2)
    )
    phi_s = phi_np(s_grid)

    A_eq_a3 = np.vstack([
        np.ones((1, 3 * n_u)),
        np.hstack([(4.0 / np.pi) * s1[None, :], -(4.0 / np.pi) * s1[None, :], np.zeros((1, n_u))]),
    ])
    b2_row = -(4.0 / np.pi) * np.hstack([cos2[None, :], cos2[None, :], cos2[None, :]])
    A_ub_a3 = np.vstack([b2_row, -(2.0 / np.pi) * np.hstack([P, P, P])])
    b_ub_a3 = np.concatenate([[4.0 / (3.0 * np.pi)], -phi_s])
    c_a3 = np.concatenate([(4.0 / np.pi) * s3, -(4.0 / np.pi) * s3, np.zeros(n_u)])

    c_p = -(4.0 / np.pi) * cos2
    A_p_base = np.vstack([-(4.0 / np.pi) * u_grid[None, :], -(2.0 / np.pi) * P])
    A_eq_p = np.ones((1, n_u))
    b_eq_p = np.array([1.0])

    gamma_out = []
    a3_min_out = []
    a3_max_out = []
    for cs in cs_values:
        if cs >= 1.0 - 1e-12:
            gamma_out.append(0.0)
            a3_min_out.append(0.0)
            a3_max_out.append(0.0)
            continue
        b_p = np.concatenate([[-cs], -phi_s])
        rp = linprog(c_p, A_ub=A_p_base, b_ub=b_p, A_eq=A_eq_p, b_eq=b_eq_p, bounds=(0, None), method="highs", options=HIGHS_OPTS)
        if not rp.success:
            raise RuntimeError(f"Sound attenuation LP failed at c_s={cs}: {rp.message}")
        gamma_out.append(2.0 * (-rp.fun + 4.0 / (3.0 * np.pi)))

        b_eq = np.array([1.0, cs])
        r_lo = linprog(+c_a3, A_ub=A_ub_a3, b_ub=b_ub_a3, A_eq=A_eq_a3, b_eq=b_eq, bounds=(0, None), method="highs", options=HIGHS_OPTS)
        r_hi = linprog(-c_a3, A_ub=A_ub_a3, b_ub=b_ub_a3, A_eq=A_eq_a3, b_eq=b_eq, bounds=(0, None), method="highs", options=HIGHS_OPTS)
        if not (r_lo.success and r_hi.success):
            raise RuntimeError(f"a3 LP failed at c_s={cs}: lo={r_lo.message}, hi={r_hi.message}")
        a3_min_out.append(r_lo.fun)
        a3_max_out.append(-r_hi.fun)

    return np.array(gamma_out), np.array(a3_min_out), np.array(a3_max_out)


def solve_sound_dual_bounded_kernel(cs: float, n_v: int = 1200, n_u: int = 440) -> float:
    """Solve discretized dual LP of Eq. (29) with explicit r0 >= 0 atom and bounded kernel."""
    v_grid = np.unique(np.concatenate([
        np.geomspace(1e-7, 1e-2, n_v // 3),
        np.geomspace(1e-2, 1.0, n_v // 3),
        np.geomspace(1.0, 40.0, n_v - 2 * (n_v // 3)),
    ]))
    u_grid = np.unique(np.concatenate([
        np.geomspace(1e-6, 0.15, n_u // 2),
        np.linspace(0.15, 1.0, n_u - n_u // 2),
    ]))
    g_vec = np.array([g_stieltjes_scalar(float(v)) for v in v_grid])
    # Variables: [B, r0, s_1..s_M] where r_j = v_j * s_j (bounded kernel (2/pi)*u*v/(v^2+u^2))
    # Minimize: (1 - cs - 1) * B + g(0) * r0 + sum (v_j g(v_j)) s_j   [add 16/(3pi) afterward]
    # Note: D_s = 16/(3pi) - cs * B + g(0)*r0 + sum v_j g(v_j) s_j
    # Constraint: B - (2/pi)*(1/u)*r0 - (2/pi)*sum (u*v/(v^2+u^2)) s_j <= 2 u
    # Multiply by u to keep all entries O(1):
    # u * B - (2/pi) * r0 - (2/pi) * sum (u^2 * v / (v^2 + u^2)) s_j <= 2 u^2
    m_v = len(v_grid)
    c = np.empty(2 + m_v)
    c[0] = -cs
    c[1] = 8.0 / (np.pi * np.pi)
    c[2:] = g_vec * v_grid

    u_col = u_grid[:, None]
    v_row = v_grid[None, :]
    K_mat = (2.0 / np.pi) * (u_col * u_col * v_row) / (v_row * v_row + u_col * u_col)
    A_ub = np.hstack([u_col, np.full((len(u_grid), 1), -2.0 / np.pi), -K_mat])
    b_ub = 2.0 * (u_grid ** 2)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs", options=HIGHS_OPTS)
    if not res.success:
        raise RuntimeError(f"Bounded-kernel dual LP failed at c_s={cs}: {res.message}")
    return 2.0 * (16.0 / (3.0 * np.pi) + res.fun)


def compute_delta_B_table(B_values: list[float]) -> list[tuple[float, float, float, float]]:
    """Compute discretized Delta(B) via bounded-kernel Eq. (29) with explicit r0 >= 0 atom
    (1049 distinct positive v-nodes + r0 = 1050 variables, 749 distinct u-nodes)."""
    v_grid = np.unique(np.concatenate([
        np.geomspace(1e-7, 1e-1, 450),
        np.geomspace(1e-1, 35.0, 600),
    ]))
    u_grid = np.unique(np.concatenate([
        np.geomspace(1e-7, 0.2, 375),
        np.linspace(0.2, 1.0, 375),
    ]))
    g_vec = np.array([g_stieltjes_scalar(float(v)) for v in v_grid])
    # Variables: [r0, s_1..s_M] with r_j = v_j * s_j; constraint scaled by u:
    # (2/pi)*r0 + (2/pi)*sum (u^2 * v / (v^2+u^2)) s_j >= u * (B - 2 u)
    u_col = u_grid[:, None]
    v_row = v_grid[None, :]
    K_mat = (2.0 / np.pi) * (u_col * u_col * v_row) / (v_row * v_row + u_col * u_col)
    A_ub = np.hstack([np.full((len(u_grid), 1), -2.0 / np.pi), -K_mat])
    cost = np.concatenate([[8.0 / (np.pi * np.pi)], g_vec * v_grid])

    rows = []
    for B in B_values:
        b_ub = -u_grid * (B - 2.0 * u_grid)
        res = linprog(cost, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs", options=HIGHS_OPTS)
        if not res.success:
            raise RuntimeError(f"Delta(B) LP failed at B={B}: {res.message}")
        delta = 16.0 / (3.0 * np.pi) - B + res.fun
        norm = delta * math.exp(0.5 * np.pi * B) / B
        rows.append((B, delta, norm, float(res.x[0])))
    return rows


def hssw_a3_bounds(a: float) -> tuple[float, float]:
    """HSSW Eqs. (15)--(16) lower and upper bounds on R^2 alpha_3 at c_s = a."""
    hi = 4.0 / np.pi if a < 2.0 / np.pi else a * (3.0 - (np.pi ** 2 / 4.0) * (a ** 2))
    lo = (
        -4.0 / np.pi
        if a < 4.0 / (3.0 * np.pi)
        else -(128.0 - 3.0 * a * np.pi * (4.0 + 3.0 * np.pi * a)) / (9.0 * np.pi * (4.0 - np.pi * a))
    )
    return lo, hi


def generate_figures(output_dir: Path = FIG_DIR) -> None:
    """Regenerate Figures 1 and 2 as deterministic vector PDFs."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    output_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 11,
        "axes.titlesize": 11,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "lines.linewidth": 1.8,
    })
    pdf_meta = {"Creator": "", "Producer": "", "CreationDate": None}

    # --- Figure 1: Exact Diffusion Hydrohedron & Real-Axis Stability Profile ---
    lams = np.concatenate([
        np.linspace(-3.6, -1.0, 20),
        np.linspace(-0.9, 2.0, 25),
        np.geomspace(2.2, 400.0, 35),
    ])
    b2_exact, b4_exact = [], []
    for lam_f in lams:
        b2v, b4v, *_ = solve_diff_point(float(lam_f))
        b2_exact.append(b2v)
        b4_exact.append(b4v)
    b2_exact = np.array([-16.0 / (3.0 * np.pi)] + b2_exact + [0.0])
    b4_exact = np.array([-64.0 / (15.0 * np.pi)] + b4_exact + [0.0])

    b2_grid = np.linspace(-16.0 / (3.0 * np.pi), 0.0, 400)
    b4_hssw = (256.0 - 15.0 * np.pi * b2_grid * (8.0 + 3.0 * np.pi * b2_grid)) / (90.0 * np.pi)
    b4_bot = np.full_like(b2_grid, -64.0 / (15.0 * np.pi))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    ax1.fill_between(b2_exact, -64.0 / (15.0 * np.pi), b4_exact, color="#dbeafe", alpha=0.85, label="Exact full-disc region")
    b4_exact_interp = np.interp(b2_grid, b2_exact, b4_exact)
    ax1.fill_between(
        b2_grid, b4_exact_interp, b4_hssw, color="#fee2e2", alpha=0.85,
        hatch="///", edgecolor="#dc2626", linewidth=0.4, label="Excluded by real-axis stability",
    )
    ax1.plot(b2_grid, b4_hssw, "--", color="#b91c1c", lw=1.6, label="HSSW circle bound (Nat. Phys. 2024)")
    ax1.plot(b2_exact, b4_exact, "-", color="#1d4ed8", lw=2.2, label="Exact full-disc boundary (Thm. 3.2)")
    ax1.plot(b2_grid, b4_bot, "-", color="#1d4ed8", lw=1.8)
    ax1.plot([0.0, 0.0], [-64.0 / (15.0 * np.pi), 0.0], "-", color="#1d4ed8", lw=1.8)

    b2_small = np.linspace(-0.22, 0.0, 200)
    b4_asym = (64.0 / 5.0) * np.sqrt(2.0 / (21.0 * np.pi)) * np.sqrt(-b2_small)
    ax1.plot(b2_small, b4_asym, ":", color="#047857", lw=1.8, label=r"Small-$D$ law $\frac{64}{5}\sqrt{\frac{2}{21\pi}}\sqrt{RD}$")

    ax1.scatter([-0.74565], [-0.25443], marker="*", s=110, color="#7c3aed", zorder=6, label=r"$\mathcal{N}=4$ SYM shear")
    ax1.scatter([-0.30000], [+0.01929], marker="o", s=55, facecolors="none", edgecolors="#d97706", lw=1.8, zorder=6, label=r"Conformal RTA shear ($R=\frac{3}{2}$, $\beta_4>0$)")
    ax1.scatter([-0.52360], [-0.08613], marker="s", s=45, facecolors="none", edgecolors="#d97706", lw=1.5, zorder=6, label=r"Conformal RTA charge ($R=\frac{\pi}{2}$)")
    vs_mc = np.linspace(0.0, 1.0, 50)
    ax1.plot(-vs_mc / 2.0, -vs_mc / 8.0, "-", color="#059669", lw=2.0, zorder=5, label=r"Maxwell–Cattaneo shear ($v\in(0,1]$)")
    ax1.scatter([-0.02845, -0.00142], [0.02540, 0.00141], marker="^", s=50, color="#0f766e", zorder=6, label=r"Causal $3\times 3$ SH ($\beta_4>0$)")

    ax1.set_xlim(-1.78, 0.08)
    ax1.set_ylim(-1.48, 1.32)
    ax1.set_xlabel(r"$R\,\beta_2 = -R D$")
    ax1.set_ylabel(r"$R^3\,\beta_4$")
    ax1.set_title(r"(a) Exact Full-Disc Diffusion Hydrohedron $(R\beta_2, R^3\beta_4)$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", bbox_to_anchor=(0.98, 0.03), frameon=True, framealpha=0.95, ncol=1, fontsize=5.6, labelspacing=0.22, borderpad=0.28, handlelength=1.5)

    k_arr = np.linspace(0.001, 0.996, 600)
    s_arr = k_arr ** 2
    g_hssw = phi_np(s_arr) - (2.0 / np.pi) * (1.0 - s_arr ** 2) / (1.0 + s_arr ** 2)
    _, _, s0_0, x1_0, c0p_0, c1p_0 = solve_diff_point(0.0)
    cos1_0 = 1.0 - 2.0 * x1_0
    g_exact = (
        phi_np(s_arr)
        - c0p_0 * (1.0 + s_arr) / (1.0 - s_arr)
        - c1p_0 * (1.0 - s_arr ** 2) / (1.0 - 2.0 * s_arr * cos1_0 + s_arr ** 2)
    )

    ax2.axhline(0.0, color="black", lw=1.0, ls="-")
    ax2.fill_between(k_arr, 0.0, np.maximum(g_hssw, 0.0), color="#fecaca", alpha=0.8, label=r"Unstable region ($\operatorname{Im}\omega > 0$)")
    ax2.plot(k_arr, g_hssw, "--", color="#b91c1c", lw=2.0, label=r"HSSW max-$\beta_4$ saturator ($R^3\beta_4=\frac{56}{15\pi}$)")
    ax2.plot(k_arr, g_exact, "-", color="#1d4ed8", lw=2.2, label=r"Exact full-disc extremizer ($R^3\beta_4=1.14633$)")
    ax2.scatter([np.sqrt(s0_0)], [0.0], color="#1d4ed8", s=55, zorder=6)
    ax2.annotate(
        r"Tangent contact $k_0/R=\sqrt{s_0}\approx 0.821$", xy=(np.sqrt(s0_0), 0.0),
        xytext=(0.30, -0.17), arrowprops=dict(arrowstyle="->", color="#1d4ed8"), fontsize=8.5, color="#1d4ed8",
    )
    ax2.annotate(
        r"Peak instability $+0.0658$ at $0.894$", xy=(0.8942, 0.06576),
        xytext=(0.18, 0.095), arrowprops=dict(arrowstyle="->", color="#b91c1c"), fontsize=8.5, color="#b91c1c",
    )
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.32, 0.14)
    ax2.set_xlabel(r"Real momentum $k/R \in [0, 1)$")
    ax2.set_ylabel(r"$\operatorname{Im}\,\omega(k)/R$")
    ax2.set_title(r"(b) Real-Axis Linear Stability Profile Inside $|k| < R$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    plt.tight_layout()
    fig1_path = output_dir / "fig1_diffusion_hydrohedron.pdf"
    fig.savefig(fig1_path, bbox_inches="tight", metadata=pdf_meta)
    plt.close(fig)
    print(f"Saved {fig1_path}")

    # --- Figure 2: Sound Attenuation & Third-Order Dispersion ---
    cs_pts = np.concatenate([np.linspace(0.0, 0.85, 22), np.linspace(0.87, 0.99, 13), [0.995, 0.999, 1.0]])
    gamma_exact, a3_min_exact, a3_max_exact = solve_sound_and_a3_grid(cs_pts, n_u=320, n_s=320)

    cs_dense = np.linspace(0.0, 1.0, 300)
    gamma_hssw = 32.0 / (3.0 * np.pi) - np.pi * (cs_dense ** 2)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    ax1.fill_between(cs_pts, 0.0, gamma_exact, color="#dbeafe", alpha=0.85, label="Full-disc region (LP)")
    gamma_interp = np.interp(cs_dense, cs_pts, gamma_exact)
    ax1.fill_between(
        cs_dense, gamma_interp, gamma_hssw, color="#fee2e2", alpha=0.85,
        hatch="///", edgecolor="#dc2626", linewidth=0.4, label="Excluded by real-axis stability",
    )
    ax1.plot(cs_dense, gamma_hssw, "--", color="#b91c1c", lw=1.7, label=r"HSSW circle bound $\frac{32}{3\pi}-\pi c_s^2$")
    ax1.plot(cs_pts, gamma_exact, "-", color="#1d4ed8", lw=2.2, label=r"Full-disc bound $R\Gamma_s^{\max}(c_s)$ (LP)")

    cs_stiff = np.linspace(0.79, 1.0, 100)
    gamma_an_ub = 2.0 * ((48.0 * np.pi / 5.0) ** (1.0 / 3.0)) * ((1.0 - cs_stiff) ** (2.0 / 3.0))
    ax1.plot(cs_stiff, gamma_an_ub, ":", color="#047857", lw=1.8, label=r"Global bound $2(\frac{48\pi}{5})^{1/3}(1-c_s)^{2/3}$")

    ax1.scatter([1 / np.sqrt(3)], [2 * np.sqrt(2) / 3], marker="*", s=110, color="#7c3aed", zorder=6, label=r"$\mathcal{N}=4$ SYM sound")
    ax1.scatter([1 / np.sqrt(3)], [0.7410387 * 4.0 / 15.0], marker="o", s=55, facecolors="none", edgecolors="#d97706", lw=1.8, zorder=6, label=r"Conformal RTA sound (Taylor $R=0.7410$)")
    ax1.scatter([1 / np.sqrt(3)], [2 * 0.25328], marker="s", s=45, color="#059669", zorder=6, label=r"Conformal MIS sound (max)")
    ax1.scatter([1 / np.sqrt(3)], [2 * 0.07217], marker="^", s=50, color="#0f766e", zorder=6, label=r"Conformal BDNK sound ($a_1=a_2=8$)")
    vs_b = np.linspace(0.0, 0.999, 120)
    ax1.plot(vs_b, 1.0 - vs_b ** 2, "-.", color="#475569", lw=1.6, label=r"Boosted MC ($c_f=1$, $R\Gamma_s = 1-v^2$)")

    ax1.set_xlim(0.0, 1.03)
    ax1.set_ylim(0.0, 4.15)
    ax1.set_xlabel(r"Sound speed $c_s = \alpha_1$")
    ax1.set_ylabel(r"$R\,\Gamma_s = -2 R \beta_2$")
    ax1.set_title(r"(a) Full-Disc Sound Attenuation Bound $(c_s, R\Gamma_s)$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", bbox_to_anchor=(0.99, 0.99), frameon=True, framealpha=0.95, fontsize=6.4, labelspacing=0.28, borderpad=0.35, handlelength=1.7)

    a3_lo_hssw = np.array([hssw_a3_bounds(float(a))[0] for a in cs_dense])
    a3_hi_hssw = np.array([hssw_a3_bounds(float(a))[1] for a in cs_dense])
    ax2.fill_between(cs_pts, a3_min_exact, a3_max_exact, color="#dbeafe", alpha=0.85, label="Full-disc region (LP)")
    a3_max_interp = np.interp(cs_dense, cs_pts, a3_max_exact)
    a3_min_interp = np.interp(cs_dense, cs_pts, a3_min_exact)
    ax2.fill_between(
        cs_dense, a3_max_interp, a3_hi_hssw, color="#fee2e2", alpha=0.85,
        hatch="///", edgecolor="#dc2626", linewidth=0.4, label="Excluded by real-axis stability",
    )
    ax2.fill_between(
        cs_dense, a3_lo_hssw, a3_min_interp, color="#fee2e2", alpha=0.85,
        hatch="///", edgecolor="#dc2626", linewidth=0.4,
    )
    ax2.plot(cs_dense, a3_hi_hssw, "--", color="#b91c1c", lw=1.7, label="HSSW circle bound (Nat. Phys. 2024)")
    ax2.plot(cs_dense, a3_lo_hssw, "--", color="#b91c1c", lw=1.7)
    ax2.plot(cs_pts, a3_max_exact, "-", color="#1d4ed8", lw=2.2, label=r"Full-disc boundary (LP)")
    ax2.plot(cs_pts, a3_min_exact, "-", color="#1d4ed8", lw=2.2)
    ax2.scatter([1 / np.sqrt(3)], [2.0 * (3.0 - 2.0 * np.log(2.0)) / (6.0 * np.sqrt(3.0))], marker="*", s=110, color="#7c3aed", zorder=6, label=r"$\mathcal{N}=4$ SYM sound")
    ax2.scatter([1 / np.sqrt(3)], [-np.sqrt(3.0) / 384.0], marker="^", s=50, color="#0f766e", zorder=6, label=r"Conformal BDNK $(8,8)$ sound")

    ax2.set_xlim(0.0, 1.03)
    ax2.set_ylim(-1.45, 1.45)
    ax2.set_xlabel(r"Sound speed $c_s = \alpha_1$")
    ax2.set_ylabel(r"$R^2\,\alpha_3$")
    ax2.set_title(r"(b) Third-Order Sound Dispersion $(c_s, R^2\alpha_3)$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower left", bbox_to_anchor=(0.02, 0.08), frameon=True, framealpha=0.95, fontsize=6.6, labelspacing=0.30, borderpad=0.35, handlelength=1.7)

    plt.tight_layout()
    fig2_path = output_dir / "fig2_sound_hydrohedron.pdf"
    fig.savefig(fig2_path, bbox_inches="tight", metadata=pdf_meta)
    plt.close(fig)
    print(f"Saved {fig2_path}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Regenerate exploratory LP tables and Figures 1--2.")
    ap.add_argument("--no-figures", action="store_true", help="Skip regenerating PDF figures.")
    ap.add_argument(
        "--output-dir",
        type=Path,
        default=FIG_DIR,
        help="Output directory for regenerated PDF figures (default: paper/figures).",
    )
    args = ap.parse_args()

    print("=== 1. Table 2 Discretized LP Estimates (R Gamma_s^max, 1498x439 distinct (v,u) grid, tol=1e-9) ===")
    cs_table2 = np.array([0.5, 1.0 / np.sqrt(3.0), 0.7, 0.8, 0.9, 0.95, 0.99, 0.999])
    print(f"{'c_s':>10} | {'LP Est.':>10} | {'HSSW':>10} | {'LP Tightening'}")
    for cs in cs_table2:
        gval = solve_sound_dual_bounded_kernel(float(cs), n_v=1500, n_u=440)
        hssw = 32.0 / (3.0 * np.pi) - np.pi * (float(cs) ** 2)
        pct = 100.0 * (hssw - gval) / hssw
        print(f"{cs:10.6f} | {gval:10.6f} | {hssw:10.6f} | {pct:.5g}%")

    print("\n=== 2. Section 5.1 Third-Order Sound Cross-Section (c_s, R^2 alpha_3) on 320x320 Grid (tol=1e-9) ===")
    cs_a3 = np.array([0.90, 0.95, 0.99, 0.999])
    _, a3_lo, a3_hi = solve_sound_and_a3_grid(cs_a3, n_u=320, n_s=320)
    print(f"{'c_s':>6} | {'LP a3_min':>10} | {'HSSW min':>10} | {'LP a3_max':>10} | {'HSSW max':>10} | {'max ratio':>10}")
    for cs, lo, hi in zip(cs_a3, a3_lo, a3_hi):
        h_lo, h_hi = hssw_a3_bounds(float(cs))
        print(f"{cs:6.3f} | {lo:10.4f} | {h_lo:10.4f} | {hi:10.4f} | {h_hi:10.4f} | {h_hi / hi:9.2f}x")

    print("\n=== 3. Conjecture 4.3 Bounded-Kernel Delta(B) Scaling on 1049x749 Distinct (v,u) Grid (tol=1e-9) ===")
    B_vals = [4.0, 5.0, 6.0, 7.0, 8.0, 9.0]
    delta_rows = compute_delta_B_table(B_vals)
    print(f"{'B':>4} | {'Delta(B)':>14} | {'Delta*e^(pi B/2)/B':>18} | {'-d(ln Delta)/dB':>15} | {'pi/2 - 1/B_mid':>14}")
    prev = None
    for B, dval, norm, _r0 in delta_rows:
        if prev is not None:
            slope = -(math.log(dval) - math.log(prev[1])) / (B - prev[0])
            b_mid = 0.5 * (B + prev[0])
            pred = 0.5 * np.pi - 1.0 / b_mid
            slope_s, pred_s = f"{slope:15.5f}", f"{pred:14.5f}"
        else:
            slope_s, pred_s = f"{'---':>15}", f"{'---':>14}"
        print(f"{B:4.1f} | {dval:14.6e} | {norm:18.5f} | {slope_s} | {pred_s}")
        prev = (B, dval)

    if not args.no_figures:
        print("\n=== 4. Regenerating Vector PDF Figures ===")
        generate_figures(args.output_dir)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
