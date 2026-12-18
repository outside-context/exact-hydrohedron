# The Full-Disc Hydrohedron: Sharp Diffusion Bounds and Sound Attenuation Near the Light Cone

**Paper:** [paper/main.pdf](paper/main.pdf) · **Verifier:** Pure Python 3 stdlib (50-digit outward-rounded enclosures) · **License:** [MIT](LICENSE)

This archive characterizes full-disc microcausality $`\operatorname{Im}\omega(k) \le \lvert\operatorname{Im} k\rvert`$ on $`\lvert k\rvert < R`$ for analytic dissipative hydrodynamic branches, solves the exact 2D diffusion projection via two-node rational Gauss–Radau quadrature, and certifies two-sided sound attenuation brackets up to $`c_s = 0.999`$.

The proved global stiff-fluid bound $`O((1-c_s)^{2/3})`$ is not believed sharp against our proved $`\Omega(1-c_s)`$ lower bound and conjectured $`(1-c_s)\ln\frac{1}{1-c_s}`$ scaling. An auxiliary zero-dependency Lean 4 (`v4.36.0`) package checks ordered-field algebraic identities and five cleared-integer inequalities only; all analytic theorems are proved classically in [paper/main.pdf](paper/main.pdf).

![Exact full-disc diffusion hydrohedron and real-axis stability profile](assets/overview.png)

## Main Results

| Result | Summary | Paper & Checks |
|---|---|---|
| **Full-disc representation** | Full-disc microcausality iff probability measure $`d\sigma`$ and $`\lvert d\rho\rvert \le d\sigma`$ ($`d\rho(\{0\}) = 0`$) on $`[0,\pi/2]`$ give the exact moment formulas for $`(\beta_{2n}, \alpha_{2m+1})`$ and obey Poisson domination $`\frac{2}{\pi}\int P_s(2\theta)\,d\sigma \ge \Phi(s)`$. Recovers HSSW (`2305.07703`) and odd-gapless Pajer–Salehian (`2611.38176`). | Thm. 2.1, Rem. 2.2 · Paper |
| **Interior instability** | Any circle-only saturator supported away from $`0`$ violates linear stability strictly inside $`(-R, R)`$. | Prop. 3.1 · Paper (integer witness in Lean; Suite 2) |
| **Exact 2D diffusion region $`\mathcal{H}_{\mathrm{diff}}^{(2)}`$** | Sharp lower edge $`R^3\beta_4 \ge -\frac{64}{15\pi}`$ and zero-gap upper boundary via a 1-atom dual slack and 2-atom rational Gauss–Radau extremizer. Unconditional ceiling $`M(0) \le 1.1463286823`$ (exact $`1.1463286822\dots`$); small-$`D`$ coefficient $`\frac{64}{5}\sqrt{\frac{2}{21\pi}} \approx 2.22864`$. | Thm. 3.2, Rem. 3.3 · Paper (algebra in Lean; Suites 1–3, 6) |
| **Sound duality & stiff bound** | Continuum strong duality via Kneser–Fan/Sion minimax on $`[0,1]`$; 1-atom quartic certificate proves strict tightening on $`(0,1]`$; Stieltjes trial measure proves $`R\Gamma_s^{\max}(c_s) \le 2(\frac{48\pi}{5})^{1/3}(1-c_s)^{2/3} \to 0`$ (non-sharp vs. $`\Omega(1-c_s)`$ lower bound). | Thms. 4.1–4.2 · Paper (algebra in Lean; Suites 2, 4, 6) |
| **Continuum sound brackets (50-digit certified)** | Outward-rounded brackets: $`c_s = 1/\sqrt{3}`$ in $`[2.347944, 2.348062]`$ (certified improvement $`[0.00196\%, 0.00695\%]`$), $`c_s = 0.95`$ in $`[0.452098, 0.452960]`$, $`c_s = 0.99`$ in $`[0.113216, 0.114578]`$, $`c_s = 0.999`$ in $`[0.013733, 0.014759]`$ ($`\ge 94.32\%`$ below HSSW). | Table 2 · Suite 6 + `certs/sound_continuum_certificates.json` |
| **Lower-edge $`\alpha_3`$, conjecture & benchmarks** | Exact $`(c_s, R^2\alpha_3)`$ lower-boundary contact at $`c_s = \frac{8}{3\pi}`$ and strict tightening elsewhere; open logarithmic conjecture $`R\Gamma_s^{\max}(c_s) \sim \frac{4}{\pi}(1-c_s)\ln\frac{1}{1-c_s}`$; benchmarks across $`\mathcal{N}=4`$ SYM, RTA, MIS, Maxwell–Cattaneo, BDNK (`2612.02945`), and $`3\times 3`$ SH. | Prop. 5.1, Conj. 4.3, §5 · Suite 5 + `scripts/reproduce_lp_and_figures.py` |

Exact small-diffusivity pinching at the $`RD = 0`$ vertical facet of $`\mathcal{H}_{\mathrm{diff}}^{(2)}`$ (Theorem 3.2):

```math
\lim_{RD \to 0^+} \frac{\max\{R^3\beta_4 : (-RD, R^3\beta_4) \in \mathcal{H}_{\mathrm{diff}}^{(2)}\}}{\sqrt{RD}} = \frac{64}{5}\sqrt{\frac{2}{21\pi}}.
```

Global non-asymptotic stiff-fluid sound upper bound (Theorem 4.2, not believed sharp against our $`\Omega(1-c_s)`$ lower bound and Conjecture 4.3):

```math
R\,\Gamma_s^{\max}(c_s) \le 2\left(\frac{48\pi}{5}\right)^{1/3}(1 - c_s)^{2/3} \qquad (c_s \in [0, 1]).
```

## Quick Start / Reproduce

Zero-dependency verification requires only Python 3 (`verify.py`) and optionally Lean `v4.36.0` (`lean/`). Regenerating exploratory LP tables and figures additionally uses `numpy`, `scipy`, and `matplotlib`.

```bash
# 1. Verify archive checksums
sha256sum -c SHA256SUMS.txt

# 2. Run zero-dependency Python 3 stdlib verifier (6 suites) and negative controls
python3 -B -O verify.py
python3 -B -O test_verify_negative.py

# 3. Clean isolated Lean v4.36.0 algebraic-helper build and axiom gate (zero Mathlib deps)
cd lean && lake build

# 4. (Optional) Regenerate exploratory LP tables (Table 2, §5.1, Rem. 4.4) and Figures 1–2
cd .. && python3 -B scripts/reproduce_lp_and_figures.py --output-dir out_figs
```

Expected outcomes: `verify.py` passes all 6 suites (certifying $`M(0) \le 1.1463286823`$ and all Table 2–3 outward-rounded bounds); `test_verify_negative.py` rejects 29/29 injected faults plus the directed-rounding regression check; `cd lean && lake build` exits `0` in 12 jobs with `[AXIOM GATE PASSED]` (Lean build transcript archived in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)).

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figures/*.pdf` — LaTeX manuscript and 2 vector PDF figures.
- `assets/overview.png` — 150 DPI preview rendered from Figure 1.
- `lean/` — Auxiliary zero-dependency Lean `v4.36.0` package `ExactHydrohedron` (27 ordered-field identities + 5 cleared-integer inequalities + `RatQ`, `AxiomAudit.lean`).
- `verify.py`, `test_verify_negative.py` — Pure Python 3 stdlib 6-suite verifier (zero bare `assert`s) and 29+1 negative-control suite.
- `certs/sound_continuum_certificates.json` — Raw rational dual and primal witnesses (Suite 6 ignores summary metadata and recomputes every bound and gapless partition).
- `scripts/reproduce_lp_and_figures.py` — Optional `numpy`/`scipy`/`matplotlib` script (`--output-dir`) regenerating Figures 1–2 and exploratory LP tables under $`10^{-9}`$ HiGHS tolerances.
- `THEOREM_MAP.json` — Machine-readable mapping from every theorem, proposition, remark, and conjecture to classical steps, Lean helpers, verifier suites, and figures.
- `BUILD_RECEIPT.log`, `MANIFEST.json`, `SHA256SUMS.txt`, `LICENSE` — Lean build transcript, archive manifest, SHA-256 checksums, and MIT License.

## Verification Scope & Trust Boundary

Full theorem-by-theorem boundaries are recorded in [THEOREM_MAP.json](THEOREM_MAP.json) and Section 6 of [paper/main.pdf](paper/main.pdf):

- **Classical analytic proofs on paper (outside Lean):** Riesz–Herglotz representation and half-disc minimum principle (Thm. 2.1), circle-only and non-dissipative limit recovery (Rem. 2.2), logarithmic instability (Prop. 3.1), weak-$`*`$ compactness, Stieltjes unimodality, and small-$`D`$ asymptotics (Thm. 3.2), Kneser–Fan/Sion minimax duality (Thm. 4.1), Stieltjes global bound (Thm. 4.2), and $`(c_s, R^2\alpha_3)`$ lower-boundary strictness (Prop. 5.1).
- **Auxiliary Lean `v4.36.0` algebraic checks:** Certifies 27 ordered-field identities over `LinOrdField` (instantiated by `RatQ`; specialization to $`\mathbb{R}`$ is meta-level) and 5 zero-axiom cleared-integer inequalities (`decide`).
- **Lean-to-Python correspondence (`verify.py` Suite 2):** Cross-checks the cleared integer margins of the four analytic inequality certificates (`hssw_diffusion_max_b4_interior_instability_witness`, the primary conjunct of `unconditional_diff_b4_strictly_below_hssw`, `sound_1atom_strict_cs_090`, `sound_1atom_strict_cs_080`) against uncleared `Fraction` formulas; `diff_pinch_rational_exact` and $`181/100 < 28/15`$ are checked directly as cleared integer identities.
- **50-digit outward-rounded continuum enclosures (`verify.py` Suite 6):** Certifies every Table 2 bracket and conservative $`\ge`$ tightening (including conformal $`[0.00196\%, 0.00695\%]`$), $`M(0) \le 1.1463286823`$, exact $`c_s = \frac{8}{3\pi}`$ contact, and all six Table 3 diffusion bounds (Vieta-certified $`3\times 3`$ SH moduli; $`\mathcal{N}=4`$ SYM checked at $`\lvert\mathfrak{q}_c^{\mathrm{shear}}\rvert^2 = 2.224`$ and on $`[2.2239, 2.2241]`$).
- **Numerical checks & exploratory LPs:** `verify.py` Suites 1–5 reproduce Table 1 in 50-digit `decimal` and check RTA sound's cut crossing ($`K \approx 0.736745`$ vs. Taylor radius $`0.74104`$), BDNK $`(8,8)`$ $`\alpha_3 = -\frac{2}{3\sqrt{3}}`$, and polynomial branch continuation. Exploratory LPs (Table 2 `LP Est.`, §5.1, Rem. 4.4) are reproduced by `scripts/reproduce_lp_and_figures.py` outside formal certification.

## Citation & Provenance

```bibtex
@misc{whetstone2026full_disc_hydrohedron,
  author       = {Whetstone Math},
  title        = {The Full-Disc Hydrohedron: Sharp Diffusion Bounds and Sound Attenuation Near the Light Cone},
  year         = {2026},
  month        = dec,
  howpublished = {Preprint (companion archive exact-hydrohedron-v10)},
  note         = {Contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** Analytical derivations, manuscript drafting, the Lean 4 package (`ExactHydrohedron`), and the Python 3 scripts were produced primarily via AI-assisted workflows under human direction and oversight. Independent line-by-line human verification has not been performed; all claims rest on the proofs in [paper/main.pdf](paper/main.pdf) and the reproducible Lean 4 and rational certificates in this archive.

Released under the [MIT License](LICENSE).
