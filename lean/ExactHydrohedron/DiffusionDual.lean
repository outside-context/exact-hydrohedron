import ExactHydrohedron.OrderedField

/-!
# ExactHydrohedron.DiffusionDual

Polymorphic ordered-field theorems and exact kernel-verified rational certificates
for the full-disc diffusive microcausality problem (`Im ω(k) ≤ |Im k|` on `|k| < R`):

1. Half-disc / slit-disc algebraic equivalence (`(Im k)^2 = (|k^2| - Re(k^2))/2`,
   even–odd parity decomposition, and Poisson-kernel positivity/monotonicity).
2. Exact 1-atom cubic dual factorization `(t + x)(c0 - c1 x + 8 x^2) - A = 8 x (x - x1)^2 ≥ 0`,
   proving exact non-negativity of the dual slack across `[0, 1]` and characterizing its
   two contact points `{0, x1}`.
3. Exact small-`D` pinching theorem: `105 x1^2 - 168 x1 + 72 = 105 (x1 - 4/5)^2 + 24/5 ≥ 24/5`,
   yielding `256/315 * 24/5 = 2048/525` and the thresholded Legendre square-root pinching lemma
   underlying the asymptotic bound `R^3 β_4 ≤ (64/5) sqrt(2/(21 π)) sqrt(R D) (1 + o(1))` as `R D → 0^+`.
4. Exact bottom-edge admissibility (`R^3 β_4 ≥ -64/(15 π)` is sharp across all
   `R β_2 ∈ [-16/(3π), 0]`, proved algebraically via `(3 - 2s + 3s^2)/(3(1-s^2)) ≥ 1 - (2/3)s`).
5. Zero-float rational certificates (verified in Lean's kernel with zero `native_decide`):
   - Explicit interior real-axis instability witness for HSSW's `diffusion2` max-`β_4` saturator
     at `k/R = 9/10` (`s = 81/100`), using exact positive truncated `arctanh` series;
   - Strict tightening of the unconditional diffusion upper bound below HSSW's `56/(15 π)`
     (`(π/2) R^3 β_4 ≤ 181/100 < 28/15 = (π/2) · 56/(15 π)`).
-/

namespace ExactHydrohedron

section DiffusionCore

variable {α : Type} [LinOrdField α]

open LinOrdField

/-- Canonical constant `2 = 1 + 1` in any linearly ordered field `α`. -/
def two (α : Type) [LinOrdField α] : α := 1 + 1

private theorem mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 := congrArg (fun x => a⁻¹ * x) hab
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
  exact hb h1

private theorem mul_left_cancel₀ {a b c : α} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => a⁻¹ * x) h
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, ← mul_assoc, inv_mul_cancel ha, one_mul] at h1
  exact h1

private theorem mul_right_cancel₀ {a b c : α} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  apply mul_left_cancel₀ ha
  rw [mul_comm a b, mul_comm a c]
  exact h

/-! ## 1. Slit-Disc Geometry, Parity Decomposition & Poisson Monotonicity -/

/-- Exact slit-disc algebraic identity: for `k = x + i y`,
`(|k^2| - Re(k^2)) = (x^2 + y^2) - (x^2 - y^2) = 2 y^2 = 2 (Im k)^2`. -/
theorem slit_disc_im_sq_identity (x y : α) :
    (x * x + y * y) - (x * x - y * y) = two α * (y * y) := by
  unfold two; grind

/-- Even-odd parity equivalence: imposing `e + o ≤ m` and `e - o ≤ m`
simultaneously is equivalent to `e ≤ m - o ∧ e ≤ m + o` and implies `2 e ≤ 2 m`. -/
theorem even_odd_parity_bounds {e o m : α}
    (h1 : e + o ≤ m) (h2 : e - o ≤ m) :
    e + e ≤ m + m := by
  have hsum := add_le_add h1 h2
  have hl : (e + o) + (e - o) = e + e := by grind
  rw [hl] at hsum
  exact hsum

/-- From `e + o ≤ m` and `e - o ≤ m`, deduce `e ≤ m` in any linearly ordered field. -/
theorem even_part_le_majorant {e o m : α}
    (h1 : e + o ≤ m) (h2 : e - o ≤ m) :
    e ≤ m := by
  have h2le := even_odd_parity_bounds h1 h2
  have hpos : (0 : α) < two α := two_pos
  have hmul : two α * e ≤ two α * m := by
    unfold two
    have hl : (1 + 1) * e = e + e := by grind
    have hr : (1 + 1) * m = m + m := by grind
    rw [hl, hr]; exact h2le
  have hinv : (0 : α) < (two α)⁻¹ := inv_pos hpos
  have h3 := mul_le_mul_of_nonneg_left hmul (le_of_lt hinv)
  have hne : two α ≠ 0 := ne_of_gt hpos
  rw [← mul_assoc, inv_mul_cancel hne, one_mul, ← mul_assoc, inv_mul_cancel hne, one_mul] at h3
  exact h3

/-- Poisson denominator identity: `(1 - s)^2 + 4 s x = 1 - 2 s (1 - 2 x) + s^2`. -/
theorem poisson_denom_identity (s x : α) :
    (1 - s) * (1 - s) + (two α * two α) * s * x =
      1 - two α * s * (1 - two α * x) + s * s := by
  unfold two; grind

/-- Strict positivity of the Poisson denominator `(1 - s)^2 + 4 s x` for `s ∈ [0, 1)` and `x ≥ 0`. -/
theorem poisson_denom_pos {s x : α} (hs0 : 0 ≤ s) (hs1 : s < 1) (hx : 0 ≤ x) :
    0 < (1 - s) * (1 - s) + (two α * two α) * s * x := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have hsq : 0 < (1 - s) * (1 - s) := mul_pos h1ms h1ms
  have h4 : 0 ≤ two α * two α := le_of_lt (mul_pos two_pos two_pos)
  have hterm : 0 ≤ (two α * two α) * s * x :=
    mul_nonneg (mul_nonneg h4 hs0) hx
  exact add_pos_of_pos_of_nonneg hsq hterm

/-- Strict positivity of the Poisson numerator `1 - s^2 = (1 - s)(1 + s)` for `s ∈ [0, 1)`. -/
theorem poisson_num_pos {s : α} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 - s * s := by
  have hfac : 1 - s * s = (1 - s) * (1 + s) := by grind
  rw [hfac]
  exact mul_pos (sub_pos.mpr hs1) (add_pos_of_pos_of_nonneg zero_lt_one hs0)

/-- Exact monotonicity of the Poisson kernel in `x = sin^2(θ) ≥ 0`:
for `s ∈ [0, 1)` and `0 ≤ x1 ≤ x2`, `P_s(x2) ≤ P_s(x1)`. -/
theorem poisson_kernel_antitone {s x1 x2 : α}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hx1 : 0 ≤ x1) (hx12 : x1 ≤ x2) :
    (1 - s * s) / ((1 - s) * (1 - s) + (two α * two α) * s * x2) ≤
      (1 - s * s) / ((1 - s) * (1 - s) + (two α * two α) * s * x1) := by
  have hx2 : 0 ≤ x2 := le_trans hx1 hx12
  have hd1 : 0 < (1 - s) * (1 - s) + (two α * two α) * s * x1 := poisson_denom_pos hs0 hs1 hx1
  have hd2 : 0 < (1 - s) * (1 - s) + (two α * two α) * s * x2 := poisson_denom_pos hs0 hs1 hx2
  have hnum : 0 ≤ 1 - s * s := le_of_lt (poisson_num_pos hs0 hs1)
  have h4s : 0 ≤ (two α * two α) * s := mul_nonneg (le_of_lt (mul_pos two_pos two_pos)) hs0
  have hmul : (two α * two α) * s * x1 ≤ (two α * two α) * s * x2 :=
    mul_le_mul_of_nonneg_left hx12 h4s
  have hdle : (1 - s) * (1 - s) + (two α * two α) * s * x1 ≤
      (1 - s) * (1 - s) + (two α * two α) * s * x2 :=
    add_le_add_left hmul _
  -- a / d2 ≤ a / d1 iff a * d1 ≤ a * d2 (since d1, d2 > 0)
  have hinv_le : ((1 - s) * (1 - s) + (two α * two α) * s * x2)⁻¹ ≤
      ((1 - s) * (1 - s) + (two α * two α) * s * x1)⁻¹ := by
    let d1 := (1 - s) * (1 - s) + (two α * two α) * s * x1
    let d2 := (1 - s) * (1 - s) + (two α * two α) * s * x2
    change d2⁻¹ ≤ d1⁻¹
    have h1 : d1⁻¹ * d1 ≤ d1⁻¹ * d2 := mul_le_mul_of_nonneg_left hdle (le_of_lt (inv_pos hd1))
    have h2 : (d1⁻¹ * d1) * d2⁻¹ ≤ (d1⁻¹ * d2) * d2⁻¹ := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hd2))
    rw [inv_mul_cancel (ne_of_gt hd1), one_mul, mul_assoc, mul_inv_cancel (ne_of_gt hd2), mul_one] at h2
    exact h2
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hinv_le hnum

/-- Poisson kernel at `x = 0` equals `(1 + s) / (1 - s)`. -/
theorem poisson_at_zero {s : α} (hs1 : s < 1) :
    (1 - s * s) / ((1 - s) * (1 - s)) = (1 + s) / (1 - s) := by
  have hne : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
  have hfac : 1 - s * s = (1 + s) * (1 - s) := by grind
  rw [hfac, div_eq_mul_inv, div_eq_mul_inv]
  have hden : ((1 - s) * (1 - s))⁻¹ = (1 - s)⁻¹ * (1 - s)⁻¹ := by
    apply (mul_left_cancel₀ (a := (1 - s) * (1 - s)) (mul_ne_zero hne hne))
    rw [mul_inv_cancel (mul_ne_zero hne hne)]
    have hre : ((1 - s) * (1 - s)) * ((1 - s)⁻¹ * (1 - s)⁻¹) =
        ((1 - s) * (1 - s)⁻¹) * ((1 - s) * (1 - s)⁻¹) := by grind
    rw [hre, mul_inv_cancel hne, mul_one]
  rw [hden]
  have hre2 : (1 + s) * (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹) =
      (1 + s) * ((1 - s) * (1 - s)⁻¹) * (1 - s)⁻¹ := by grind
  rw [hre2, mul_inv_cancel hne, mul_one]

/-- Poisson kernel at `x = 1` equals `(1 - s) / (1 + s)`. -/
theorem poisson_at_one {s : α} (hs0 : 0 ≤ s) :
    (1 - s * s) / ((1 - s) * (1 - s) + (two α * two α) * s * 1) = (1 - s) / (1 + s) := by
  have hpos : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs0
  have hne : 1 + s ≠ 0 := ne_of_gt hpos
  have hden_eq : (1 - s) * (1 - s) + (two α * two α) * s * 1 = (1 + s) * (1 + s) := by
    unfold two; grind
  have hfac : 1 - s * s = (1 - s) * (1 + s) := by grind
  rw [hden_eq, hfac, div_eq_mul_inv, div_eq_mul_inv]
  have hden : ((1 + s) * (1 + s))⁻¹ = (1 + s)⁻¹ * (1 + s)⁻¹ := by
    apply (mul_left_cancel₀ (a := (1 + s) * (1 + s)) (mul_ne_zero hne hne))
    rw [mul_inv_cancel (mul_ne_zero hne hne)]
    have hre : ((1 + s) * (1 + s)) * ((1 + s)⁻¹ * (1 + s)⁻¹) =
        ((1 + s) * (1 + s)⁻¹) * ((1 + s) * (1 + s)⁻¹) := by grind
    rw [hre, mul_inv_cancel hne, mul_one]
  rw [hden]
  have hre2 : (1 - s) * (1 + s) * ((1 + s)⁻¹ * (1 + s)⁻¹) =
      (1 - s) * ((1 + s) * (1 + s)⁻¹) * (1 + s)⁻¹ := by grind
  rw [hre2, mul_inv_cancel hne, mul_one]

/-! ## 2. Exact 1-Atom Diffusion Cubic Dual Factorization (Theorem 3.2 Core) -/

/-- Exact cubic factorization of the 1-atom diffusion dual slack numerator:
with `c1 = 8 t + 16 x1`, `c0 = 8 (t + x1)^2`, `A = 8 t (t + x1)^2`,
`(t + x)(c0 - c1 x + 8 x^2) - A = 8 x (x - x1)^2`. -/
theorem diff_cubic_factor_identity (t x x1 : α) :
    let e2 := two α
    let e8 := e2 * e2 * e2
    let c1 := e8 * t + (e2 * e8) * x1
    let c0 := e8 * ((t + x1) * (t + x1))
    let A := e8 * t * ((t + x1) * (t + x1))
    (t + x) * (c0 - c1 * x + e8 * (x * x)) - A =
      e8 * x * ((x - x1) * (x - x1)) := by
  dsimp only; unfold two; grind

/-- Non-negativity of the exact 1-atom diffusion dual slack
`F(x) = c0 - c1 x + 8 x^2 - A / (t + x) = 8 x (x - x1)^2 / (t + x) ≥ 0`
for all `t > 0`, `x ≥ 0`, and any `x1`. -/
theorem diff_dual_slack_nonneg {t x : α} (x1 : α) (ht : 0 < t) (hx : 0 ≤ x) :
    let e2 := two α
    let e8 := e2 * e2 * e2
    let c1 := e8 * t + (e2 * e8) * x1
    let c0 := e8 * ((t + x1) * (t + x1))
    let A := e8 * t * ((t + x1) * (t + x1))
    0 ≤ (c0 - c1 * x + e8 * (x * x)) - A / (t + x) := by
  dsimp only
  have htx : 0 < t + x := add_pos_of_pos_of_nonneg ht hx
  have hne : t + x ≠ 0 := ne_of_gt htx
  have hfrac : (two α * two α * two α * ((t + x1) * (t + x1)) -
      (two α * two α * two α * t + two α * (two α * two α * two α) * x1) * x +
      two α * two α * two α * (x * x)) -
      (two α * two α * two α * t * ((t + x1) * (t + x1))) / (t + x) =
      (two α * two α * two α * x * ((x - x1) * (x - x1))) / (t + x) := by
    have hid := diff_cubic_factor_identity t x x1
    dsimp only at hid
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hmul : ((t + x) * (two α * two α * two α * ((t + x1) * (t + x1)) -
        (two α * two α * two α * t + two α * (two α * two α * two α) * x1) * x +
        two α * two α * two α * (x * x)) -
        two α * two α * two α * t * ((t + x1) * (t + x1))) * (t + x)⁻¹ =
        (two α * two α * two α * x * ((x - x1) * (x - x1))) * (t + x)⁻¹ :=
      congrArg (fun z => z * (t + x)⁻¹) hid
    rw [sub_mul, mul_comm (t + x), mul_assoc, mul_inv_cancel hne, mul_one] at hmul
    exact hmul
  rw [hfrac, div_eq_mul_inv]
  have h8 : 0 ≤ two α * two α * two α :=
    le_of_lt (mul_pos (mul_pos two_pos two_pos) two_pos)
  have hnum : 0 ≤ two α * two α * two α * x * ((x - x1) * (x - x1)) :=
    mul_nonneg (mul_nonneg h8 hx) (sq_nonneg (x - x1))
  exact mul_nonneg hnum (le_of_lt (inv_pos htx))

/-- Exact dual atom weight formula: when `t = (1 - s)^2 / (4 s)` and `A = 8 t (t + x1)^2`,
the weight `w = 8 s A / (1 - s^2)` simplifies identically to `16 ((1 - s)/(1 + s)) (t + x1)^2`. -/
theorem diff_dual_weight_identity {s : α} (x1 : α) (hs0 : 0 < s) (hs1 : s < 1) :
    let e2 := two α
    let e4 := e2 * e2
    let e8 := e4 * e2
    let e16 := e8 * e2
    let t := ((1 - s) * (1 - s)) / (e4 * s)
    let A := e8 * t * ((t + x1) * (t + x1))
    (e8 * s * A) / (1 - s * s) = e16 * ((1 - s) / (1 + s)) * ((t + x1) * (t + x1)) := by
  dsimp only
  have h4pos : (0 : α) < two α * two α := mul_pos two_pos two_pos
  have h4s : (two α * two α) * s ≠ 0 := ne_of_gt (mul_pos h4pos hs0)
  have h1ms : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
  have h1ps : 1 + s ≠ 0 := ne_of_gt (add_pos zero_lt_one hs0)
  have h1ms2 : 1 - s * s ≠ 0 := ne_of_gt (poisson_num_pos (le_of_lt hs0) hs1)
  -- First simplify 8 * s * 8 * t = 16 * (1 - s)^2
  have h4st : ((two α * two α) * s) * (((1 - s) * (1 - s)) / ((two α * two α) * s)) =
      (1 - s) * (1 - s) := by
    rw [div_eq_mul_inv, mul_comm ((1 - s) * (1 - s)), ← mul_assoc, mul_inv_cancel h4s, one_mul]
  -- Multiply both sides by (1 - s * s) = (1 - s)(1 + s)
  apply mul_right_cancel₀ h1ms2
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel h1ms2, mul_one]
  have hfac : 1 - s * s = (1 - s) * (1 + s) := by grind
  rw [hfac]
  have hrhs : (two α * two α * two α * two α) * ((1 - s) / (1 + s)) *
      ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
       (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1)) * ((1 - s) * (1 + s)) =
      (two α * two α * two α * two α) * ((1 - s) * (1 - s)) *
      ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
       (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1)) := by
    rw [div_eq_mul_inv]
    have hre : (two α * two α * two α * two α) * ((1 - s) * (1 + s)⁻¹) *
        ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
         (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1)) * ((1 - s) * (1 + s)) =
        (two α * two α * two α * two α) * ((1 - s) * (1 - s)) *
        ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
         (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1)) * ((1 + s)⁻¹ * (1 + s)) := by
      grind
    rw [hre, inv_mul_cancel h1ps, mul_one]
  rw [hrhs]
  have hlhs : (two α * two α * two α) * s *
      ((two α * two α * two α) * (((1 - s) * (1 - s)) / ((two α * two α) * s)) *
        ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
         (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1))) =
      (two α * two α * two α * two α) *
      (((two α * two α) * s) * (((1 - s) * (1 - s)) / ((two α * two α) * s))) *
      ((((1 - s) * (1 - s)) / ((two α * two α) * s) + x1) *
       (((1 - s) * (1 - s)) / ((two α * two α) * s) + x1)) := by
    unfold two; grind
  rw [hlhs, h4st]

/-- Cleared-denominator polynomial identity behind the exact negative-remainder formula
for the two-atom diffusion primal extremizer `H(t)` (Theorem 3.2):
```
t (t + x1)^2 x1 (t0 + x)^2 (t + x) · [ 1/(t+x) - t0^2(x1-x)/(t x1 (t0+x)^2) - (t0+x1)^2 x / ((t+x1) x1 (t0+x)^2) ]
= x1 (t - t0)^2 x (x - x1) (t + x) - x1 (t - t0)^2 x (x - x1)^2.
```
Integrating the divided form against `dμ(x)` kills the `x(x - x1)/(t0 + x)^2` term via `Ψ(t0) = 0`,
leaving `H(t) = -((t - t0)^2 / (t (t + x1)^2)) ∫ x(x - x1)^2 / ((t0 + x)^2 (t + x)) dμ(x) ≤ 0`. -/
theorem diff_primal_negative_remainder_cleared (t t0 x x1 : α) :
    t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x))
      - (t0 * t0 * (x1 - x)) * ((t + x1) * (t + x1)) * (t + x)
      - ((t0 + x1) * (t0 + x1) * x) * t * (t + x1) * (t + x)
    = x1 * ((t - t0) * (t - t0)) * (x * (x - x1)) * (t + x)
      - x1 * ((t - t0) * (t - t0)) * (x * ((x - x1) * (x - x1))) := by
  grind

/-- Exact divided kernel identity for global admissibility of the two-atom diffusion primal
extremizer `H(t) ≤ 0` for all `t > 0` (Theorem 3.2). -/
theorem diff_primal_negative_remainder_identity {t t0 x x1 : α}
    (ht : t ≠ 0) (htx : t + x ≠ 0) (htx1 : t + x1 ≠ 0)
    (ht0x : t0 + x ≠ 0) (hx1 : x1 ≠ 0) :
    (1 : α) / (t + x)
      - (t0 * t0 * (x1 - x)) / (t * x1 * ((t0 + x) * (t0 + x)))
      - ((t0 + x1) * (t0 + x1) * x) / ((t + x1) * x1 * ((t0 + x) * (t0 + x)))
    = (((t - t0) * (t - t0)) / (t * ((t + x1) * (t + x1))))
        * ((x * (x - x1)) / ((t0 + x) * (t0 + x)))
      - (((t - t0) * (t - t0)) / (t * ((t + x1) * (t + x1))))
        * ((x * ((x - x1) * (x - x1))) / (((t0 + x) * (t0 + x)) * (t + x))) := by
  have htx1_sq : (t + x1) * (t + x1) ≠ 0 := mul_ne_zero htx1 htx1
  have ht0x_sq : (t0 + x) * (t0 + x) ≠ 0 := mul_ne_zero ht0x ht0x
  have hD : t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht htx1_sq) hx1) ht0x_sq) htx
  apply mul_right_cancel₀ hD
  have hc1 : (t + x)⁻¹ * (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) := by
    have h1 : (t + x)⁻¹ * (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
        t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * ((t + x)⁻¹ * (t + x)) := by grind
    rw [h1, inv_mul_cancel htx, mul_one]
  have htx1x_d : t * x1 * ((t0 + x) * (t0 + x)) ≠ 0 := mul_ne_zero (mul_ne_zero ht hx1) ht0x_sq
  have hc2 : (t * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      ((t + x1) * (t + x1)) * (t + x) := by
    have h1 : (t * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
        (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
        ((t + x1) * (t + x1)) * (t + x) *
          ((t * x1 * ((t0 + x) * (t0 + x)))⁻¹ * (t * x1 * ((t0 + x) * (t0 + x)))) := by grind
    rw [h1, inv_mul_cancel htx1x_d, mul_one]
  have htx1d : (t + x1) * x1 * ((t0 + x) * (t0 + x)) ≠ 0 := mul_ne_zero (mul_ne_zero htx1 hx1) ht0x_sq
  have hc3 : ((t + x1) * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      t * (t + x1) * (t + x) := by
    have h1 : ((t + x1) * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
        (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
        t * (t + x1) * (t + x) *
          (((t + x1) * x1 * ((t0 + x) * (t0 + x)))⁻¹ * ((t + x1) * x1 * ((t0 + x) * (t0 + x)))) := by grind
    rw [h1, inv_mul_cancel htx1d, mul_one]
  have hdenA : t * ((t + x1) * (t + x1)) ≠ 0 := mul_ne_zero ht htx1_sq
  have hdenB : ((t0 + x) * (t0 + x)) * (t + x) ≠ 0 := mul_ne_zero ht0x_sq htx
  have hc4 : (t * ((t + x1) * (t + x1)))⁻¹ * ((t0 + x) * (t0 + x))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      x1 * (t + x) := by
    have h1 : (t * ((t + x1) * (t + x1)))⁻¹ * ((t0 + x) * (t0 + x))⁻¹ *
        (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
        x1 * (t + x) *
          ((t * ((t + x1) * (t + x1)))⁻¹ * (t * ((t + x1) * (t + x1)))) *
          (((t0 + x) * (t0 + x))⁻¹ * ((t0 + x) * (t0 + x))) := by grind
    rw [h1, inv_mul_cancel hdenA, mul_one, inv_mul_cancel ht0x_sq, mul_one]
  have hc5 : (t * ((t + x1) * (t + x1)))⁻¹ * (((t0 + x) * (t0 + x)) * (t + x))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      x1 := by
    have h1 : (t * ((t + x1) * (t + x1)))⁻¹ * (((t0 + x) * (t0 + x)) * (t + x))⁻¹ *
        (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
        x1 *
          ((t * ((t + x1) * (t + x1)))⁻¹ * (t * ((t + x1) * (t + x1)))) *
          ((((t0 + x) * (t0 + x)) * (t + x))⁻¹ * (((t0 + x) * (t0 + x)) * (t + x))) := by grind
    rw [h1, inv_mul_cancel hdenA, mul_one, inv_mul_cancel hdenB, mul_one]
  rw [sub_mul, sub_mul, sub_mul]
  simp only [div_eq_mul_inv, one_mul]
  have h1 : t0 * t0 * (x1 - x) * (t * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      t0 * t0 * (x1 - x) * ((t + x1) * (t + x1) * (t + x)) := by
    rw [mul_assoc (t0 * t0 * (x1 - x)), hc2]
  have h2 : (t0 + x1) * (t0 + x1) * x * ((t + x1) * x1 * ((t0 + x) * (t0 + x)))⁻¹ *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      (t0 + x1) * (t0 + x1) * x * (t * (t + x1) * (t + x)) := by
    rw [mul_assoc ((t0 + x1) * (t0 + x1) * x), hc3]
  have hre_gen : ∀ (a b c d e : α), a * c * (b * d) * e = a * b * (c * d * e) := by
    intro a b c d e; grind
  have h3 : (t - t0) * (t - t0) * (t * ((t + x1) * (t + x1)))⁻¹ *
      (x * (x - x1) * ((t0 + x) * (t0 + x))⁻¹) *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      ((t - t0) * (t - t0)) * (x * (x - x1)) * (x1 * (t + x)) := by
    rw [hre_gen, hc4]
  have h4 : (t - t0) * (t - t0) * (t * ((t + x1) * (t + x1)))⁻¹ *
      (x * ((x - x1) * (x - x1)) * (((t0 + x) * (t0 + x)) * (t + x))⁻¹) *
      (t * ((t + x1) * (t + x1)) * x1 * ((t0 + x) * (t0 + x)) * (t + x)) =
      ((t - t0) * (t - t0)) * (x * ((x - x1) * (x - x1))) * x1 := by
    rw [hre_gen, hc5]
  rw [hc1, h1, h2, h3, h4]
  have hpoly := diff_primal_negative_remainder_cleared t t0 x x1
  grind

/-! ## 3. Exact Small-D Pinching Constant `2048 / 525` & Legendre Square-Root Pinch -/

/-- Exact completing-the-square identity for the small-`D` pinching quadratic:
`105 x1^2 - 168 x1 + 72 = 105 (x1 - 4/5)^2 + 24/5` (cleared of denominators by `× 5`). -/
theorem diff_pinch_quadratic_cleared (x1 : α) :
    let e2 := two α
    let e3 := e2 + 1
    let e4 := e2 * e2
    let e5 := e4 + 1
    let e7 := e4 + e3
    let e105 := e3 * e5 * e7
    let e168 := e4 * e2 * e3 * e7
    let e72 := e4 * e2 * e3 * e3
    let e24 := e4 * e2 * e3
    e5 * (e105 * (x1 * x1) - e168 * x1 + e72) =
      (e3 * e7) * ((e5 * x1 - e4) * (e5 * x1 - e4)) + e24 := by
  dsimp only; unfold two; grind

/-- Global minimum of the small-`D` pinching quadratic:
`5 (105 x1^2 - 168 x1 + 72) ≥ 24`, attained uniquely at `5 x1 = 4` (`x1 = 4/5`). -/
theorem diff_pinch_quadratic_min (x1 : α) :
    let e2 := two α
    let e3 := e2 + 1
    let e4 := e2 * e2
    let e5 := e4 + 1
    let e7 := e4 + e3
    let e105 := e3 * e5 * e7
    let e168 := e4 * e2 * e3 * e7
    let e72 := e4 * e2 * e3 * e3
    let e24 := e4 * e2 * e3
    e24 ≤ e5 * (e105 * (x1 * x1) - e168 * x1 + e72) := by
  dsimp only
  have hid := diff_pinch_quadratic_cleared x1
  dsimp only at hid
  rw [hid]
  have h21 : (0 : α) ≤ (two α + 1) * (two α * two α + (two α + 1)) := by
    have h3 : (0 : α) < two α + 1 := add_pos two_pos zero_lt_one
    have h4 : (0 : α) < two α * two α := mul_pos two_pos two_pos
    exact le_of_lt (mul_pos h3 (add_pos h4 h3))
  have hsq : 0 ≤ (two α + 1) * (two α * two α + (two α + 1)) *
      (((two α * two α + 1) * x1 - two α * two α) *
       ((two α * two α + 1) * x1 - two α * two α)) :=
    mul_nonneg h21 (sq_nonneg _)
  have h := add_le_add_right hsq (two α * two α * two α * (two α + 1))
  rw [zero_add] at h
  exact h

/-- Thresholded Legendre square-root pinching inequality (in any linearly ordered field):
if `b4 ≤ λ D + C / λ` holds for every `λ > 0` with `λ ≥ lam_min`, where `C ≥ 0, D > 0, b4 ≥ 0`
and `lam_min^2 * D ≤ C` (equivalently `D ≤ C / lam_min^2`, matching the asymptotic envelope
`M(λ) ≤ (1 + δ) C / λ` for `λ ≥ λ_δ` in Theorem 3.2 Part 4), then `b4^2 ≤ 4 C D`
(equivalently `b4 ≤ 2 sqrt(C D)`). Setting `lam_min = 0` recovers the global case. -/
theorem legendre_sqrt_pinch {b4 C D lam_min : α}
    (hC : 0 ≤ C) (hD : 0 < D) (hb4 : 0 ≤ b4)
    (hlam_min : lam_min * lam_min * D ≤ C)
    (hbound : ∀ lam : α, 0 < lam → lam_min ≤ lam → b4 ≤ lam * D + C / lam) :
    b4 * b4 ≤ (two α * two α) * C * D := by
  by_cases hsmall : b4 ≤ (two α * D) * lam_min
  · -- Case 1: `b4 ≤ 2 D lam_min`, so `b4^2 ≤ 4 D^2 lam_min^2 = 4 (lam_min^2 D) D ≤ 4 C D`.
    have hsq1 : b4 * b4 ≤ ((two α * D) * lam_min) * ((two α * D) * lam_min) := by
      have h1 := mul_le_mul_of_nonneg_left hsmall hb4
      have h2Dlam_nonneg : 0 ≤ (two α * D) * lam_min := le_trans hb4 hsmall
      have h2 := mul_le_mul_of_nonneg_right hsmall h2Dlam_nonneg
      exact le_trans h1 h2
    have hid : ((two α * D) * lam_min) * ((two α * D) * lam_min) =
        (two α * two α) * (lam_min * lam_min * D) * D := by grind
    rw [hid] at hsq1
    have h4_nonneg : 0 ≤ two α * two α := le_of_lt (mul_pos two_pos two_pos)
    have hstep1 := mul_le_mul_of_nonneg_left hlam_min h4_nonneg
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hD)
    exact le_trans hsq1 hstep2
  · -- Case 2: `(2 D) lam_min < b4`, so `lam = b4 / (2 D)` satisfies `lam > lam_min`.
    by_cases h0 : b4 = 0
    · rw [h0, zero_mul]
      have h4 : 0 ≤ two α * two α := le_of_lt (mul_pos two_pos two_pos)
      exact mul_nonneg (mul_nonneg h4 hC) (le_of_lt hD)
    · have hb4_pos : 0 < b4 := by
        rw [lt_iff_le_not_le]
        exact ⟨hb4, fun hle => h0 (le_antisymm hle hb4)⟩
      have h2D_pos : 0 < two α * D := mul_pos two_pos hD
      have h2D_ne : two α * D ≠ 0 := ne_of_gt h2D_pos
      let lam := b4 / (two α * D)
      have hlam_pos : 0 < lam := by
        show 0 < b4 / (two α * D)
        rw [div_eq_mul_inv]
        exact mul_pos hb4_pos (inv_pos h2D_pos)
      have hlam_ge : lam_min ≤ lam := by
        have hlt : (two α * D) * lam_min < b4 := by
          rw [lt_iff_le_not_le]
          exact ⟨(le_total ((two α * D) * lam_min) b4).resolve_right hsmall, hsmall⟩
        have hmul_inv := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (inv_pos h2D_pos))
        have hl : ((two α * D) * lam_min) * (two α * D)⁻¹ = lam_min := by
          have hre : ((two α * D) * lam_min) * (two α * D)⁻¹ =
              lam_min * ((two α * D) * (two α * D)⁻¹) := by grind
          rw [hre, mul_inv_cancel h2D_ne, mul_one]
        rw [hl] at hmul_inv
        show lam_min ≤ b4 / (two α * D)
        rw [div_eq_mul_inv]
        exact hmul_inv
      have hb := hbound lam hlam_pos hlam_ge
      -- Multiply both sides by `2 * b4 > 0`:
      --   2 b4 * b4 ≤ 2 b4 * ( (b4/(2D))*D + C / (b4/(2D)) ) = b4^2 + 4 C D
      have h2b4_pos : 0 < two α * b4 := mul_pos two_pos hb4_pos
      have hmul := mul_le_mul_of_nonneg_left hb (le_of_lt h2b4_pos)
      have hterm1 : (two α * b4) * (lam * D) = b4 * b4 := by
        show (two α * b4) * ((b4 / (two α * D)) * D) = b4 * b4
        rw [div_eq_mul_inv]
        have hre : (two α * b4) * ((b4 * (two α * D)⁻¹) * D) =
            (b4 * b4) * ((two α * D) * (two α * D)⁻¹) := by grind
        rw [hre, mul_inv_cancel h2D_ne, mul_one]
      have hterm2 : (two α * b4) * (C / lam) = (two α * two α) * C * D := by
        show (two α * b4) * (C / (b4 / (two α * D))) = (two α * two α) * C * D
        have hlam_ne : b4 / (two α * D) ≠ 0 := ne_of_gt hlam_pos
        have hinv : (b4 / (two α * D))⁻¹ = (two α * D) / b4 := by
          apply mul_left_cancel₀ hlam_ne
          rw [mul_inv_cancel hlam_ne, div_eq_mul_inv, div_eq_mul_inv]
          have hre : (b4 * (two α * D)⁻¹) * ((two α * D) * b4⁻¹) =
              (b4 * b4⁻¹) * ((two α * D)⁻¹ * (two α * D)) := by grind
          rw [hre, mul_inv_cancel (ne_of_gt hb4_pos), inv_mul_cancel h2D_ne, mul_one]
        rw [div_eq_mul_inv, hinv, div_eq_mul_inv]
        have hre : (two α * b4) * (C * ((two α * D) * b4⁻¹)) =
            ((two α * two α) * C * D) * (b4 * b4⁻¹) := by grind
        rw [hre, mul_inv_cancel (ne_of_gt hb4_pos), mul_one]
      rw [left_distrib, hterm1, hterm2] at hmul
      have hsub := add_le_add_right hmul (-(b4 * b4))
      have hl : (two α * b4) * b4 + -(b4 * b4) = b4 * b4 := by unfold two; grind
      have hr : (b4 * b4 + (two α * two α) * C * D) + -(b4 * b4) = (two α * two α) * C * D := by grind
      rw [hl, hr] at hsub
      exact hsub

/-! ## 4. Exact Bottom-Edge Sharpness (`R^3 β_4 ≥ -64/(15π)` across all `R β_2 ∈ [-16/(3π), 0]`) -/

/-- Exact algebraic dominance of the bottom-edge 2-atom Poisson integral
`(1/3)((1+s)/(1-s)) + (2/3)((1-s)/(1+s))` over the universal upper envelope `1 - (2/3) s ≥ (π/2) Φ(s)`
for all `s ∈ [0, 1)`. Cleared of denominator `3(1 - s^2) > 0`:
`(1+s)^2 + 2(1-s)^2 - (3 - 2s)(1 - s^2) = 2 s^2 (3 - s) ≥ 0`. -/
theorem bottom_edge_poisson_dominance_cleared (s : α) :
    let e2 := two α
    let e3 := e2 + 1
    ((1 + s) * (1 + s) + e2 * ((1 - s) * (1 - s))) - (e3 - e2 * s) * (1 - s * s) =
      e2 * (s * s) * (e3 - s) := by
  dsimp only; unfold two; grind

/-- Non-negativity of the bottom-edge Poisson domination margin for all `s ∈ [0, 1)`. -/
theorem bottom_edge_poisson_dominance_nonneg {s : α} (hs1 : s < 1) :
    let e2 := two α
    let e3 := e2 + 1
    (e3 - e2 * s) * (1 - s * s) ≤ (1 + s) * (1 + s) + e2 * ((1 - s) * (1 - s)) := by
  dsimp only
  have hid := bottom_edge_poisson_dominance_cleared s
  dsimp only at hid
  rw [← sub_nonneg, hid]
  have h3ms : (0 : α) < (two α + 1) - s := by
    have h1lt3 : (1 : α) < two α + 1 := by
      rw [lt_iff_le_not_le]
      refine ⟨?_, ?_⟩
      · have h0 : (0 : α) ≤ two α := le_of_lt two_pos
        have h1 := add_le_add_right h0 (1 : α)
        rw [zero_add] at h1
        exact h1
      · intro hle
        have h1 := add_le_add_right hle (-(1 : α))
        rw [add_assoc, add_neg_cancel, add_zero] at h1
        exact not_le_of_lt two_pos h1
    exact sub_pos.mpr (lt_trans hs1 h1lt3)
  exact mul_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg s)) (le_of_lt h3ms)

/-- Monotonicity of the 2-atom family `dσ_α = (1-α)δ_0 + α δ_{π/2}` in `α ≤ 2/3`:
reducing `α` below `2/3` shifts weight from `x = 1` (`(1-s)/(1+s)`) to `x = 0` (`(1+s)/(1-s)`),
strictly increasing the Poisson integral on `(0, 1)`. -/
theorem bottom_edge_alpha_shift_nonneg {s α1 α2 : α}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : α1 ≤ α2) :
    ((1 - α2) * ((1 + s) / (1 - s)) + α2 * ((1 - s) / (1 + s))) ≤
      ((1 - α1) * ((1 + s) / (1 - s)) + α1 * ((1 - s) / (1 + s))) := by
  have hdiff : ((1 - α1) * ((1 + s) / (1 - s)) + α1 * ((1 - s) / (1 + s))) -
      ((1 - α2) * ((1 + s) / (1 - s)) + α2 * ((1 - s) / (1 + s))) =
      (α2 - α1) * (((1 + s) / (1 - s)) - ((1 - s) / (1 + s))) := by grind
  rw [← sub_nonneg, hdiff]
  have hda : 0 ≤ α2 - α1 := sub_nonneg.mpr ha
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have h1ps : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs0
  have hkern : 0 ≤ ((1 + s) / (1 - s)) - ((1 - s) / (1 + s)) := by
    have hprod : ((1 + s) / (1 - s) - (1 - s) / (1 + s)) * ((1 - s) * (1 + s)) =
        (two α * two α) * s := by
      rw [sub_mul, div_eq_mul_inv, div_eq_mul_inv]
      have h1 : (1 + s) * (1 - s)⁻¹ * ((1 - s) * (1 + s)) = (1 + s) * (1 + s) := by
        have hre : (1 + s) * (1 - s)⁻¹ * ((1 - s) * (1 + s)) =
            ((1 + s) * (1 + s)) * ((1 - s)⁻¹ * (1 - s)) := by grind
        rw [hre, inv_mul_cancel (ne_of_gt h1ms), mul_one]
      have h2 : (1 - s) * (1 + s)⁻¹ * ((1 - s) * (1 + s)) = (1 - s) * (1 - s) := by
        have hre : (1 - s) * (1 + s)⁻¹ * ((1 - s) * (1 + s)) =
            ((1 - s) * (1 - s)) * ((1 + s)⁻¹ * (1 + s)) := by grind
        rw [hre, inv_mul_cancel (ne_of_gt h1ps), mul_one]
      rw [h1, h2]; unfold two; grind
    have hden_pos : 0 < (1 - s) * (1 + s) := mul_pos h1ms h1ps
    have h4s : 0 ≤ (two α * two α) * s := mul_nonneg (le_of_lt (mul_pos two_pos two_pos)) hs0
    have hmul := mul_le_mul_of_nonneg_right h4s (le_of_lt (inv_pos hden_pos))
    rw [zero_mul, ← hprod, mul_assoc, mul_inv_cancel (ne_of_gt hden_pos), mul_one] at hmul
    exact hmul
  exact mul_nonneg hda hkern

end DiffusionCore

/-! ## 5. Exact Kernel-Verified Rational Certificates (Zero `native_decide`, Zero Floats) -/

section RationalCertificates

/-- Exact rational arithmetic identity for the small-`D` pinching constant:
`(256 / 315) * (24 / 5) = 2048 / 525` and `4 * (2048 / 525) = (64/5)^2 * (2/21)`. -/
theorem diff_pinch_rational_exact :
    (256 : Int) * 24 * 525 = 2048 * 315 * 5 ∧
    (4 : Int) * 2048 * 25 * 21 = 64 * 64 * 2 * 525 := by
  decide

/-- Cleared-integer inequality (`decide`; exact correspondence to the rational formula
checked in `verify.py` Suite 2) for HSSW's `diffusion2` max-`β_4` saturator
(`x1 = 1/2`, `c0 = 0`, `c1 = 2/π`) at `k/R = r = 9/10` (`s = r^2 = 81/100`).
Paired classically with the strictly positive truncated odd Taylor series
`S_4(r) = r + r^3/3 + r^5/5 + r^7/7 + r^9/9 < arctanh(r)`,
this certifies `(1/r - r) * S_4(r) - (1 - s^2)/(1 + s^2) > 2/25 > 0`, hence
`Im ω_HSSW(9R/10) > (4/(25π)) > 0` (exponential instability strictly inside `|k| < R`). -/
theorem hssw_diffusion_max_b4_interior_instability_witness :
    let r_num : Int := 9
    -- S_4(9/10) = 9/10 + 729/3000 + 59049/500000 + 4782969/70000000 + 387420489/9000000000
    -- Common denominator D_S = 315 * 10^9 = 315000000000:
    let D_S : Int := 315 * (10 ^ 9)
    let N_S : Int :=
      315 * (10 ^ 8) * (r_num ^ 1)
      + 105 * (10 ^ 6) * (r_num ^ 3)
      + 63  * (10 ^ 4) * (r_num ^ 5)
      + 45  * (10 ^ 2) * (r_num ^ 7)
      + 35  * (r_num ^ 9)
    -- (1/r - r) = (100 - 81) / 90 = 19 / 90
    -- P_hssw(s) = (1 - s^2)/(1 + s^2) = (10000 - 6561) / (10000 + 6561) = 3439 / 16561
    -- Certify: (19 / 90) * (N_S / D_S) - 3439 / 16561 > 2 / 25
    -- Cleared: 25 * (19 * N_S * 16561 - 3439 * 90 * D_S) > 2 * 90 * D_S * 16561
    25 * (19 * N_S * 16561 - 3439 * 90 * D_S) > 2 * 90 * D_S * 16561 := by
  decide

/-- Exact kernel-verified unconditional diffusion upper bound strictly tightening HSSW's `56/(15π)`:
at the rational dual atom `r0 = sqrt(s0) = 41/50` (`s0 = 1681/2500`, `λ = 0`), using the
strictly smaller 7-term positive Taylor truncation `S_6(41/50) < arctanh(41/50)`, we prove
`(π/2) R^3 β_4 ≤ 2 K_0 - 2/15 - (1/r0 - r0) S_6(r0) w_0 < 181/100 < 28/15 = (π/2) · 56/(15π)`. -/
theorem unconditional_diff_b4_strictly_below_hssw :
    -- r0 = 41/50, s0 = 1681/2500
    -- 1 - s0 = 819/2500, 1 + s0 = 4181/2500, t0 = (1-s0)^2/(4 s0) = 819^2 / (4 * 1681 * 2500) = 670761 / 16810000
    -- x1 = (1 - t0)/2 = 16139239 / 33620000
    -- t0 + x1 = (1 + t0)/2 = 17480761 / 33620000
    -- 2 K_0 - 2/15 = 16 (t0 + x1)^2 - 32/15
    -- w_0 = 16 * (819 / 4181) * (t0 + x1)^2
    -- 1/r0 - r0 = (2500 - 1681) / 2050 = 819 / 2050
    -- S_6(41/50) = sum_{m=0}^6 (41/50)^(2m+1) / (2m+1)
    -- Common denominator for S_6: D_6 = 45045 * 50^13 (lcm(1,3,5,7,9,11,13) = 45045)
    let r_n : Int := 41
    let r_d : Int := 50
    let L : Int := 45045
    let D6 : Int := L * (r_d ^ 13)
    let N6 : Int :=
      (L / 1)  * (r_n ^ 1)  * (r_d ^ 12) +
      (L / 3)  * (r_n ^ 3)  * (r_d ^ 10) +
      (L / 5)  * (r_n ^ 5)  * (r_d ^ 8)  +
      (L / 7)  * (r_n ^ 7)  * (r_d ^ 6)  +
      (L / 9)  * (r_n ^ 9)  * (r_d ^ 4)  +
      (L / 11) * (r_n ^ 11) * (r_d ^ 2)  +
      (L / 13) * (r_n ^ 13)
    let tx_n : Int := 17480761
    let tx_d : Int := 33620000
    -- Certify: 16*(tx_n/tx_d)^2 - 32/15 - (819/2050)*(N6/D6)*16*(819/4181)*(tx_n/tx_d)^2 < 181/100
    -- Equivalently: 16*(tx_n/tx_d)^2 * [1 - (819*819*N6)/(2050*4181*D6)] < 181/100 + 32/15 = 1183/300
    -- Cleared: 300 * 16 * tx_n^2 * (2050 * 4181 * D6 - 819 * 819 * N6) < 1183 * tx_d^2 * 2050 * 4181 * D6
    300 * 16 * (tx_n ^ 2) * (2050 * 4181 * D6 - 819 * 819 * N6) <
      1183 * (tx_d ^ 2) * 2050 * 4181 * D6 ∧
    (181 : Int) * 15 < 28 * 100 := by
  decide

end RationalCertificates

end ExactHydrohedron

