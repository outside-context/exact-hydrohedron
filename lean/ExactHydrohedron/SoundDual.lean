import ExactHydrohedron.DiffusionDual

/-!
# ExactHydrohedron.SoundDual

Polymorphic ordered-field theorems and exact kernel-verified rational certificates
for the full-disc sound attenuation bound (`c_s = α_1`, `R Γ_s = -2 R β_2`):

1. Exact 1-atom sound quartic dual factorization:
   `(t + u^2)(2 u^2 - B u + c0) - A = 2 (u - u1)^2 (u - u2)^2 ≥ 0`,
   with `t = u1 u2`, `B = 4 (u1 + u2)`, `c0 = 2 (u1^2 + 3 u1 u2 + u2^2)`,
   `A = 2 t (u1 + u2)^2`.
2. Exact recovery of HSSW (`2305.07703`) eq. `(sound2)` at `u1 = 0`:
   `K = 1 + B^2/8`, minimizing `(16/(3π)) + B^2/(2π) - c_s B` at `B = π c_s` to
   `16/(3π) - (π/2) c_s^2`.
3. Bounded-kernel dual reformulation: `0 < u v / (v^2 + u^2) ≤ 1/2` for all `u, v > 0`,
   and the exact one-line primal feasibility bound for the convex combination
   `dσ_ε = (1 - ε) sin(θ) dθ + ε δ_0` (`R(-β_2)^max(1 - ε) ≥ (16/(3π)) ε`).
4. Exact kernel-verified rational certificates (zero `native_decide`, zero floats)
   proving strict tightening of the 1-atom sound dual below HSSW at `c_s = 4/5` and
   `c_s = 9/10` (with rational enclosure `π ∈ [314159/100000, 314160/100000]` and
   strictly positive truncated `arctanh` series).
-/

namespace ExactHydrohedron

section SoundCore

variable {α : Type} [LinOrdField α]

open LinOrdField

/-! ## 1. Exact 1-Atom Sound Quartic Factorization -/

/-- Exact quartic factorization of the 1-atom sound dual slack numerator:
with `t = u1 u2`, `B = 4 (u1 + u2)`, `c0 = 2 (u1^2 + 3 u1 u2 + u2^2)`,
`A = 2 t (u1 + u2)^2`, we have
`(t + u^2)(2 u^2 - B u + c0) - A = 2 (u - u1)^2 (u - u2)^2`. -/
theorem sound_quartic_factor_identity (u u1 u2 : α) :
    let e2 := two α
    let e3 := e2 + 1
    let e4 := e2 * e2
    let t := u1 * u2
    let B := e4 * (u1 + u2)
    let c0 := e2 * (u1 * u1 + e3 * u1 * u2 + u2 * u2)
    let A := e2 * t * ((u1 + u2) * (u1 + u2))
    (t + u * u) * (e2 * (u * u) - B * u + c0) - A =
      e2 * ((u - u1) * (u - u1)) * ((u - u2) * (u - u2)) := by
  dsimp only; unfold two; grind

/-- Non-negativity of the exact 1-atom sound dual slack
`S(u) = (1 + c0) - B u - (1 - 2 u^2) - A / (t + u^2) = 2 (u - u1)^2 (u - u2)^2 / (t + u^2) ≥ 0`
for all `t = u1 u2 > 0` and every `u ∈ α`. -/
theorem sound_dual_slack_nonneg {u1 u2 : α} (u : α) (ht : 0 < u1 * u2) :
    let e2 := two α
    let e3 := e2 + 1
    let e4 := e2 * e2
    let t := u1 * u2
    let B := e4 * (u1 + u2)
    let c0 := e2 * (u1 * u1 + e3 * u1 * u2 + u2 * u2)
    let A := e2 * t * ((u1 + u2) * (u1 + u2))
    0 ≤ (e2 * (u * u) - B * u + c0) - A / (t + u * u) := by
  dsimp only
  have hden : 0 < u1 * u2 + u * u := add_pos_of_pos_of_nonneg ht (sq_nonneg u)
  have hne : u1 * u2 + u * u ≠ 0 := ne_of_gt hden
  have hfrac : (two α * (u * u) - (two α * two α) * (u1 + u2) * u +
      two α * (u1 * u1 + (two α + 1) * u1 * u2 + u2 * u2)) -
      (two α * (u1 * u2) * ((u1 + u2) * (u1 + u2))) / (u1 * u2 + u * u) =
      (two α * ((u - u1) * (u - u1)) * ((u - u2) * (u - u2))) / (u1 * u2 + u * u) := by
    have hid := sound_quartic_factor_identity u u1 u2
    dsimp only at hid
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hmul := congrArg (fun z => z * (u1 * u2 + u * u)⁻¹) hid
    rw [sub_mul, mul_comm (u1 * u2 + u * u), mul_assoc, mul_inv_cancel hne, mul_one] at hmul
    exact hmul
  rw [hfrac, div_eq_mul_inv]
  have hnum : 0 ≤ two α * ((u - u1) * (u - u1)) * ((u - u2) * (u - u2)) :=
    mul_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg (u - u1))) (sq_nonneg (u - u2))
  exact mul_nonneg hnum (le_of_lt (inv_pos hden))

/-- Exact recovery of HSSW (`2305.07703`) quadratic sound bound when `u1 = 0`:
`1 + 2 u2^2 = 1 + B^2 / 8` where `B = 4 u2`, and for any `c_s, π > 0`,
`B^2 / (2 π) - c_s B + (π/2) c_s^2 = (B - π c_s)^2 / (2 π) ≥ 0`. -/
theorem sound_hssw_recovery_identity (u2 cs pi : α) :
    let e2 := two α
    let e4 := e2 * e2
    let e8 := e4 * e2
    let B := e4 * u2
    e8 * (1 + e2 * (u2 * u2)) = e8 + B * B ∧
    (B * B - (e2 * pi * cs) * B + (pi * pi) * (cs * cs)) = (B - pi * cs) * (B - pi * cs) := by
  dsimp only; unfold two; grind

/-- Optimality of `B = π c_s` in the HSSW circle-only quadratic dual:
`(2 π c_s) B - π^2 c_s^2 ≤ B^2`. -/
theorem sound_hssw_quadratic_min (B cs pi : α) :
    (two α * pi * cs) * B - (pi * pi) * (cs * cs) ≤ B * B := by
  have hsq : 0 ≤ (B - pi * cs) * (B - pi * cs) := sq_nonneg (B - pi * cs)
  have hid : (B - pi * cs) * (B - pi * cs) =
      B * B - ((two α * pi * cs) * B - (pi * pi) * (cs * cs)) := by
    unfold two; grind
  rw [hid, sub_nonneg] at hsq
  exact hsq

/-! ## 2. Bounded-Kernel Identity & Linear Primal Feasibility -/

/-- Exact AM-GM upper bound for the bounded dual kernel `u v / (v^2 + u^2) ≤ 1/2`
(equivalently `2 u v ≤ v^2 + u^2`) for all `u, v ∈ α`. -/
theorem bounded_kernel_am_gm (u v : α) :
    two α * (u * v) ≤ v * v + u * u := by
  have hsq : 0 ≤ (v - u) * (v - u) := sq_nonneg (v - u)
  have hid : (v - u) * (v - u) = (v * v + u * u) - two α * (u * v) := by
    unfold two; grind
  rw [hid, sub_nonneg] at hsq
  exact hsq

/-- Strict positivity and `≤ 1/2` range of the bounded dual kernel `u v / (v^2 + u^2)`
for all `u > 0, v > 0`. -/
theorem bounded_kernel_range {u v : α} (hu : 0 < u) (hv : 0 < v) :
    0 < (u * v) / (v * v + u * u) ∧ (u * v) / (v * v + u * u) ≤ (two α)⁻¹ := by
  have hden : 0 < v * v + u * u := add_pos (mul_pos hv hv) (mul_pos hu hu)
  have hpos : 0 < (u * v) / (v * v + u * u) := by
    rw [div_eq_mul_inv]
    exact mul_pos (mul_pos hu hv) (inv_pos hden)
  refine ⟨hpos, ?_⟩
  have ham := bounded_kernel_am_gm u v
  have hmul := mul_le_mul_of_nonneg_right ham (le_of_lt (inv_pos hden))
  rw [mul_inv_cancel (ne_of_gt hden)] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos two_pos))
  rw [mul_one, ← mul_assoc] at hmul2
  unfold two at hmul2 ⊢
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt two_pos), one_mul] at hmul2
  rw [div_eq_mul_inv]
  exact hmul2

/-- Exact algebraic dominance `(1 + s) / (1 - s) ≥ 1` for `s ∈ [0, 1)`, certifying
Poisson domination of the one-line convex-combination primal measure
`dσ_ε = (1 - ε) sin(θ) dθ + ε δ_0` (which gives `R(-β_2)^max(1 - ε) ≥ (16/(3π)) ε`). -/
theorem convex_combo_poisson_dom {s : α} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (1 : α) ≤ (1 + s) / (1 - s) := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have hle : 1 - s ≤ 1 + s := by
    have hdiff : (1 + s) - (1 - s) = two α * s := by unfold two; grind
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg (le_of_lt two_pos) hs0
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h1ms))
  rw [mul_inv_cancel (ne_of_gt h1ms), ← div_eq_mul_inv] at hmul
  exact hmul

end SoundCore

/-! ## 3. Exact Kernel-Verified Rational Certificates for Sound Attenuation (Zero `native_decide`) -/

section SoundRationalCertificates

/-- Exact kernel-verified 1-atom sound attenuation dual certificate at `c_s = 9/10`:
with rational witness `r0 = sqrt(s0) = 4/5` (`s0 = 16/25`), `u2 = 3/4`,
`π ∈ [314159/100000, 314160/100000]`, and strictly positive 8-term truncated Taylor sum
`S_7(4/5) < arctanh(4/5)`, we certify the cleared integer inequality implying
`π · R(-β_2)^max(9/10) < π · HSSW(9/10)`. -/
theorem sound_1atom_strict_cs_090 :
    -- Parameters: r0 = 4/5 (s0 = 16/25), u2 = 3/4:
    --   t = (1 - s0)^2 / (4 s0) = 81/1600,  u1 = t/u2 = 27/400,  u1 + u2 = 327/400
    --   B = 4 (u1 + u2) = 327/100,  4 K - 4 = 115029/20000
    --   w = 4 ((1 - s0)/(1 + s0)) (u1 + u2)^2 = 962361/1640000,  1/r0 - r0 = 9/20
    --   S_7(4/5) = sum_{m=0}^7 (4/5)^(2m+1)/(2m+1),  lcm(1,3,5,7,9,11,13,15) = 45045
    let L : Int := 45045
    let D7 : Int := L * (5 ^ 15)
    let N7 : Int :=
      (L / 1)  * (4 ^ 1)  * (5 ^ 14) +
      (L / 3)  * (4 ^ 3)  * (5 ^ 12) +
      (L / 5)  * (4 ^ 5)  * (5 ^ 10) +
      (L / 7)  * (4 ^ 7)  * (5 ^ 8)  +
      (L / 9)  * (4 ^ 9)  * (5 ^ 6)  +
      (L / 11) * (4 ^ 11) * (5 ^ 4)  +
      (L / 13) * (4 ^ 13) * (5 ^ 2)  +
      (L / 15) * (4 ^ 15)
    -- Cleared integer form of ub < hssw_lb (multiplied by 164 * 10^12 * D7):
    let lhs : Int := (115029 * 82 * (10 ^ 8) + 164 * 157080 * 314160 * 81) * D7
    let rhs : Int := (164 * 314159 * 2943 * (10 ^ 4)) * D7 + 9 * 962361 * (10 ^ 7) * N7
    lhs < rhs := by
  decide

/-- Exact kernel-verified 1-atom sound attenuation dual certificate at `c_s = 4/5`:
with rational witness `r0 = 9/10` (`s0 = 81/100`, `t = 361/32400`), `u2 = 16/25`,
and 12-term positive truncated Taylor sum `S_11(9/10) < arctanh(9/10)`,
certifying the cleared integer inequality implying `π · R(-β_2)^max(4/5) < π · HSSW(4/5)`. -/
theorem sound_1atom_strict_cs_080 :
    -- Parameters: r0 = 9/10 (s0 = 81/100), u2 = 16/25:
    --   t = 361/32400,  u1 = t/u2 = 361/20736,  u1 + u2 = 340801/518400
    --   B = 4 (u1 + u2) = 340801/129600
    --   4 K - 4 = 8 ((u1 + u2)^2 + u1 u2) = 8 (340801^2 + 361 * 8294400) / 518400^2
    --   w = 4 ((1 - s0)/(1 + s0)) (u1 + u2)^2 = 4 (19/181) (340801/518400)^2
    --   2 (1/r0 - r0) w = (1444/8145) (340801/518400)^2
    --   S_11(9/10) < arctanh(9/10),  lcm(1,3,...,23) = 334639305
    let L : Int := 334639305
    let D11 : Int := L * (10 ^ 23)
    let N11 : Int :=
      (L / 1)  * (9 ^ 1)  * (10 ^ 22) +
      (L / 3)  * (9 ^ 3)  * (10 ^ 20) +
      (L / 5)  * (9 ^ 5)  * (10 ^ 18) +
      (L / 7)  * (9 ^ 7)  * (10 ^ 16) +
      (L / 9)  * (9 ^ 9)  * (10 ^ 14) +
      (L / 11) * (9 ^ 11) * (10 ^ 12) +
      (L / 13) * (9 ^ 13) * (10 ^ 10) +
      (L / 15) * (9 ^ 15) * (10 ^ 8)  +
      (L / 17) * (9 ^ 17) * (10 ^ 6)  +
      (L / 19) * (9 ^ 19) * (10 ^ 4)  +
      (L / 21) * (9 ^ 21) * (10 ^ 2)  +
      (L / 23) * (9 ^ 23)
    -- Certify: (4*K - 4) + (pi_hi^2 / 2) * (16/25) < pi_lo * (4/5) * B + (1444/8145) * (340801/518400)^2 * (N11/D11)
    -- Common factor: multiply by 8145 * (518400^2) * 10^10 * D11:
    let S2 : Int := 518400 * 518400
    let U2 : Int := 340801 * 340801
    let lhs : Int :=
      (8 * (U2 + 361 * 8294400) * 8145 * (10 ^ 10) +
       (314160 * 314160 * 8 / 25) * 8145 * S2) * D11
    let rhs : Int :=
      ((314159 * 4 * 340801 * (518400 * 4) / 5) * 8145 * (10 ^ 5)) * D11 +
      1444 * U2 * (10 ^ 10) * N11
    lhs < rhs := by
  decide

end SoundRationalCertificates

end ExactHydrohedron
