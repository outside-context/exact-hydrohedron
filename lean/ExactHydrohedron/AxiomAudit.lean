import Lean
import ExactHydrohedron.OrderedField
import ExactHydrohedron.DiffusionDual
import ExactHydrohedron.SoundDual

/-!
# ExactHydrohedron.AxiomAudit — Build-Time Transitive Axiom Gate

Verifies at compile time via `Lean.collectAxioms` that every designated audit target
and every non-internal declaration in `ExactHydrohedron.*` depends strictly on standard
Lean 4 foundational axioms `[propext, Classical.choice, Quot.sound]` — with **0 `sorryAx`**,
**0 `Lean.ofReduceBool`** (no `native_decide`), and **0 custom `axiom`s**.
-/

#print axioms ExactHydrohedron.RatQ.instLinOrdFieldRatQ
#print axioms ExactHydrohedron.slit_disc_im_sq_identity
#print axioms ExactHydrohedron.even_odd_parity_bounds
#print axioms ExactHydrohedron.even_part_le_majorant
#print axioms ExactHydrohedron.poisson_denom_identity
#print axioms ExactHydrohedron.poisson_denom_pos
#print axioms ExactHydrohedron.poisson_num_pos
#print axioms ExactHydrohedron.poisson_kernel_antitone
#print axioms ExactHydrohedron.poisson_at_zero
#print axioms ExactHydrohedron.poisson_at_one
#print axioms ExactHydrohedron.diff_cubic_factor_identity
#print axioms ExactHydrohedron.diff_dual_slack_nonneg
#print axioms ExactHydrohedron.diff_dual_weight_identity
#print axioms ExactHydrohedron.diff_primal_negative_remainder_cleared
#print axioms ExactHydrohedron.diff_primal_negative_remainder_identity
#print axioms ExactHydrohedron.diff_pinch_quadratic_cleared
#print axioms ExactHydrohedron.diff_pinch_quadratic_min
#print axioms ExactHydrohedron.legendre_sqrt_pinch
#print axioms ExactHydrohedron.bottom_edge_poisson_dominance_cleared
#print axioms ExactHydrohedron.bottom_edge_poisson_dominance_nonneg
#print axioms ExactHydrohedron.bottom_edge_alpha_shift_nonneg
#print axioms ExactHydrohedron.diff_pinch_rational_exact
#print axioms ExactHydrohedron.hssw_diffusion_max_b4_interior_instability_witness
#print axioms ExactHydrohedron.unconditional_diff_b4_strictly_below_hssw
#print axioms ExactHydrohedron.sound_quartic_factor_identity
#print axioms ExactHydrohedron.sound_dual_slack_nonneg
#print axioms ExactHydrohedron.sound_hssw_recovery_identity
#print axioms ExactHydrohedron.sound_hssw_quadratic_min
#print axioms ExactHydrohedron.bounded_kernel_am_gm
#print axioms ExactHydrohedron.bounded_kernel_range
#print axioms ExactHydrohedron.convex_combo_poisson_dom
#print axioms ExactHydrohedron.sound_1atom_strict_cs_090
#print axioms ExactHydrohedron.sound_1atom_strict_cs_080

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `ExactHydrohedron.RatQ.instLinOrdFieldRatQ,
    `ExactHydrohedron.slit_disc_im_sq_identity,
    `ExactHydrohedron.even_odd_parity_bounds,
    `ExactHydrohedron.even_part_le_majorant,
    `ExactHydrohedron.poisson_denom_identity,
    `ExactHydrohedron.poisson_denom_pos,
    `ExactHydrohedron.poisson_num_pos,
    `ExactHydrohedron.poisson_kernel_antitone,
    `ExactHydrohedron.poisson_at_zero,
    `ExactHydrohedron.poisson_at_one,
    `ExactHydrohedron.diff_cubic_factor_identity,
    `ExactHydrohedron.diff_dual_slack_nonneg,
    `ExactHydrohedron.diff_dual_weight_identity,
    `ExactHydrohedron.diff_primal_negative_remainder_cleared,
    `ExactHydrohedron.diff_primal_negative_remainder_identity,
    `ExactHydrohedron.diff_pinch_quadratic_cleared,
    `ExactHydrohedron.diff_pinch_quadratic_min,
    `ExactHydrohedron.legendre_sqrt_pinch,
    `ExactHydrohedron.bottom_edge_poisson_dominance_cleared,
    `ExactHydrohedron.bottom_edge_poisson_dominance_nonneg,
    `ExactHydrohedron.bottom_edge_alpha_shift_nonneg,
    `ExactHydrohedron.diff_pinch_rational_exact,
    `ExactHydrohedron.hssw_diffusion_max_b4_interior_instability_witness,
    `ExactHydrohedron.unconditional_diff_b4_strictly_below_hssw,
    `ExactHydrohedron.sound_quartic_factor_identity,
    `ExactHydrohedron.sound_dual_slack_nonneg,
    `ExactHydrohedron.sound_hssw_recovery_identity,
    `ExactHydrohedron.sound_hssw_quadratic_min,
    `ExactHydrohedron.bounded_kernel_am_gm,
    `ExactHydrohedron.bounded_kernel_range,
    `ExactHydrohedron.convex_combo_poisson_dom,
    `ExactHydrohedron.sound_1atom_strict_cs_090,
    `ExactHydrohedron.sound_1atom_strict_cs_080
  ]
  let zeroAxiomTargets : List Name := [
    `ExactHydrohedron.diff_pinch_rational_exact,
    `ExactHydrohedron.hssw_diffusion_max_b4_interior_instability_witness,
    `ExactHydrohedron.unconditional_diff_b4_strictly_below_hssw,
    `ExactHydrohedron.sound_1atom_strict_cs_090,
    `ExactHydrohedron.sound_1atom_strict_cs_080
  ]
  for n in targets do
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  for n in zeroAxiomTargets do
    let axs := (← Lean.collectAxioms n).toList
    if !axs.isEmpty then
      throwError s!"EXPECTED ZERO AXIOMS in integer certificate {n}, found {axs}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `ExactHydrohedron && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in ExactHydrohedron declaration {n}!"
  if count != 182 then
    throwError s!"EXPECTED 182 non-internal ExactHydrohedron declarations, found {count}!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} designated audit targets (27 ordered-field algebraic identities + {zeroAxiomTargets.length} zero-axiom integer certificates + RatQ instance) + ALL {count} non-internal ExactHydrohedron.* declarations verified: 0 sorry, 0 native_decide, strictly [propext, Classical.choice, Quot.sound]."
