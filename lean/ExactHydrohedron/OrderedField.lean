/-!
# ExactHydrohedron.OrderedField

Minimal zero-dependency linearly ordered field interface (`LinOrdField`) and an exact
rational model (`RatQ`) verified with standard Lean 4 axioms only.

This allows all algebraic, Poisson-kernel, cubic/quartic dual-certificate,
negative-remainder, and pinching theorems to hold polymorphically over `ℝ`
(and any ordered field `α`) without requiring external libraries.
-/

namespace ExactHydrohedron

/-- A linearly ordered field specified via minimal, self-contained axioms. -/
class LinOrdField (α : Type) extends
    Add α, Sub α, Mul α, Div α, Neg α, Inv α, Zero α, One α, LE α, LT α where
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_neg_cancel : ∀ a : α, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  mul_comm : ∀ a b : α, a * b = b * a
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : α, a / b = a * b⁻¹
  mul_inv_cancel : ∀ {a : α}, a ≠ 0 → a * a⁻¹ = 1
  zero_ne_one : (0 : α) ≠ 1
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : α}, a ≤ b → ∀ c : α, c + a ≤ c + b
  mul_nonneg : ∀ {a b : α}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : α) < 1

section FieldLemmas

variable {α : Type} [LinOrdField α]

open LinOrdField

theorem add_zero (a : α) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : α) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : α) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (fun x => (-(a * 0)) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  have h1 := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1.symm

theorem neg_neg (a : α) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero : -(0 : α) = 0 :=
  neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_add (a b : α) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg_cancel, add_zero, add_neg_cancel]

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : α) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : α} (h : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel h]

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : α} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt h (le_refl a)

theorem ne_of_gt {a b : α} (h : b < a) : a ≠ b :=
  (ne_of_lt h).symm

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : α} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (le_trans h2 hca)

theorem lt_trans {a b c : α} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_nonneg (le_of_lt ha) hb, ?_⟩
  intro hle
  have h1 := add_le_add_right hle (-b)
  rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  have h2 := add_le_add_right hb (-b)
  rw [zero_add, add_neg_cancel] at h2
  exact not_le_of_lt ha (le_trans h1 h2)

theorem add_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem sub_nonneg {a b : α} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : α} : 0 < a - b ↔ b < a := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hba => h2 ?_⟩
    have h3 := add_le_add_right hba (-b)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hle => h2 ?_⟩
    have h3 := add_le_add_right hle b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h3
    exact h3

theorem neg_nonneg_of_nonpos {a : α} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_right h (-a)
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem neg_nonpos_of_nonneg {a : α} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := add_le_add_right h (-a)
  rw [zero_add, add_neg_cancel] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : α} (h : 0 ≤ -a) : a ≤ 0 := by
  have h1 := neg_nonpos_of_nonneg h
  rw [neg_neg] at h1
  exact h1

theorem neg_pos_of_neg {a : α} (h : a < 0) : 0 < -a := by
  have h1 : 0 < 0 - a := sub_pos.mpr h
  rw [sub_eq_add_neg, zero_add] at h1
  exact h1

theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left (add_le_add_right h (-b)) (-a)
  rw [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

theorem sq_nonneg (a : α) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem mul_nonpos_of_nonpos_of_nonneg {a b : α} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := mul_nonneg (neg_nonneg_of_nonpos ha) hb
  rw [neg_mul] at h
  exact nonpos_of_neg_nonneg h

theorem mul_nonpos_of_nonneg_of_nonpos {a b : α} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  rw [mul_comm]
  exact mul_nonpos_of_nonpos_of_nonneg hb ha

theorem mul_nonneg_of_nonpos_of_nonpos {a b : α} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have h := mul_nonneg (neg_nonneg_of_nonpos ha) (neg_nonneg_of_nonpos hb)
  rw [neg_mul_neg] at h
  exact h

theorem mul_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have h0 : a * b = 0 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have h1 : (a * b) * b⁻¹ = 0 * b⁻¹ := congrArg (· * b⁻¹) h0
  rw [mul_assoc, mul_inv_cancel hb0, mul_one, zero_mul] at h1
  exact ha0 h1

theorem mul_neg_of_pos_of_neg {a b : α} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := mul_pos ha (neg_pos_of_neg hb)
  rw [mul_neg] at h
  exact sub_pos.mp (by rw [sub_eq_add_neg, zero_add]; exact h : 0 < 0 - a * b)

theorem mul_neg_of_neg_of_pos {a b : α} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  rw [mul_comm]
  exact mul_neg_of_pos_of_neg hb ha

theorem mul_pos_of_neg_of_neg {a b : α} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h := mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  rw [neg_mul_neg] at h
  exact h

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : α} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  rw [← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : α} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : α} (ha : 0 < a) : 0 < a⁻¹ := by
  rcases le_total a⁻¹ 0 with hle | hge
  · exfalso
    have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hle
    rw [mul_inv_cancel (ne_of_gt ha)] at h1
    exact not_le_of_lt zero_lt_one h1
  · rw [lt_iff_le_not_le]
    refine ⟨hge, ?_⟩
    intro h0
    have heq : a⁻¹ = 0 := le_antisymm h0 hge
    have h1 := mul_inv_cancel (ne_of_gt ha)
    rw [heq, mul_zero] at h1
    exact zero_ne_one h1

theorem inv_neg {a : α} (ha : a < 0) : a⁻¹ < 0 := by
  have hp : 0 < (-a)⁻¹ := inv_pos (neg_pos_of_neg ha)
  have heq : (-a)⁻¹ = -a⁻¹ := by
    have h1 : (-a) * (-a⁻¹) = 1 := by
      rw [neg_mul_neg, mul_inv_cancel (ne_of_lt ha)]
    have h2 := congrArg ((-a)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (neg_pos_of_neg ha)), one_mul, mul_one] at h2
    exact h2.symm
  rw [heq] at hp
  exact sub_pos.mp (by rw [sub_eq_add_neg, zero_add]; exact hp : 0 < 0 - a⁻¹)

theorem div_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_nonpos_of_nonpos_of_pos {a b : α} (ha : a ≤ 0) (hb : 0 < b) : a / b ≤ 0 := by
  rw [div_eq_mul_inv]
  exact mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt (inv_pos hb))

theorem div_nonneg_of_nonpos_of_neg {a b : α} (ha : a ≤ 0) (hb : b < 0) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos ha (le_of_lt (inv_neg hb))

theorem le_of_mul_le_mul_left {a b c : α} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul, one_mul] at h1
  exact h1

theorem nonpos_of_mul_nonpos_left {a c : α} (hc : 0 < c) (h : c * a ≤ 0) : a ≤ 0 := by
  apply le_of_mul_le_mul_left _ hc
  rw [mul_zero]
  exact h

theorem eq_zero_of_sq_eq_zero {a : α} (h : a * a = 0) : a = 0 := by
  rcases le_total 0 a with hge | hle
  · by_cases ha : a = 0
    · exact ha
    · have hpos : 0 < a := by
        rw [lt_iff_le_not_le]
        exact ⟨hge, fun h0 => ha (le_antisymm h0 hge)⟩
      have hsq := mul_pos hpos hpos
      rw [h] at hsq
      exact False.elim (not_le_of_lt hsq (le_refl 0))
  · by_cases ha : a = 0
    · exact ha
    · have hneg : a < 0 := by
        rw [lt_iff_le_not_le]
        exact ⟨hle, fun h0 => ha (le_antisymm hle h0)⟩
      have hsq := mul_pos_of_neg_of_neg hneg hneg
      rw [h] at hsq
      exact False.elim (not_le_of_lt hsq (le_refl 0))

theorem two_pos : (0 : α) < 1 + 1 := add_pos zero_lt_one zero_lt_one

theorem four_pos : (0 : α) < (1 + 1) + (1 + 1) := add_pos two_pos two_pos

/-! ## `Lean.Grind.CommRing` instance for any `LinOrdField α` (enables core `grind` ring solver) -/

def natCastField (n : Nat) : α :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 => natCastField (n + 1) + 1

def intCastField (i : Int) : α :=
  match i with
  | Int.ofNat n => natCastField n
  | Int.negSucc n => -(natCastField (n + 1))

def npowField (a : α) (n : Nat) : α :=
  match n with
  | 0 => 1
  | n + 1 => npowField a n * a

private theorem natCastField_succ (n : Nat) : natCastField (α := α) (n + 1) = natCastField n + 1 := by
  cases n with
  | zero => exact (zero_add (1 : α)).symm
  | succ k => rfl

private theorem intCastField_neg (i : Int) : intCastField (α := α) (-i) = -(intCastField i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k => rfl
  | negSucc k =>
    show natCastField (k + 1) = -(-(natCastField (k + 1)))
    exact (neg_neg _).symm

instance instGrindCommRing : Lean.Grind.CommRing α where
  natCast := ⟨natCastField⟩
  ofNat n := ⟨natCastField n⟩
  nsmul := ⟨fun n a => natCastField n * a⟩
  npow := ⟨npowField⟩
  intCast := ⟨intCastField⟩
  zsmul := ⟨fun i a => intCastField i * a⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := natCastField_succ
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul i a := by
    show intCastField (-i) * a = -(intCastField i * a)
    rw [intCastField_neg, neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := intCastField_neg
  mul_comm := mul_comm

end FieldLemmas

/-! ## Exact rational numbers `RatQ` instantiating `LinOrdField` -/

/-- Unnormalized rational pair `num / den` with `den > 0`. -/
structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawRat) : equiv a a := rfl

theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

end RawRat

/-- Exact rational numbers defined as a quotient of `RawRat`. -/
def RatQ := Quotient RawRat.setoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk _ ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by decide)

def addRaw (a b : RawRat) : RawRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : RawRat) : RawRat :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩

def leRaw (a b : RawRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_resp {a1 a2 b1 b2 : RawRat} (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (addRaw a1 b1) (addRaw a2 b2) := by
  unfold RawRat.equiv addRaw at *
  dsimp
  grind

theorem neg_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (negRaw a1) (negRaw a2) := by
  unfold RawRat.equiv negRaw at *
  dsimp
  grind

theorem mul_resp {a1 a2 b1 b2 : RawRat} (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (mulRaw a1 b1) (mulRaw a2 b2) := by
  unfold RawRat.equiv mulRaw at *
  dsimp
  grind

theorem inv_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (invRaw a1) (invRaw a2) := by
  unfold RawRat.equiv invRaw at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  split
  · next h1 =>
    have h2 : a2.num > 0 := by
      have hp : a1.num * ↑a2.den > 0 := Int.mul_pos h1 hd2
      rw [ha] at hp
      exact Classical.byContradiction fun hle => by
        have hle' : a2.num ≤ 0 := by omega
        have hnp : a2.num * ↑a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt hd1)
        omega
    simp only [h2, ↓reduceDIte]
    have ha1 : (a1.num.natAbs : Int) = a1.num := by omega
    have ha2 : (a2.num.natAbs : Int) = a2.num := by omega
    rw [ha1, ha2]; grind
  · next h1 =>
    split
    · next h1n =>
      have h2p : ¬ (a2.num > 0) := by
        intro hp2
        have hp : a2.num * ↑a1.den > 0 := Int.mul_pos hp2 hd1
        rw [← ha] at hp
        have hn : a1.num * ↑a2.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        omega
      have h2n : a2.num < 0 := by
        have hn : a1.num * ↑a2.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hn
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ a2.num := by omega
          have hnn : 0 ≤ a2.num * ↑a1.den := Int.mul_nonneg hge' (Int.le_of_lt hd1)
          omega
      simp only [h2p, h2n, ↓reduceDIte]
      have ha1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have ha2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [ha1, ha2]; grind
    · next h1n =>
      have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      have h2p : ¬ (a2.num > 0) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h2p, h2n, ↓reduceDIte]

theorem le_resp {a1 a2 b1 b2 : RawRat} (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    leRaw a1 b1 = leRaw a2 b2 := by
  apply propext
  unfold RawRat.equiv leRaw at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  have hdb1 : (0 : Int) < b1.den := by have := b1.den_pos; omega
  have hdb2 : (0 : Int) < b2.den := by have := b2.den_pos; omega
  have hpos2 : (0 : Int) < ↑a2.den * ↑b2.den := Int.mul_pos hd2 hdb2
  have hpos1 : (0 : Int) < ↑a1.den * ↑b1.den := Int.mul_pos hd1 hdb1
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    have hl : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by grind
    have hr : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    have hl : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) = (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) := by grind
    have hr : (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) = (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (addRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))⟩
instance : Neg RatQ := ⟨Quotient.lift (fun a => Quotient.mk _ (negRaw a)) (fun _ _ ha => Quotient.sound (neg_resp ha))⟩
instance : Sub RatQ := ⟨fun a b => a + (-b)⟩
instance : Mul RatQ := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (mulRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))⟩
instance : Inv RatQ := ⟨Quotient.lift (fun a => Quotient.mk _ (invRaw a)) (fun _ _ ha => Quotient.sound (inv_resp ha))⟩
instance : Div RatQ := ⟨fun a b => a * b⁻¹⟩
instance : LE RatQ := ⟨Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => le_resp ha hb)⟩
instance : LT RatQ := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

instance instLinOrdFieldRatQ : LinOrdField RatQ where
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    show RawRat.equiv (addRaw x y) (addRaw y x)
    unfold RawRat.equiv addRaw; dsimp; grind
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    show RawRat.equiv (addRaw (addRaw x y) z) (addRaw x (addRaw y z))
    unfold RawRat.equiv addRaw; dsimp; grind
  zero_add a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    show RawRat.equiv (addRaw ⟨0, 1, by decide⟩ x) x
    unfold RawRat.equiv addRaw; dsimp; grind
  add_neg_cancel a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    show RawRat.equiv (addRaw x (negRaw x)) ⟨0, 1, by decide⟩
    unfold RawRat.equiv addRaw negRaw; dsimp; grind
  sub_eq_add_neg _ _ := rfl
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    show RawRat.equiv (mulRaw x y) (mulRaw y x)
    unfold RawRat.equiv mulRaw; dsimp; grind
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    show RawRat.equiv (mulRaw (mulRaw x y) z) (mulRaw x (mulRaw y z))
    unfold RawRat.equiv mulRaw; dsimp; grind
  one_mul a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    show RawRat.equiv (mulRaw ⟨1, 1, by decide⟩ x) x
    unfold RawRat.equiv mulRaw; dsimp; grind
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    show RawRat.equiv (mulRaw x (addRaw y z)) (addRaw (mulRaw x y) (mulRaw x z))
    unfold RawRat.equiv mulRaw addRaw; dsimp; grind
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel {a} ha := by
    revert ha
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_)
    have hxn : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      show RawRat.equiv x ⟨0, 1, by decide⟩
      unfold RawRat.equiv; dsimp; rw [hz]; grind
    show RawRat.equiv (mulRaw x (invRaw x)) ⟨1, 1, by decide⟩
    unfold RawRat.equiv mulRaw invRaw
    split
    · next hp =>
      dsimp
      have hna : (x.num.natAbs : Int) = x.num := by omega
      rw [hna]; grind
    · next hp =>
      have hn : x.num < 0 := by omega
      simp only [hn, ↓reduceDIte]
      dsimp
      have hna : (x.num.natAbs : Int) = -x.num := by omega
      rw [hna]; grind
  zero_ne_one := by
    intro h
    have h1 : RawRat.equiv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold RawRat.equiv at h1
    dsimp at h1
    omega
  le_refl a := by
    refine Quotient.inductionOn a (fun x => ?_)
    show leRaw x x; unfold leRaw; exact Int.le_refl _
  le_trans {a b c} := by
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    change leRaw x y at h1
    change leRaw y z at h2
    show leRaw x z
    unfold leRaw at *
    have hy : (0 : Int) < y.den := by have := y.den_pos; omega
    have hx : (0 : Int) < x.den := by have := x.den_pos; omega
    have hz : (0 : Int) < z.den := by have := z.den_pos; omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
    have hmid : (y.num * ↑x.den) * ↑z.den = (y.num * ↑z.den) * ↑x.den := by grind
    have htr := Int.le_trans m1 (by rw [hmid]; exact m2)
    have hl : (x.num * ↑y.den) * ↑z.den = (x.num * ↑z.den) * ↑y.den := by grind
    have hr : (z.num * ↑y.den) * ↑x.den = (z.num * ↑x.den) * ↑y.den := by grind
    rw [hl, hr] at htr
    exact Int.le_of_mul_le_mul_right htr hy
  le_antisymm {a b} := by
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_)
    change leRaw x y at h1
    change leRaw y x at h2
    show RawRat.equiv x y
    unfold RawRat.equiv leRaw at *
    exact Int.le_antisymm h1 h2
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    show leRaw x y ∨ leRaw y x
    unfold leRaw; omega
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left {a b} h c := by
    revert h
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_)
    change leRaw x y at h
    show leRaw (addRaw z x) (addRaw z y)
    unfold leRaw addRaw at *
    dsimp
    have hz : (0 : Int) < z.den := by have := z.den_pos; omega
    have hz2 : (0 : Int) < ↑z.den * ↑z.den := Int.mul_pos hz hz
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz2)
    have hl : (z.num * ↑x.den + x.num * ↑z.den) * (↑z.den * ↑y.den) =
        z.num * ↑z.den * ↑x.den * ↑y.den + (x.num * ↑y.den) * (↑z.den * ↑z.den) := by grind
    have hr : (z.num * ↑y.den + y.num * ↑z.den) * (↑z.den * ↑x.den) =
        z.num * ↑z.den * ↑x.den * ↑y.den + (y.num * ↑x.den) * (↑z.den * ↑z.den) := by grind
    rw [hl, hr]
    exact Int.add_le_add_left hm _
  mul_nonneg {a b} := by
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
    change leRaw ⟨0, 1, by decide⟩ x at hx
    change leRaw ⟨0, 1, by decide⟩ y at hy
    show leRaw ⟨0, 1, by decide⟩ (mulRaw x y)
    unfold leRaw mulRaw at *
    dsimp at *
    have hx' : 0 ≤ x.num := by omega
    have hy' : 0 ≤ y.num := by omega
    have hxy := Int.mul_nonneg hx' hy'
    omega
  zero_lt_one := by
    constructor
    · show leRaw ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩; unfold leRaw; decide
    · intro h
      change leRaw ⟨1, 1, by decide⟩ ⟨0, 1, by decide⟩ at h
      unfold leRaw at h; dsimp at h; omega

end RatQ

end ExactHydrohedron
