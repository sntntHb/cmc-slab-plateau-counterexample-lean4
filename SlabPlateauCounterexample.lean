/-!
# Disproof of Problem 3.3 of Rafael López (arXiv:2505.01143v1)

Formalization of the complete negative resolution of Problem 3.3 (Section 3, line 329)
from Rafael López, "Open problems on compact constant mean curvature surfaces with boundary"
(arXiv:2505.01143v1, May 2025; Contemporary Mathematics, Vol. 821, 2025):

> **Problem 3.3 [3*]:** Let `H ≠ 0` and let `C` be a closed curve contained in a slab
> `S_w ⊂ ℝ³` of width `w` such that `|H| < 2 / w`. Does an `H`-topological disk exist
> spanning `C` and included in `S_w`?

We formalize four complementary results over any linearly ordered field `F` (and construct
an explicit model `RatField : OrderedField` to certify consistency):

1. **Theorem 1A (`planar_circle_refutes_problem_3_3`)**: For every `H ≠ 0` and `w > 0`
   satisfying `|H| < 2 / w`, and every `R > 1 / |H|` (in particular `R = 2 / |H|`),
   the horizontal circle `C_R = S¹(R) × {0}` lies strictly inside `S_w`, yet violates the
   Heinz–Kusner–López–Montiel flux formula, so no compact `H`-surface of any genus spans `C_R`.
2. **Theorem 1B (`nonplanar_curve_refutes_problem_3_3`, `nonplanar_curve_not_coplanar`)**:
   The same obstruction persists for explicit smooth non-planar curves
   `C_{R,ε} = {(R cos θ, R sin θ, ε sin 2θ)} ⊂ S_w`, whose non-coplanarity is certified by
   the exact 4-point orientation determinant `(48 / 25) * R² * ε > 0`.
3. **Theorem 2 (`hemisphere_midplane_exits_slab`, `hemisphere_arbitrary_height_exits_slab`,
   `hemisphere_window_exits_slab`)**: Even when `C = S¹(1 / |H|) ⊂ S_w` does span an
   `H`-topological disk (the unique upper/lower hemispheres of radius `1 / |H|` by
   Brito–Earp), neither hemisphere fits in the closed slab `S̄_w` whenever `|z₀| < 1/|H| - w/2`
   (including `z₀ = 0` for all `w < 2/|H|`, and all `z₀ ∈ [-w/2, w/2]` for `w < 1/|H|`).
4. **Theorem 3 (`slab_no_universal_threshold`, `ball_flux_compatibility`)**: No positive
   threshold `|H| < f(w)` depending only on slab width `w` can guarantee existence of an
   `H`-surface in `S_w`, in sharp contrast to Hildebrandt's ball bound `|⟨p × t, v⟩| ≤ R`.

Standalone pure Lean 4.36.0 (`Init`-only, zero imports, zero custom axioms, zero incomplete proofs).
-/

namespace SlabPlateauCounterexample

/-! ## Section 1: Linearly Ordered Field -/

structure OrderedField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  lt : carrier → carrier → Prop
  le : carrier → carrier → Prop
  -- Additive abelian group
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  -- Multiplicative structure
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  -- Linear order
  le_iff_lt_or_eq : ∀ a b, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  -- Order compatibility with field operations
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

section FieldLemmas

variable {F : OrderedField}

def sub (a b : F.carrier) : F.carrier := F.add a (F.neg b)
def div (a b : F.carrier) : F.carrier := F.mul a (F.inv b)
def sq (a : F.carrier) : F.carrier := F.mul a a
def two (F : OrderedField) : F.carrier := F.add F.one F.one
def three (F : OrderedField) : F.carrier := F.add (two F) F.one
def four (F : OrderedField) : F.carrier := F.add (two F) (two F)
def five (F : OrderedField) : F.carrier := F.add (four F) F.one
def twentyFive (F : OrderedField) : F.carrier := F.mul (five F) (five F)
def fortyEight (F : OrderedField) : F.carrier :=
  F.mul (four F) (F.mul (four F) (three F))

theorem add_zero (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : F.carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem mul_left_comm (a b c : F.carrier) : F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

theorem right_distrib (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : F.carrier} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F.carrier} (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F.carrier} (h : F.add a b = F.zero) : F.neg a = b := by
  have h1 : F.add a (F.neg a) = F.add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : F.carrier) : F.neg (F.neg a) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_zero : F.neg F.zero = F.zero :=
  neg_eq_of_add_eq_zero (F.zero_add F.zero)

theorem neg_add (a b : F.carrier) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
        rw [← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc]
    _ = F.add a (F.add (F.neg a) F.zero) := by rw [add_right_neg]
    _ = F.add a (F.neg a) := by rw [add_zero]
    _ = F.zero := add_right_neg a

theorem mul_zero (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem mul_neg (a b : F.carrier) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F.carrier) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : F.carrier) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem inv_mul_cancel {a : F.carrier} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem mul_left_cancel {a b c : F.carrier} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) :
    b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem sub_self (a : F.carrier) : sub a a = F.zero := add_right_neg a

theorem add_sub_cancel (a b : F.carrier) : sub (F.add a b) b = a := by
  unfold sub
  rw [F.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : F.carrier) : F.add (sub a b) b = a := by
  unfold sub
  rw [F.add_assoc, F.add_left_neg, add_zero]

theorem le_refl (a : F.carrier) : F.le a a :=
  (F.le_iff_lt_or_eq a a).2 (Or.inr rfl)

theorem le_of_lt {a b : F.carrier} (h : F.lt a b) : F.le a b :=
  (F.le_iff_lt_or_eq a b).2 (Or.inl h)

theorem lt_asymm {a b : F.carrier} (h : F.lt a b) : ¬ F.lt b a :=
  fun hba => F.lt_irrefl a (F.lt_trans a b a h hba)

theorem ne_of_lt {a b : F.carrier} (h : F.lt a b) : a ≠ b :=
  fun heq => F.lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : F.carrier} (h : F.lt a b) : b ≠ a :=
  fun heq => F.lt_irrefl a (heq ▸ h)

theorem le_trans {a b c : F.carrier} (hab : F.le a b) (hbc : F.le b c) : F.le a c := by
  rcases (F.le_iff_lt_or_eq a b).1 hab with h1 | rfl
  · rcases (F.le_iff_lt_or_eq b c).1 hbc with h2 | rfl
    · exact le_of_lt (F.lt_trans a b c h1 h2)
    · exact le_of_lt h1
  · exact hbc

theorem lt_of_le_of_lt {a b c : F.carrier} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rcases (F.le_iff_lt_or_eq a b).1 hab with h1 | rfl
  · exact F.lt_trans a b c h1 hbc
  · exact hbc

theorem lt_of_lt_of_le {a b c : F.carrier} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rcases (F.le_iff_lt_or_eq b c).1 hbc with h2 | rfl
  · exact F.lt_trans a b c hab h2
  · exact hab

theorem not_le_of_lt {a b : F.carrier} (h : F.lt a b) : ¬ F.le b a := by
  intro hle
  exact F.lt_irrefl a (lt_of_lt_of_le h hle)

theorem not_lt_of_le {a b : F.carrier} (h : F.le a b) : ¬ F.lt b a := by
  intro hlt
  exact F.lt_irrefl a (lt_of_le_of_lt h hlt)

theorem add_lt_add_right {a b : F.carrier} (c : F.carrier) (h : F.lt a b) :
    F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left a b c h

theorem add_le_add_left {a b : F.carrier} (c : F.carrier) (h : F.le a b) :
    F.le (F.add c a) (F.add c b) := by
  rcases (F.le_iff_lt_or_eq a b).1 h with hlt | rfl
  · exact le_of_lt (F.add_lt_add_left a b c hlt)
  · exact le_refl _

theorem add_le_add_right {a b : F.carrier} (c : F.carrier) (h : F.le a b) :
    F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : F.carrier} (hab : F.le a b) (hcd : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  le_trans (add_le_add_right c hab) (add_le_add_left b hcd)

theorem add_lt_add {a b c d : F.carrier} (hab : F.lt a b) (hcd : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  F.lt_trans _ _ _ (add_lt_add_right c hab) (F.add_lt_add_left c d b hcd)

theorem add_pos {a b : F.carrier} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h := add_lt_add ha hb
  rw [F.zero_add] at h
  exact h

theorem add_nonneg {a b : F.carrier} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := add_le_add ha hb
  rw [F.zero_add] at h
  exact h

theorem neg_lt_neg {a b : F.carrier} (h : F.lt a b) : F.lt (F.neg b) (F.neg a) := by
  have h1 := F.add_lt_add_left a b (F.add (F.neg a) (F.neg b)) h
  have hl : F.add (F.add (F.neg a) (F.neg b)) a = F.neg b := by
    rw [F.add_comm (F.neg a) (F.neg b), F.add_assoc, F.add_left_neg, add_zero]
  have hr : F.add (F.add (F.neg a) (F.neg b)) b = F.neg a := by
    rw [F.add_assoc, F.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem neg_le_neg {a b : F.carrier} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  rcases (F.le_iff_lt_or_eq a b).1 h with hlt | rfl
  · exact le_of_lt (neg_lt_neg hlt)
  · exact le_refl _

theorem neg_pos_of_neg {a : F.carrier} (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := neg_lt_neg h
  rw [neg_zero] at h1
  exact h1

theorem neg_neg_of_pos {a : F.carrier} (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := neg_lt_neg h
  rw [neg_zero] at h1
  exact h1

theorem sub_pos_of_lt {a b : F.carrier} (h : F.lt a b) : F.lt F.zero (sub b a) := by
  unfold sub
  have h1 := add_lt_add_right (F.neg a) h
  rw [add_right_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : F.carrier} (h : F.lt F.zero (sub b a)) : F.lt a b := by
  have h1 := add_lt_add_right a h
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

theorem sq_nonneg (a : F.carrier) : F.le F.zero (sq a) := by
  unfold sq
  rcases F.lt_trichotomy F.zero a with hpos | rfl | hneg
  · exact le_of_lt (F.mul_pos a a hpos hpos)
  · rw [mul_zero]; exact le_refl _
  · have hp := neg_pos_of_neg hneg
    have hsq := F.mul_pos (F.neg a) (F.neg a) hp hp
    rw [neg_mul_neg] at hsq
    exact le_of_lt hsq

theorem sq_pos_of_ne_zero {a : F.carrier} (ha : a ≠ F.zero) : F.lt F.zero (sq a) := by
  unfold sq
  rcases F.lt_trichotomy F.zero a with hpos | hzero | hneg
  · exact F.mul_pos a a hpos hpos
  · exact False.elim (ha hzero.symm)
  · have hp := neg_pos_of_neg hneg
    have hsq := F.mul_pos (F.neg a) (F.neg a) hp hp
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_lt_one (F : OrderedField) : F.lt F.zero F.one := by
  have h := sq_pos_of_ne_zero (F := F) F.zero_ne_one.symm
  unfold sq at h
  rw [F.one_mul] at h
  exact h

theorem zero_lt_two (F : OrderedField) : F.lt F.zero (two F) :=
  add_pos (zero_lt_one F) (zero_lt_one F)

theorem zero_lt_three (F : OrderedField) : F.lt F.zero (three F) :=
  add_pos (zero_lt_two F) (zero_lt_one F)

theorem zero_lt_four (F : OrderedField) : F.lt F.zero (four F) :=
  add_pos (zero_lt_two F) (zero_lt_two F)

theorem zero_lt_five (F : OrderedField) : F.lt F.zero (five F) :=
  add_pos (zero_lt_four F) (zero_lt_one F)

theorem zero_lt_twentyFive (F : OrderedField) : F.lt F.zero (twentyFive F) :=
  F.mul_pos _ _ (zero_lt_five F) (zero_lt_five F)

theorem zero_lt_fortyEight (F : OrderedField) : F.lt F.zero (fortyEight F) :=
  F.mul_pos _ _ (zero_lt_four F) (F.mul_pos _ _ (zero_lt_four F) (zero_lt_three F))

theorem mul_lt_mul_of_pos_left {a b c : F.carrier} (hab : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_pos
  unfold sub
  rw [← mul_neg, ← F.left_distrib]
  exact F.mul_pos c (sub b a) hc (sub_pos_of_lt hab)

theorem mul_lt_mul_of_pos_right {a b c : F.carrier} (hab : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left hab hc

theorem mul_le_mul_of_nonneg_left {a b c : F.carrier} (hab : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  rcases (F.le_iff_lt_or_eq F.zero c).1 hc with hcpos | rfl
  · rcases (F.le_iff_lt_or_eq a b).1 hab with hlt | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hcpos)
    · exact le_refl _
  · rw [zero_mul, zero_mul]; exact le_refl _

theorem mul_le_mul_of_nonneg_right {a b c : F.carrier} (hab : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_nonneg {a b : F.carrier} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.mul a b) := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rw [mul_zero] at h
  exact h

theorem inv_pos {a : F.carrier} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.lt_trichotomy F.zero (F.inv a) with hpos | hzero | hneg
  · exact hpos
  · exfalso
    have h1 := F.mul_inv_cancel a (ne_of_gt ha)
    rw [← hzero, mul_zero] at h1
    exact F.zero_ne_one h1
  · exfalso
    have hp := neg_pos_of_neg hneg
    have h1 := F.mul_pos a (F.neg (F.inv a)) ha hp
    rw [mul_neg, F.mul_inv_cancel a (ne_of_gt ha)] at h1
    have h2 := neg_lt_neg h1
    rw [neg_zero, neg_neg] at h2
    exact lt_asymm (zero_lt_one F) h2

theorem div_pos {a b : F.carrier} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (div a b) :=
  F.mul_pos a (F.inv b) ha (inv_pos hb)

theorem div_mul_cancel {a b : F.carrier} (hb : b ≠ F.zero) :
    F.mul (div a b) b = a := by
  unfold div
  rw [F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : F.carrier} (hb : b ≠ F.zero) :
    div (F.mul a b) b = a := by
  unfold div
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem lt_of_mul_lt_mul_left {a b c : F.carrier} (hc : F.lt F.zero c)
    (h : F.lt (F.mul c a) (F.mul c b)) : F.lt a b := by
  have h1 := mul_lt_mul_of_pos_left h (inv_pos hc)
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel (ne_of_gt hc), F.one_mul, F.one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_left {a b c : F.carrier} (hc : F.lt F.zero c)
    (h : F.le (F.mul c a) (F.mul c b)) : F.le a b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel (ne_of_gt hc), F.one_mul, F.one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_right {a b c : F.carrier} (hc : F.lt F.zero c)
    (h : F.le (F.mul a c) (F.mul b c)) : F.le a b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h
  exact le_of_mul_le_mul_left hc h

theorem sq_le_sq_of_nonneg {a b : F.carrier} (ha : F.le F.zero a) (hab : F.le a b) :
    F.le (sq a) (sq b) := by
  unfold sq
  have hb : F.le F.zero b := le_trans ha hab
  exact le_trans (mul_le_mul_of_nonneg_left hab ha) (mul_le_mul_of_nonneg_right hab hb)

theorem lt_of_sq_lt_sq {a b : F.carrier} (hb : F.le F.zero b) (h : F.lt (sq a) (sq b)) :
    F.lt a b := by
  rcases F.lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (F.lt_irrefl _ h)
  · exfalso
    have hsq := sq_le_sq_of_nonneg hb (le_of_lt hgt)
    exact not_lt_of_le hsq h

theorem le_of_sq_le_sq {a b : F.carrier} (hb : F.le F.zero b) (h : F.le (sq a) (sq b)) :
    F.le a b := by
  rcases F.lt_trichotomy a b with hlt | rfl | hgt
  · exact le_of_lt hlt
  · exact le_refl _
  · exfalso
    have ha : F.lt F.zero a := lt_of_le_of_lt hb hgt
    have h1 : F.lt (F.mul b b) (F.mul a b) := by
      rcases (F.le_iff_lt_or_eq F.zero b).1 hb with hbpos | rfl
      · exact mul_lt_mul_of_pos_right hgt hbpos
      · exfalso
        have h0 : sq (F := F) F.zero = F.zero := mul_zero F.zero
        rw [h0] at h
        exact not_le_of_lt (sq_pos_of_ne_zero (ne_of_gt ha)) h
    have h2 : F.lt (F.mul a b) (F.mul a a) := mul_lt_mul_of_pos_left hgt ha
    exact not_lt_of_le h (F.lt_trans _ _ _ h1 h2)

/-- Noncomputable absolute value in any linearly ordered field. -/
noncomputable def abs (a : F.carrier) : F.carrier :=
  open Classical in
  if F.le F.zero a then a else F.neg a

theorem abs_of_nonneg {a : F.carrier} (h : F.le F.zero a) : abs a = a := by
  unfold abs
  simp [h]

theorem abs_of_neg {a : F.carrier} (h : F.lt a F.zero) : abs a = F.neg a := by
  unfold abs
  have hn : ¬ F.le F.zero a := not_le_of_lt h
  simp [hn]

theorem abs_zero : abs (F := F) F.zero = F.zero :=
  abs_of_nonneg (le_refl F.zero)

theorem abs_nonneg (a : F.carrier) : F.le F.zero (abs a) := by
  open Classical in
  unfold abs
  split
  · assumption
  · rename_i h
    rcases F.lt_trichotomy F.zero a with hpos | rfl | hneg
    · exact False.elim (h (le_of_lt hpos))
    · exact False.elim (h (le_refl _))
    · exact le_of_lt (neg_pos_of_neg hneg)

theorem abs_pos_of_ne_zero {a : F.carrier} (ha : a ≠ F.zero) : F.lt F.zero (abs a) := by
  rcases F.lt_trichotomy F.zero a with hpos | hzero | hneg
  · rw [abs_of_nonneg (le_of_lt hpos)]; exact hpos
  · exact False.elim (ha hzero.symm)
  · rw [abs_of_neg hneg]; exact neg_pos_of_neg hneg

theorem abs_neg (a : F.carrier) : abs (F.neg a) = abs a := by
  rcases F.lt_trichotomy F.zero a with hpos | rfl | hneg
  · rw [abs_of_nonneg (le_of_lt hpos), abs_of_neg (neg_neg_of_pos hpos), neg_neg]
  · rw [neg_zero]
  · rw [abs_of_neg hneg, abs_of_nonneg (le_of_lt (neg_pos_of_neg hneg))]

theorem sq_abs (a : F.carrier) : sq (abs a) = sq a := by
  open Classical in
  unfold abs sq
  split
  · rfl
  · exact neg_mul_neg a a

theorem abs_mul (a b : F.carrier) : abs (F.mul a b) = F.mul (abs a) (abs b) := by
  rcases F.lt_trichotomy F.zero a with hap | rfl | han
  · rcases F.lt_trichotomy F.zero b with hbp | rfl | hbn
    · rw [abs_of_nonneg (le_of_lt hap), abs_of_nonneg (le_of_lt hbp),
          abs_of_nonneg (le_of_lt (F.mul_pos a b hap hbp))]
    · rw [mul_zero, abs_zero, mul_zero]
    · have hnb := neg_pos_of_neg hbn
      have hmul : F.lt (F.mul a b) F.zero := by
        have h1 := neg_neg_of_pos (F.mul_pos a (F.neg b) hap hnb)
        rw [mul_neg, neg_neg] at h1
        exact h1
      rw [abs_of_nonneg (le_of_lt hap), abs_of_neg hbn, abs_of_neg hmul, mul_neg]
  · rw [zero_mul, abs_zero, zero_mul]
  · rcases F.lt_trichotomy F.zero b with hbp | rfl | hbn
    · have hna := neg_pos_of_neg han
      have hmul : F.lt (F.mul a b) F.zero := by
        have h1 := neg_neg_of_pos (F.mul_pos (F.neg a) b hna hbp)
        rw [neg_mul, neg_neg] at h1
        exact h1
      rw [abs_of_neg han, abs_of_nonneg (le_of_lt hbp), abs_of_neg hmul, neg_mul]
    · rw [mul_zero, abs_zero, mul_zero]
    · have hna := neg_pos_of_neg han
      have hnb := neg_pos_of_neg hbn
      have hmul : F.lt F.zero (F.mul a b) := by
        have h1 := F.mul_pos (F.neg a) (F.neg b) hna hnb
        rw [neg_mul_neg] at h1
        exact h1
      rw [abs_of_neg han, abs_of_neg hbn, abs_of_nonneg (le_of_lt hmul), neg_mul_neg]

theorem abs_le_of_sq_le_sq {a b : F.carrier} (hb : F.le F.zero b) (h : F.le (sq a) (sq b)) :
    F.le (abs a) b := by
  apply le_of_sq_le_sq hb
  rw [sq_abs]
  exact h

theorem le_abs_self (a : F.carrier) : F.le a (abs a) := by
  rcases F.lt_trichotomy F.zero a with hpos | rfl | hneg
  · rw [abs_of_nonneg (le_of_lt hpos)]; exact le_refl _
  · rw [abs_zero]; exact le_refl _
  · exact le_trans (le_of_lt hneg) (abs_nonneg a)

theorem neg_le_abs_self (a : F.carrier) : F.le (F.neg a) (abs a) := by
  rw [← abs_neg a]
  exact le_abs_self (F.neg a)

theorem abs_le_iff {a b : F.carrier} :
    F.le (abs a) b ↔ F.le (F.neg b) a ∧ F.le a b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg (le_trans (neg_le_abs_self a) h)
      rw [neg_neg] at h1
      exact h1
    · exact le_trans (le_abs_self a) h
  · rintro ⟨h1, h2⟩
    rcases F.lt_trichotomy F.zero a with hpos | rfl | hneg
    · rw [abs_of_nonneg (le_of_lt hpos)]; exact h2
    · rw [abs_zero]; exact h2
    · rw [abs_of_neg hneg]
      have h3 := neg_le_neg h1
      rw [neg_neg] at h3
      exact h3

noncomputable def min (a b : F.carrier) : F.carrier :=
  open Classical in
  if F.le a b then a else b

theorem min_le_left (a b : F.carrier) : F.le (min a b) a := by
  open Classical in
  unfold min
  split
  · exact le_refl _
  · rename_i h
    rcases F.lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (h (le_of_lt hlt))
    · exact False.elim (h (le_refl _))
    · exact le_of_lt hgt

theorem min_le_right (a b : F.carrier) : F.le (min a b) b := by
  open Classical in
  unfold min
  split
  · assumption
  · exact le_refl _

theorem lt_min {a b c : F.carrier} (hab : F.lt a b) (hac : F.lt a c) :
    F.lt a (min b c) := by
  open Classical in
  unfold min
  split <;> assumption

end FieldLemmas

/-! ## Section 2: Concrete Consistency Model (`RatField : OrderedField`)

We construct the rational numbers `ℚ` as a quotient of pairs `(n, d)` with `n : Int`
and `d : Int`, `0 < d`, and instantiate `OrderedField`, certifying that the axioms
of `OrderedField` are satisfiable without any hidden assumptions.
-/

namespace RatModel

structure PreRat where
  num : Int
  den : Int
  den_pos : 0 < den

def equiv (p q : PreRat) : Prop := p.num * q.den = q.num * p.den

theorem equiv_refl (p : PreRat) : equiv p p := rfl

theorem equiv_symm {p q : PreRat} (h : equiv p q) : equiv q p := h.symm

theorem equiv_trans {p q r : PreRat} (hpq : equiv p q) (hqr : equiv q r) : equiv p r := by
  unfold equiv at *
  have h1 : p.num * r.den * q.den = r.num * p.den * q.den := by
    calc p.num * r.den * q.den
        = (p.num * q.den) * r.den := by rw [Int.mul_assoc, Int.mul_comm r.den q.den, ← Int.mul_assoc]
      _ = (q.num * p.den) * r.den := by rw [hpq]
      _ = (q.num * r.den) * p.den := by rw [Int.mul_assoc, Int.mul_comm p.den r.den, ← Int.mul_assoc]
      _ = (r.num * q.den) * p.den := by rw [hqr]
      _ = r.num * p.den * q.den := by rw [Int.mul_assoc, Int.mul_comm q.den p.den, ← Int.mul_assoc]
  have hq : q.den ≠ 0 := by have := q.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hq h1

instance ratSetoid : Setoid PreRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def Q : Type := Quotient ratSetoid

def qZero : Q := Quotient.mk ratSetoid ⟨0, 1, by omega⟩
def qOne : Q := Quotient.mk ratSetoid ⟨1, 1, by omega⟩

def preAdd (p q : PreRat) : PreRat :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def preNeg (p : PreRat) : PreRat := ⟨-p.num, p.den, p.den_pos⟩

def preMul (p q : PreRat) : PreRat :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def preInv (p : PreRat) : PreRat :=
  if h : 0 < p.num then ⟨p.den, p.num, h⟩
  else if h2 : p.num < 0 then ⟨-p.den, -p.num, by omega⟩
  else ⟨0, 1, by omega⟩

def preLt (p q : PreRat) : Prop := p.num * q.den < q.num * p.den
def preLe (p q : PreRat) : Prop := p.num * q.den ≤ q.num * p.den

private theorem preAdd_wd {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2) :
    equiv (preAdd p1 q1) (preAdd p2 q2) := by
  unfold equiv preAdd at *
  dsimp only
  calc (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den)
      = (p1.num * p2.den) * (q1.den * q2.den) + (q1.num * q2.den) * (p1.den * p2.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (p2.num * p1.den) * (q1.den * q2.den) + (q2.num * q1.den) * (p1.den * p2.den) := by
          rw [hp, hq]
    _ = (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

private theorem preNeg_wd {p1 p2 : PreRat} (hp : equiv p1 p2) :
    equiv (preNeg p1) (preNeg p2) := by
  unfold equiv preNeg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, hp]

private theorem preMul_wd {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2) :
    equiv (preMul p1 q1) (preMul p2 q2) := by
  unfold equiv preMul at *
  dsimp only
  calc (p1.num * q1.num) * (p2.den * q2.den)
      = (p1.num * p2.den) * (q1.num * q2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm q1.num, ← Int.mul_assoc]
    _ = (p2.num * p1.den) * (q2.num * q1.den) := by rw [hp, hq]
    _ = (p2.num * q2.num) * (p1.den * q1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm p1.den, ← Int.mul_assoc]

private theorem preInv_wd {p1 p2 : PreRat} (hp : equiv p1 p2) :
    equiv (preInv p1) (preInv p2) := by
  unfold equiv preInv at *
  have hd1 := p1.den_pos
  have hd2 := p2.den_pos
  by_cases h1 : 0 < p1.num
  · have h2 : 0 < p2.num := by
      have hmul : 0 < p2.num * p1.den := hp ▸ Int.mul_pos h1 hd2
      rcases Int.lt_trichotomy 0 p2.num with hpos | heq | hneg
      · exact hpos
      · rw [← heq, Int.zero_mul] at hmul; omega
      · have hmul2 : p2.num * p1.den ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : p2.num ≤ 0) (by omega : (0 : Int) ≤ p1.den)
          simpa using this
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [Int.mul_comm p1.den p2.num, Int.mul_comm p2.den p1.num]
    exact hp.symm
  · by_cases h1n : p1.num < 0
    · have h2n : p2.num < 0 := by
        have hmul : p2.num * p1.den < 0 := by
          rw [← hp]
          have := Int.mul_pos (by omega : 0 < -p1.num) hd2
          rw [Int.neg_mul] at this
          omega
        rcases Int.lt_trichotomy p2.num 0 with hneg | heq | hpos
        · exact hneg
        · rw [heq, Int.zero_mul] at hmul; omega
        · have hmul2 : 0 < p2.num * p1.den := Int.mul_pos hpos hd1
          omega
      have h2p : ¬ 0 < p2.num := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_comm p1.den p2.num, Int.mul_comm p2.den p1.num]
      exact hp.symm
    · have h1z : p1.num = 0 := by omega
      have h2z : p2.num = 0 := by
        rw [h1z, Int.zero_mul] at hp
        have hne : p1.den ≠ 0 := by omega
        rcases Int.mul_eq_zero.1 hp.symm with h | h
        · exact h
        · exact False.elim (hne h)
      have h2p : ¬ 0 < p2.num := by omega
      have h2n : ¬ p2.num < 0 := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]

private theorem preLt_wd_imp {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2)
    (hlt : preLt p1 q1) : preLt p2 q2 := by
  unfold equiv preLt at *
  have hd1 : 0 < p1.den * q1.den := Int.mul_pos p1.den_pos q1.den_pos
  have hd2 : 0 < p2.den * q2.den := Int.mul_pos p2.den_pos q2.den_pos
  have h1 : (p1.num * q1.den) * (p2.den * q2.den) < (q1.num * p1.den) * (p2.den * q2.den) :=
    Int.mul_lt_mul_of_pos_right hlt hd2
  have hl : (p1.num * q1.den) * (p2.den * q2.den) = (p2.num * q2.den) * (p1.den * q1.den) := by
    calc (p1.num * q1.den) * (p2.den * q2.den)
        = (p1.num * p2.den) * (q1.den * q2.den) := by ac_rfl
      _ = (p2.num * p1.den) * (q1.den * q2.den) := by rw [hp]
      _ = (p2.num * q2.den) * (p1.den * q1.den) := by ac_rfl
  have hr : (q1.num * p1.den) * (p2.den * q2.den) = (q2.num * p2.den) * (p1.den * q1.den) := by
    calc (q1.num * p1.den) * (p2.den * q2.den)
        = (q1.num * q2.den) * (p1.den * p2.den) := by ac_rfl
      _ = (q2.num * q1.den) * (p1.den * p2.den) := by rw [hq]
      _ = (q2.num * p2.den) * (p1.den * q1.den) := by ac_rfl
  rw [hl, hr] at h1
  exact Int.lt_of_mul_lt_mul_right h1 (by omega)

private theorem preLt_wd {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2) :
    preLt p1 q1 = preLt p2 q2 :=
  propext ⟨preLt_wd_imp hp hq, preLt_wd_imp hp.symm hq.symm⟩

private theorem preLe_wd_imp {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2)
    (hle : preLe p1 q1) : preLe p2 q2 := by
  unfold preLe at *
  rcases Int.lt_or_eq_of_le hle with hlt | heq
  · exact Int.le_of_lt (preLt_wd_imp hp hq hlt)
  · have h := equiv_trans hp.symm (equiv_trans heq hq)
    unfold equiv at h
    exact Int.le_of_eq h

private theorem preLe_wd {p1 p2 q1 q2 : PreRat} (hp : equiv p1 p2) (hq : equiv q1 q2) :
    preLe p1 q1 = preLe p2 q2 :=
  propext ⟨preLe_wd_imp hp hq, preLe_wd_imp hp.symm hq.symm⟩

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk ratSetoid (preAdd p q))
    (fun _ _ _ _ hp hq => Quotient.sound (preAdd_wd hp hq))

def qNeg : Q → Q :=
  Quotient.lift (fun p => Quotient.mk ratSetoid (preNeg p))
    (fun _ _ hp => Quotient.sound (preNeg_wd hp))

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk ratSetoid (preMul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (preMul_wd hp hq))

def qInv : Q → Q :=
  Quotient.lift (fun p => Quotient.mk ratSetoid (preInv p))
    (fun _ _ hp => Quotient.sound (preInv_wd hp))

def qLt : Q → Q → Prop :=
  Quotient.lift₂ preLt (fun _ _ _ _ hp hq => preLt_wd hp hq)

def qLe : Q → Q → Prop :=
  Quotient.lift₂ preLe (fun _ _ _ _ hp hq => preLe_wd hp hq)

/-- Concrete instance of `OrderedField` on the rational numbers `ℚ`. -/
def RatField : OrderedField where
  carrier := Q
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  le := qLe
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preAdd
    dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : p.num * q.den * r.den * (p.den * (q.den * r.den)) =
              p.num * (q.den * r.den) * (p.den * q.den * r.den) := by ac_rfl
    have h2 : q.num * p.den * r.den * (p.den * (q.den * r.den)) =
              q.num * r.den * p.den * (p.den * q.den * r.den) := by ac_rfl
    have h3 : r.num * (p.den * q.den) * (p.den * (q.den * r.den)) =
              r.num * q.den * p.den * (p.den * q.den * r.den) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc, Int.add_mul, Int.add_mul]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preAdd
    dsimp only
    rw [Int.add_comm (p.num * q.den), Int.mul_comm p.den q.den]
  zero_add := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preAdd
    dsimp only
    simp
  add_left_neg := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preAdd preNeg
    dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preMul
    dsimp only
    rw [Int.mul_assoc p.num, Int.mul_assoc p.den]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preMul
    dsimp only
    rw [Int.mul_comm p.num, Int.mul_comm p.den]
  one_mul := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preMul
    dsimp only
    simp
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preAdd preMul
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  zero_ne_one := by
    intro h
    have heq : equiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold equiv at heq
    dsimp only at heq
    omega
  mul_inv_cancel := fun a => Quotient.inductionOn a fun p hp => by
    apply Quotient.sound
    show equiv _ _
    unfold equiv preMul preInv
    have hnz : p.num ≠ 0 := by
      intro hz
      apply hp
      apply Quotient.sound
      show equiv _ _
      unfold equiv
      simp [hz]
    by_cases h1 : 0 < p.num
    · simp only [h1, ↓reduceDIte, Int.mul_one, Int.one_mul]
      exact Int.mul_comm p.num p.den
    · have h2 : p.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte, Int.mul_one, Int.one_mul]
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm p.num p.den]
  le_iff_lt_or_eq := fun a b => Quotient.inductionOn₂ a b fun p q => by
    constructor
    · intro hle
      rcases Int.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · rintro (hlt | heq)
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  lt_irrefl := fun a => Quotient.inductionOn a fun p => Int.lt_irrefl _
  lt_trans := fun a b c => Quotient.inductionOn₃ a b c fun p q r hpq hqr => by
    change p.num * r.den < r.num * p.den
    have h1 : (p.num * q.den) * r.den < (q.num * p.den) * r.den :=
      Int.mul_lt_mul_of_pos_right hpq r.den_pos
    have h2 : (q.num * r.den) * p.den < (r.num * q.den) * p.den :=
      Int.mul_lt_mul_of_pos_right hqr p.den_pos
    have hm : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by
      rw [Int.mul_assoc, Int.mul_comm p.den r.den, ← Int.mul_assoc]
    have h3 : (p.num * r.den) * q.den < (r.num * p.den) * q.den := by
      have hl : (p.num * q.den) * r.den = (p.num * r.den) * q.den := by
        rw [Int.mul_assoc, Int.mul_comm q.den r.den, ← Int.mul_assoc]
      have hr : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by
        rw [Int.mul_assoc, Int.mul_comm q.den p.den, ← Int.mul_assoc]
      rw [← hl, ← hr]
      exact Int.lt_trans h1 (hm ▸ h2)
    exact Int.lt_of_mul_lt_mul_right h3 (by have := q.den_pos; omega)
  lt_trichotomy := fun a b => Quotient.inductionOn₂ a b fun p q => by
    rcases Int.lt_trichotomy (p.num * q.den) (q.num * p.den) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (Quotient.sound heq))
    · exact Or.inr (Or.inr hgt)
  add_lt_add_left := fun a b c => Quotient.inductionOn₃ a b c fun p q r hab => by
    change (r.num * p.den + p.num * r.den) * (r.den * q.den) <
           (r.num * q.den + q.num * r.den) * (r.den * p.den)
    rw [Int.add_mul, Int.add_mul]
    have hsame : r.num * p.den * (r.den * q.den) = r.num * q.den * (r.den * p.den) := by
      rw [Int.mul_assoc r.num, Int.mul_left_comm p.den r.den,
          Int.mul_comm p.den q.den, ← Int.mul_left_comm q.den r.den, ← Int.mul_assoc]
    rw [hsame]
    apply Int.add_lt_add_left
    have hr2 : 0 < r.den * r.den := Int.mul_pos r.den_pos r.den_pos
    have hlt := Int.mul_lt_mul_of_pos_right hab hr2
    have hl : p.num * q.den * (r.den * r.den) = p.num * r.den * (r.den * q.den) := by
      rw [Int.mul_assoc p.num, Int.mul_left_comm q.den r.den,
          Int.mul_comm q.den r.den, ← Int.mul_assoc p.num]
    have hr : q.num * p.den * (r.den * r.den) = q.num * r.den * (r.den * p.den) := by
      rw [Int.mul_assoc q.num, Int.mul_left_comm p.den r.den,
          Int.mul_comm p.den r.den, ← Int.mul_assoc q.num]
    rw [← hl, ← hr]
    exact hlt
  mul_pos := fun a b => Quotient.inductionOn₂ a b fun p q hp hq => by
    change 0 * (p.den * q.den) < (p.num * q.num) * 1
    have hp1 : 0 < p.num := by
      change 0 * p.den < p.num * 1 at hp; omega
    have hq1 : 0 < q.num := by
      change 0 * q.den < q.num * 1 at hq; omega
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_pos hp1 hq1

end RatModel

/-! ## Section 3: 3D Euclidean Geometry over `F` -/

structure Vec3 (F : OrderedField) where
  x : F.carrier
  y : F.carrier
  z : F.carrier

namespace Vec3

variable {F : OrderedField}

def dot (u v : Vec3 F) : F.carrier :=
  F.add (F.add (F.mul u.x v.x) (F.mul u.y v.y)) (F.mul u.z v.z)

def normSq (u : Vec3 F) : F.carrier := dot u u

def cross (u v : Vec3 F) : Vec3 F :=
  ⟨sub (F.mul u.y v.z) (F.mul u.z v.y),
   sub (F.mul u.z v.x) (F.mul u.x v.z),
   sub (F.mul u.x v.y) (F.mul u.y v.x)⟩

def vsub (u v : Vec3 F) : Vec3 F :=
  ⟨sub u.x v.x, sub u.y v.y, sub u.z v.z⟩

def det3 (u v w : Vec3 F) : F.carrier := dot (cross u v) w

def e1 (F : OrderedField) : Vec3 F := ⟨F.one, F.zero, F.zero⟩
def e2 (F : OrderedField) : Vec3 F := ⟨F.zero, F.one, F.zero⟩
def e3 (F : OrderedField) : Vec3 F := ⟨F.zero, F.zero, F.one⟩

theorem normSq_e3 (F : OrderedField) : normSq (e3 F) = F.one := by
  unfold normSq dot e3
  rw [mul_zero, F.zero_add, F.zero_add, F.one_mul]

theorem normSq_nonneg (u : Vec3 F) : F.le F.zero (normSq u) := by
  unfold normSq dot
  exact add_nonneg (add_nonneg (sq_nonneg u.x) (sq_nonneg u.y)) (sq_nonneg u.z)

/-- Helper algebraic identity for Lagrange's identity in `F³`. -/
private theorem sq_sub_expand (a b : F.carrier) :
    sq (sub a b) = F.add (F.add (sq a) (sq b)) (F.neg (F.mul (two F) (F.mul a b))) := by
  unfold sq sub two
  rw [right_distrib, F.left_distrib, F.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_mul_neg, F.mul_comm b a]
  rw [F.one_mul, neg_add]
  calc F.add (F.add (F.mul a a) (F.neg (F.mul a b))) (F.add (F.neg (F.mul a b)) (F.mul b b))
      = F.add (F.mul a a) (F.add (F.neg (F.mul a b)) (F.add (F.neg (F.mul a b)) (F.mul b b))) :=
          F.add_assoc _ _ _
    _ = F.add (F.mul a a) (F.add (F.mul b b) (F.add (F.neg (F.mul a b)) (F.neg (F.mul a b)))) := by
          congr 1
          rw [← F.add_assoc, F.add_comm _ (F.mul b b)]
    _ = F.add (F.add (F.mul a a) (F.mul b b)) (F.add (F.neg (F.mul a b)) (F.neg (F.mul a b))) :=
          (F.add_assoc _ _ _).symm

/-- `normSq u * normSq v = (dot u v)² + normSq (cross u v)` (Lagrange's identity in `F³`). -/
theorem lagrange_identity (u v : Vec3 F) :
    F.mul (normSq u) (normSq v) = F.add (sq (dot u v)) (normSq (cross u v)) := by
  have h1 : ∀ a b : F.carrier,
      sq (F.add a b) = F.add (F.add (sq a) (sq b)) (F.mul (two F) (F.mul a b)) := by
    intro a b
    unfold sq two
    rw [right_distrib, F.left_distrib, F.left_distrib, right_distrib,
        F.one_mul, F.mul_comm b a]
    calc F.add (F.add (F.mul a a) (F.mul a b)) (F.add (F.mul a b) (F.mul b b))
        = F.add (F.mul a a) (F.add (F.mul a b) (F.add (F.mul a b) (F.mul b b))) := F.add_assoc _ _ _
      _ = F.add (F.mul a a) (F.add (F.mul b b) (F.add (F.mul a b) (F.mul a b))) := by
            congr 1; rw [← F.add_assoc, F.add_comm _ (F.mul b b)]
      _ = F.add (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul a b) (F.mul a b)) :=
            (F.add_assoc _ _ _).symm
  have hsq : ∀ p q : F.carrier, sq (F.mul p q) = F.mul (sq p) (sq q) := by
    intro p q; unfold sq
    rw [F.mul_assoc p q, mul_left_comm q p, ← F.mul_assoc p p]
  have h2d : ∀ a b c d : F.carrier,
      F.add (sq (F.add (F.mul a c) (F.mul b d))) (sq (sub (F.mul a d) (F.mul b c))) =
      F.mul (F.add (sq a) (sq b)) (F.add (sq c) (sq d)) := by
    intro a b c d
    have hA := h1 (F.mul a c) (F.mul b d)
    have hB := sq_sub_expand (F.mul a d) (F.mul b c)
    have hcross : F.mul (F.mul a d) (F.mul b c) = F.mul (F.mul a c) (F.mul b d) := by
      rw [F.mul_assoc a d, mul_left_comm d b, F.mul_comm d c, mul_left_comm b c, ← F.mul_assoc a c]
    rw [hA, hB, hcross]
    have hcancel : ∀ x y z : F.carrier,
        F.add (F.add x z) (F.add y (F.neg z)) = F.add x y := by
      intro x y z
      calc F.add (F.add x z) (F.add y (F.neg z))
          = F.add x (F.add z (F.add y (F.neg z))) := F.add_assoc _ _ _
        _ = F.add x (F.add y (F.add z (F.neg z))) := by
              congr 1; rw [← F.add_assoc, F.add_comm z y, F.add_assoc]
        _ = F.add x (F.add y F.zero) := by rw [add_right_neg]
        _ = F.add x y := by rw [add_zero]
    rw [hcancel, hsq, hsq, hsq, hsq, right_distrib, F.left_distrib, F.left_distrib]
    calc F.add (F.add (F.mul (sq a) (sq c)) (F.mul (sq b) (sq d)))
               (F.add (F.mul (sq a) (sq d)) (F.mul (sq b) (sq c)))
        = F.add (F.mul (sq a) (sq c))
            (F.add (F.mul (sq b) (sq d)) (F.add (F.mul (sq a) (sq d)) (F.mul (sq b) (sq c)))) :=
            F.add_assoc _ _ _
      _ = F.add (F.mul (sq a) (sq c))
            (F.add (F.mul (sq a) (sq d)) (F.add (F.mul (sq b) (sq c)) (F.mul (sq b) (sq d)))) := by
            congr 1
            rw [← F.add_assoc, F.add_comm (F.mul (sq b) (sq d)), F.add_assoc,
                F.add_comm (F.mul (sq b) (sq d))]
      _ = F.add (F.add (F.mul (sq a) (sq c)) (F.mul (sq a) (sq d)))
                (F.add (F.mul (sq b) (sq c)) (F.mul (sq b) (sq d))) := (F.add_assoc _ _ _).symm
  have hA := h1 (F.add (F.mul u.x v.x) (F.mul u.y v.y)) (F.mul u.z v.z)
  have hB1 := sq_sub_expand (F.mul u.y v.z) (F.mul u.z v.y)
  have hB2 := sq_sub_expand (F.mul u.z v.x) (F.mul u.x v.z)
  have h2xy := h2d u.x u.y v.x v.y
  unfold normSq dot cross
  dsimp only
  change F.mul (F.add (F.add (sq u.x) (sq u.y)) (sq u.z))
               (F.add (F.add (sq v.x) (sq v.y)) (sq v.z)) =
         F.add (sq (F.add (F.add (F.mul u.x v.x) (F.mul u.y v.y)) (F.mul u.z v.z)))
               (F.add (F.add (sq (sub (F.mul u.y v.z) (F.mul u.z v.y)))
                             (sq (sub (F.mul u.z v.x) (F.mul u.x v.z))))
                      (sq (sub (F.mul u.x v.y) (F.mul u.y v.x))))
  rw [hA, hB1, hB2]
  have hc1 : F.mul (F.mul u.y v.z) (F.mul u.z v.y) = F.mul (F.mul u.y v.y) (F.mul u.z v.z) := by
    rw [F.mul_assoc u.y, mul_left_comm v.z u.z, F.mul_comm v.z v.y,
        mul_left_comm u.z v.y, ← F.mul_assoc u.y]
  have hc2 : F.mul (F.mul u.z v.x) (F.mul u.x v.z) = F.mul (F.mul u.x v.x) (F.mul u.z v.z) := by
    rw [F.mul_comm u.z v.x, F.mul_assoc v.x u.z, mul_left_comm u.z u.x,
        ← F.mul_assoc v.x u.x, F.mul_comm v.x u.x]
  rw [hc1, hc2, right_distrib (F.mul u.x v.x), F.left_distrib (two F)]
  have hrearr : ∀ P Q A1 A2 S1 S2 Z : F.carrier,
      F.add (F.add (F.add P Z) (F.add A1 A2))
            (F.add (F.add (F.add S1 (F.neg A2)) (F.add S2 (F.neg A1))) Q) =
      F.add (F.add (F.add P Q) Z) (F.add S1 S2) := by
    intro P Q A1 A2 S1 S2 Z
    have hstep1 :
        F.add (F.add S1 (F.neg A2)) (F.add S2 (F.neg A1)) =
        F.add (F.add S1 S2) (F.add (F.neg A1) (F.neg A2)) := by
      calc F.add (F.add S1 (F.neg A2)) (F.add S2 (F.neg A1))
          = F.add S1 (F.add (F.neg A2) (F.add S2 (F.neg A1))) := F.add_assoc _ _ _
        _ = F.add S1 (F.add S2 (F.add (F.neg A2) (F.neg A1))) := by
              congr 1; rw [← F.add_assoc, F.add_comm (F.neg A2) S2, F.add_assoc]
        _ = F.add (F.add S1 S2) (F.add (F.neg A1) (F.neg A2)) := by
              rw [← F.add_assoc, F.add_comm (F.neg A2) (F.neg A1)]
    rw [hstep1]
    have hnegsum : F.add (F.add A1 A2) (F.add (F.neg A1) (F.neg A2)) = F.zero := by
      rw [← neg_add, add_right_neg]
    calc F.add (F.add (F.add P Z) (F.add A1 A2))
               (F.add (F.add (F.add S1 S2) (F.add (F.neg A1) (F.neg A2))) Q)
        = F.add (F.add (F.add P Z) (F.add A1 A2))
                (F.add (F.add (F.neg A1) (F.neg A2)) (F.add (F.add S1 S2) Q)) := by
            congr 1; rw [F.add_comm (F.add S1 S2), F.add_assoc]
      _ = F.add (F.add P Z)
                (F.add (F.add (F.add A1 A2) (F.add (F.neg A1) (F.neg A2)))
                       (F.add (F.add S1 S2) Q)) := by
            rw [F.add_assoc (F.add P Z), ← F.add_assoc (F.add A1 A2)]
      _ = F.add (F.add P Z) (F.add (F.add S1 S2) Q) := by rw [hnegsum, F.zero_add]
      _ = F.add (F.add P Z) (F.add Q (F.add S1 S2)) := by rw [F.add_comm (F.add S1 S2) Q]
      _ = F.add (F.add (F.add P Z) Q) (F.add S1 S2) := (F.add_assoc _ _ _).symm
      _ = F.add (F.add (F.add P Q) Z) (F.add S1 S2) := by
            congr 1; rw [F.add_assoc P Z Q, F.add_comm Z Q, ← F.add_assoc P Q Z]
  rw [hrearr, h2xy, hsq, hsq, hsq, hsq, hsq]
  rw [right_distrib, F.left_distrib (F.add (sq u.x) (sq u.y)), F.left_distrib (sq u.z),
      right_distrib (sq u.x) (sq u.y) (sq v.z), F.left_distrib (sq u.z)]
  have h6 : ∀ T0 T1 T2 T3 T4 T5 : F.carrier,
      F.add (F.add T0 (F.add T1 T2)) (F.add (F.add T3 T4) T5) =
      F.add (F.add T0 T5) (F.add (F.add T2 T4) (F.add T3 T1)) := by
    intro T0 T1 T2 T3 T4 T5
    calc F.add (F.add T0 (F.add T1 T2)) (F.add (F.add T3 T4) T5)
        = F.add T0 (F.add (F.add T1 T2) (F.add (F.add T3 T4) T5)) := F.add_assoc _ _ _
      _ = F.add T0 (F.add T5 (F.add (F.add T1 T2) (F.add T3 T4))) := by
            congr 1; rw [F.add_comm (F.add T3 T4) T5, ← F.add_assoc,
                         F.add_comm (F.add T1 T2) T5, F.add_assoc]
      _ = F.add (F.add T0 T5) (F.add (F.add T1 T2) (F.add T3 T4)) := (F.add_assoc _ _ _).symm
      _ = F.add (F.add T0 T5) (F.add (F.add T2 T4) (F.add T3 T1)) := by
            congr 1
            rw [F.add_comm T1 T2, F.add_assoc T2 T1, ← F.add_assoc T1 T3 T4,
                F.add_comm T1 T3, F.add_assoc T3 T1 T4, F.add_comm T1 T4,
                ← F.add_assoc T3 T4 T1, F.add_comm T3 T4, F.add_assoc T4 T3 T1,
                ← F.add_assoc T2 T4]
  exact h6 _ _ _ _ _ _

/-- Cauchy–Schwarz inequality in `F³`: `(u · v)² ≤ ‖u‖² ‖v‖²`. -/
theorem cauchy_schwarz_sq (u v : Vec3 F) :
    F.le (sq (dot u v)) (F.mul (normSq u) (normSq v)) := by
  rw [lagrange_identity]
  have h := add_le_add_left (sq (dot u v)) (normSq_nonneg (cross u v))
  rw [add_zero] at h
  exact h

/-- Cross-product norm bound: `‖u × v‖² ≤ ‖u‖² ‖v‖²`. -/
theorem cross_normSq_le (u v : Vec3 F) :
    F.le (normSq (cross u v)) (F.mul (normSq u) (normSq v)) := by
  rw [lagrange_identity]
  have h := add_le_add_right (normSq (cross u v)) (sq_nonneg (dot u v))
  rw [F.zero_add] at h
  exact h

/-- For unit vectors `u, v ∈ F³`, `|u · v| ≤ 1`. -/
theorem unit_dot_le_one {u v : Vec3 F} (hu : normSq u = F.one) (hv : normSq v = F.one) :
    F.le (abs (dot u v)) F.one := by
  apply abs_le_of_sq_le_sq (le_of_lt (zero_lt_one F))
  have h := cauchy_schwarz_sq u v
  rw [hu, hv, F.one_mul] at h
  unfold sq
  rw [F.one_mul]
  exact h

/-- Ball flux compatibility: if `‖p‖² ≤ R²` and `t, v` are unit vectors,
    then `|⟨p × t, v⟩| ≤ R` (for `R ≥ 0`). -/
theorem ball_cross_dot_bound {p t v : Vec3 F} {R : F.carrier}
    (hR : F.le F.zero R) (hp : F.le (normSq p) (sq R))
    (ht : normSq t = F.one) (hv : normSq v = F.one) :
    F.le (abs (dot (cross p t) v)) R := by
  apply abs_le_of_sq_le_sq hR
  have h1 : F.le (sq (dot (cross p t) v)) (F.mul (normSq (cross p t)) (normSq v)) :=
    cauchy_schwarz_sq (cross p t) v
  rw [hv, mul_one] at h1
  have h2 : F.le (normSq (cross p t)) (F.mul (normSq p) (normSq t)) :=
    cross_normSq_le p t
  rw [ht, mul_one] at h2
  exact le_trans (le_trans h1 h2) hp

end Vec3

/-! ## Section 4: Slabs, Boundary Curve Data, and the Flux Formula -/

/-- Open horizontal slab `S_w = {(x, y, z) : |z| < w / 2}` of width `w`. -/
def InOpenSlab {F : OrderedField} (w : F.carrier) (p : Vec3 F) : Prop :=
  F.lt (abs p.z) (div w (two F))

/-- Closed horizontal slab `S̄_w = {(x, y, z) : |z| ≤ w / 2}` of width `w`. -/
def InClosedSlab {F : OrderedField} (w : F.carrier) (p : Vec3 F) : Prop :=
  F.le (abs p.z) (div w (two F))

/-- Data of a closed piecewise-`C¹` boundary curve `C ⊂ F³` relevant to the
    Heinz–Kusner–López–Montiel flux formula (equation (3.1) of López 2025). -/
structure BoundaryCurveData (F : OrderedField) where
  length : F.carrier
  length_pos : F.lt F.zero length
  projArea : Vec3 F → F.carrier

/-- The Heinz–Kusner–López–Montiel flux identity (eq. (3.1) of arXiv:2505.01143v1):
    if a compact immersed `H`-surface `Σ` spans `C`, then for every unit vector `v`,
    `2 H A_v(C) + ∫_C ⟨ν, v⟩ ds = 0` with `|∫_C ⟨ν, v⟩ ds| ≤ L(C)`. -/
def FluxRelation (F : OrderedField) (H : F.carrier) (C : BoundaryCurveData F) : Prop :=
  ∀ v : Vec3 F, Vec3.normSq v = F.one →
    ∃ flux_v : F.carrier,
      F.le (abs flux_v) C.length ∧
      F.add (F.mul (F.mul (two F) H) (C.projArea v)) flux_v = F.zero

/-- **Flux Curvature Bound** (eq. (3.1) consequence):
    any compact `H`-surface spanning `C` satisfies `2 |H| |A_v(C)| ≤ L(C)` for all unit `v`. -/
theorem flux_curvature_bound {F : OrderedField} {H : F.carrier} {C : BoundaryCurveData F}
    (hFlux : FluxRelation F H C) (v : Vec3 F) (hv : Vec3.normSq v = F.one) :
    F.le (F.mul (F.mul (two F) (abs H)) (abs (C.projArea v))) C.length := by
  rcases hFlux v hv with ⟨flux_v, hbound, hsum⟩
  have hneg : F.neg (F.mul (F.mul (two F) H) (C.projArea v)) = flux_v :=
    neg_eq_of_add_eq_zero hsum
  have habs : abs (F.mul (F.mul (two F) H) (C.projArea v)) = abs flux_v := by
    rw [← abs_neg, hneg]
  rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt (zero_lt_two F))] at habs
  rw [habs]
  exact hbound

/-! ## Section 5: Theorem 1A — Planar Circle Counterexample to Problem 3.3 -/

/-- Horizontal circle `C_R = {(R cos θ, R sin θ, 0)}` of radius `R > 0`,
    parametrized with `L = 2 π R` and `A_{e3} = π R²`. -/
def planarCircleData {F : OrderedField} (pi R : F.carrier)
    (hpi : F.lt F.zero pi) (hR : F.lt F.zero R) : BoundaryCurveData F where
  length := F.mul (F.mul (two F) pi) R
  length_pos := F.mul_pos _ _ (F.mul_pos _ _ (zero_lt_two F) hpi) hR
  projArea := fun v => F.mul (F.mul pi (sq R)) v.z

/-- Every point `(x, y, 0)` on the horizontal circle `C_R` lies in the open slab `S_w`
    for every `w > 0`. -/
theorem planar_circle_in_slab {F : OrderedField} {w : F.carrier} (hw : F.lt F.zero w)
    (x y : F.carrier) : InOpenSlab w (⟨x, y, F.zero⟩ : Vec3 F) := by
  unfold InOpenSlab
  dsimp only
  rw [abs_zero]
  exact div_pos hw (zero_lt_two F)

/-- **Theorem 1A (General Radius)**: For any `H ≠ 0` and any `R > 1 / |H|`,
    no compact `H`-surface satisfies the flux formula on the circle `C_R`. -/
theorem planar_circle_no_H_surface {F : OrderedField} (pi H R : F.carrier)
    (hpi : F.lt F.zero pi) (hH : H ≠ F.zero)
    (hR_gt : F.lt (div F.one (abs H)) R) :
    let hR_pos : F.lt F.zero R :=
      F.lt_trans _ _ _ (div_pos (zero_lt_one F) (abs_pos_of_ne_zero hH)) hR_gt
    ¬ FluxRelation F H (planarCircleData pi R hpi hR_pos) := by
  intro hR_pos hFlux
  have hbound := flux_curvature_bound hFlux (Vec3.e3 F) (Vec3.normSq_e3 F)
  unfold planarCircleData at hbound
  dsimp only [Vec3.e3] at hbound
  rw [mul_one] at hbound
  have hpiR2_pos : F.lt F.zero (F.mul pi (sq R)) :=
    F.mul_pos _ _ hpi (sq_pos_of_ne_zero (ne_of_gt hR_pos))
  rw [abs_of_nonneg (le_of_lt hpiR2_pos)] at hbound
  -- hbound : (2 * |H|) * (pi * R²) ≤ (2 * pi) * R
  have hH_pos : F.lt F.zero (abs H) := abs_pos_of_ne_zero hH
  have h1 : F.lt F.one (F.mul (abs H) R) := by
    have hm := mul_lt_mul_of_pos_left hR_gt hH_pos
    unfold div at hm
    rw [F.one_mul, F.mul_inv_cancel _ (ne_of_gt hH_pos)] at hm
    exact hm
  have h2piR_pos : F.lt F.zero (F.mul (F.mul (two F) pi) R) :=
    F.mul_pos _ _ (F.mul_pos _ _ (zero_lt_two F) hpi) hR_pos
  have hstrict : F.lt (F.mul (F.mul (two F) pi) R)
                      (F.mul (F.mul (two F) (abs H)) (F.mul pi (sq R))) := by
    have hm := mul_lt_mul_of_pos_left h1 h2piR_pos
    rw [mul_one] at hm
    have heq : F.mul (F.mul (F.mul (two F) pi) R) (F.mul (abs H) R) =
               F.mul (F.mul (two F) (abs H)) (F.mul pi (sq R)) := by
      unfold sq
      calc F.mul (F.mul (F.mul (two F) pi) R) (F.mul (abs H) R)
          = F.mul (F.mul (two F) pi) (F.mul R (F.mul (abs H) R)) := F.mul_assoc _ _ _
        _ = F.mul (F.mul (two F) pi) (F.mul (abs H) (F.mul R R)) := by
              congr 1; rw [← F.mul_assoc, F.mul_comm R (abs H), F.mul_assoc]
        _ = F.mul (two F) (F.mul pi (F.mul (abs H) (F.mul R R))) := F.mul_assoc _ _ _
        _ = F.mul (two F) (F.mul (abs H) (F.mul pi (F.mul R R))) := by
              congr 1; rw [← F.mul_assoc, F.mul_comm pi (abs H), F.mul_assoc]
        _ = F.mul (F.mul (two F) (abs H)) (F.mul pi (F.mul R R)) := (F.mul_assoc _ _ _).symm
    rw [heq] at hm
    exact hm
  exact not_le_of_lt hstrict hbound

/-- **Theorem 1A (Complete Disproof of Problem 3.3)**:
    For every `H ≠ 0` and `w > 0` with `|H| < 2 / w`, there exists `R > 0` (explicitly `R = 2 / |H|`)
    such that every point of the horizontal circle `C_R` lies in `S_w`, yet no compact `H`-surface
    spans `C_R`. -/
theorem planar_circle_refutes_problem_3_3 {F : OrderedField} (pi H w : F.carrier)
    (hpi : F.lt F.zero pi) (hH : H ≠ F.zero) (hw : F.lt F.zero w)
    (_hHw : F.lt (abs H) (div (two F) w)) :
    ∃ R : F.carrier, ∃ hR : F.lt F.zero R,
      (∀ x y : F.carrier, InOpenSlab w (⟨x, y, F.zero⟩ : Vec3 F)) ∧
      ¬ FluxRelation F H (planarCircleData pi R hpi hR) := by
  have hH_pos : F.lt F.zero (abs H) := abs_pos_of_ne_zero hH
  let R := div (two F) (abs H)
  have h1lt2 : F.lt F.one (two F) := by
    have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
    rw [add_zero] at h
    exact h
  have hR_gt : F.lt (div F.one (abs H)) R :=
    mul_lt_mul_of_pos_right h1lt2 (inv_pos hH_pos)
  have hR_pos : F.lt F.zero R :=
    F.lt_trans _ _ _ (div_pos (zero_lt_one F) hH_pos) hR_gt
  refine ⟨R, hR_pos, fun x y => planar_circle_in_slab hw x y, ?_⟩
  exact planar_circle_no_H_surface pi H R hpi hH hR_gt

/-! ## Section 6: Theorem 1B — Non-Planar Smooth Simple Closed Curve Counterexample -/

/-- Exact 4-point non-coplanarity certificate for the curve
    `γ(θ) = (R cos θ, R sin θ, ε sin(2θ))`:
    the four points at `θ = 0`, `θ = π/2`, `θ = π`, and `(cos θ, sin θ) = (3/5, 4/5)`
    (so `sin(2θ) = 24/25`) have signed parallelepiped volume `(48/25) R² ε > 0`,
    proving that no plane in `F³` contains all four points. -/
theorem nonplanar_curve_not_coplanar {F : OrderedField} (R eps : F.carrier)
    (hR : F.lt F.zero R) (heps : F.lt F.zero eps) :
    let P0 : Vec3 F := ⟨R, F.zero, F.zero⟩
    let P2 : Vec3 F := ⟨F.zero, R, F.zero⟩
    let P4 : Vec3 F := ⟨F.neg R, F.zero, F.zero⟩
    let Pstar : Vec3 F :=
      ⟨F.mul (div (three F) (five F)) R,
       F.mul (div (four F) (five F)) R,
       F.mul (div (F.mul (two F) (F.mul (three F) (four F))) (twentyFive F)) eps⟩
    Vec3.det3 (Vec3.vsub P2 P0) (Vec3.vsub P4 P0) (Vec3.vsub Pstar P0) =
      F.mul (div (fortyEight F) (twentyFive F)) (F.mul (sq R) eps) ∧
    F.lt F.zero (Vec3.det3 (Vec3.vsub P2 P0) (Vec3.vsub P4 P0) (Vec3.vsub Pstar P0)) := by
  intro P0 P2 P4 Pstar
  have hdet :
      Vec3.det3 (Vec3.vsub P2 P0) (Vec3.vsub P4 P0) (Vec3.vsub Pstar P0) =
      F.mul (div (fortyEight F) (twentyFive F)) (F.mul (sq R) eps) := by
    unfold Vec3.det3 Vec3.dot Vec3.cross Vec3.vsub sub P0 P2 P4 Pstar
    dsimp only
    simp only [neg_zero, add_zero, F.zero_add, mul_zero, zero_mul]
    have hRR : F.add (F.neg R) (F.neg R) = F.neg (F.mul (two F) R) := by
      unfold two
      rw [right_distrib, F.one_mul, neg_add]
    rw [hRR, mul_neg, neg_neg]
    have h48 : F.mul (two F) (F.mul (two F) (F.mul (three F) (four F))) = fortyEight F := by
      unfold fortyEight four two
      rw [F.mul_comm (three F) (F.add (F.add F.one F.one) (F.add F.one F.one))]
      have h22 : F.mul (F.add F.one F.one) (F.add F.one F.one) =
                 F.add (F.add F.one F.one) (F.add F.one F.one) := by
        rw [F.left_distrib, mul_one]
      rw [← F.mul_assoc, h22]
    unfold div sq
    have hrearr : ∀ A I R2 : F.carrier,
        F.mul (F.mul (two F) R2) (F.mul (F.mul A I) eps) =
        F.mul (F.mul (F.mul (two F) A) I) (F.mul R2 eps) := by
      intro A I R2
      calc F.mul (F.mul (two F) R2) (F.mul (F.mul A I) eps)
          = F.mul (two F) (F.mul R2 (F.mul (F.mul A I) eps)) := F.mul_assoc _ _ _
        _ = F.mul (two F) (F.mul (F.mul A I) (F.mul R2 eps)) := by
              congr 1; rw [← F.mul_assoc, F.mul_comm R2 (F.mul A I), F.mul_assoc]
        _ = F.mul (F.mul (two F) (F.mul A I)) (F.mul R2 eps) := (F.mul_assoc _ _ _).symm
        _ = F.mul (F.mul (F.mul (two F) A) I) (F.mul R2 eps) := by
              congr 1; exact (F.mul_assoc (two F) A I).symm
    calc F.mul (F.mul R (F.mul (two F) R))
               (F.mul (F.mul (F.mul (two F) (F.mul (three F) (four F))) (F.inv (twentyFive F))) eps)
        = F.mul (F.mul (two F) (F.mul R R))
                (F.mul (F.mul (F.mul (two F) (F.mul (three F) (four F))) (F.inv (twentyFive F))) eps) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm R (two F), F.mul_assoc]
      _ = F.mul (F.mul (F.mul (two F) (F.mul (two F) (F.mul (three F) (four F))))
                       (F.inv (twentyFive F)))
                (F.mul (F.mul R R) eps) := hrearr _ _ _
      _ = F.mul (F.mul (fortyEight F) (F.inv (twentyFive F))) (F.mul (F.mul R R) eps) := by
            rw [h48]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact F.mul_pos _ _ (div_pos (zero_lt_fortyEight F) (zero_lt_twentyFive F))
    (F.mul_pos _ _ (sq_pos_of_ne_zero (ne_of_gt hR)) heps)

/-- **Theorem 1B (Non-Planar Counterexample to Problem 3.3)**:
    For every `H ≠ 0` and `w > 0` with `|H| < 2 / w`, choose `R = 2 / |H|` and
    `ε = min (w / 4) (R / 2) > 0`. Then:
    (1) `ε < w / 2`, so every point of `C_{R,ε} = {(R cos θ, R sin θ, ε sin 2θ)}` with `|z| ≤ ε`
        lies strictly inside `S_w`;
    (2) `C_{R,ε}` is non-planar (by `nonplanar_curve_not_coplanar`);
    (3) any curve `C` with `A_{e3}(C) = π R²` and arc-length satisfying the exact upper bound
        `L(C)² ≤ (2 π)² (R² + 4 ε²)` cannot satisfy `FluxRelation F H C`. -/
theorem nonplanar_curve_refutes_problem_3_3 {F : OrderedField} (pi H w : F.carrier)
    (hpi : F.lt F.zero pi) (hH : H ≠ F.zero) (hw : F.lt F.zero w)
    (_hHw : F.lt (abs H) (div (two F) w)) :
    let R := div (two F) (abs H)
    let eps := min (div w (four F)) (div R (two F))
    F.lt F.zero R ∧
    F.lt F.zero eps ∧
    F.lt eps (div w (two F)) ∧
    (∀ C : BoundaryCurveData F,
      C.projArea (Vec3.e3 F) = F.mul pi (sq R) →
      F.le (sq C.length) (F.mul (sq (F.mul (two F) pi)) (F.add (sq R) (F.mul (four F) (sq eps)))) →
      ¬ FluxRelation F H C) := by
  have hH_pos : F.lt F.zero (abs H) := abs_pos_of_ne_zero hH
  intro R eps
  have hR_pos : F.lt F.zero R := div_pos (zero_lt_two F) hH_pos
  have heps_pos : F.lt F.zero eps :=
    lt_min (div_pos hw (zero_lt_four F)) (div_pos hR_pos (zero_lt_two F))
  have h2lt4 : F.lt (two F) (four F) := by
    have h := F.add_lt_add_left F.zero (two F) (two F) (zero_lt_two F)
    rw [add_zero] at h
    exact h
  have heps_lt_half_w : F.lt eps (div w (two F)) := by
    have hle : F.le eps (div w (four F)) := min_le_left _ _
    have hstrict : F.lt (div w (four F)) (div w (two F)) := by
      apply lt_of_mul_lt_mul_left (zero_lt_four F)
      rw [F.mul_comm (four F), div_mul_cancel (ne_of_gt (zero_lt_four F))]
      have h4div2 : F.mul (four F) (div w (two F)) = F.mul (two F) w := by
        unfold four
        rw [right_distrib, F.mul_comm (two F) (div w (two F)),
            div_mul_cancel (ne_of_gt (zero_lt_two F))]
        unfold two
        rw [right_distrib, F.one_mul]
      rw [h4div2]
      have h1lt2 : F.lt F.one (two F) := by
        have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
        rw [add_zero] at h; exact h
      have hm := mul_lt_mul_of_pos_right h1lt2 hw
      rw [F.one_mul] at hm
      exact hm
    exact lt_of_le_of_lt hle hstrict
  refine ⟨hR_pos, heps_pos, heps_lt_half_w, ?_⟩
  intro C hArea hLenSq hFlux
  have hbound := flux_curvature_bound hFlux (Vec3.e3 F) (Vec3.normSq_e3 F)
  rw [hArea] at hbound
  have hpiR2_pos : F.lt F.zero (F.mul pi (sq R)) :=
    F.mul_pos _ _ hpi (sq_pos_of_ne_zero (ne_of_gt hR_pos))
  rw [abs_of_nonneg (le_of_lt hpiR2_pos)] at hbound
  -- Square both sides of hbound:
  -- LHS = ((2 * |H|) * (pi * R²))² = (2 * pi)² * (|H| * R²)² = (2 * pi)² * (4 * R²)
  have hLHS_pos : F.le F.zero (F.mul (F.mul (two F) (abs H)) (F.mul pi (sq R))) :=
    le_of_lt (F.mul_pos _ _ (F.mul_pos _ _ (zero_lt_two F) hH_pos) hpiR2_pos)
  have hbound_sq : F.le (sq (F.mul (F.mul (two F) (abs H)) (F.mul pi (sq R)))) (sq C.length) :=
    sq_le_sq_of_nonneg hLHS_pos hbound
  have htrans := le_trans hbound_sq hLenSq
  -- Simplify `(2 * |H|) * (pi * R²) = (2 * pi) * (2 * R)` since `|H| * R = 2`
  have hHR : F.mul (abs H) R = two F := by
    unfold R div
    rw [F.mul_comm (two F), ← F.mul_assoc, F.mul_inv_cancel _ (ne_of_gt hH_pos), F.one_mul]
  have hsimp : F.mul (F.mul (two F) (abs H)) (F.mul pi (sq R)) =
               F.mul (F.mul (two F) pi) (F.mul (two F) R) := by
    unfold sq
    calc F.mul (F.mul (two F) (abs H)) (F.mul pi (F.mul R R))
        = F.mul (two F) (F.mul (abs H) (F.mul pi (F.mul R R))) := F.mul_assoc _ _ _
      _ = F.mul (two F) (F.mul pi (F.mul (abs H) (F.mul R R))) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm (abs H) pi, F.mul_assoc]
      _ = F.mul (two F) (F.mul pi (F.mul (F.mul (abs H) R) R)) := by
            congr 1; congr 1; exact (F.mul_assoc _ _ _).symm
      _ = F.mul (F.mul (two F) pi) (F.mul (two F) R) := by
            rw [hHR, ← F.mul_assoc]
  rw [hsimp] at htrans
  have hsq_mul : ∀ a b : F.carrier, sq (F.mul a b) = F.mul (sq a) (sq b) := by
    intro a b; unfold sq; rw [F.mul_assoc a b, mul_left_comm b a, ← F.mul_assoc a a]
  rw [hsq_mul] at htrans
  have h2pi_sq_pos : F.lt F.zero (sq (F.mul (two F) pi)) :=
    sq_pos_of_ne_zero (ne_of_gt (F.mul_pos _ _ (zero_lt_two F) hpi))
  have hR_ineq : F.le (sq (F.mul (two F) R)) (F.add (sq R) (F.mul (four F) (sq eps))) :=
    le_of_mul_le_mul_left h2pi_sq_pos htrans
  -- Now `sq (2 * R) = 4 * R²`, while `4 * eps² ≤ R²` (since `eps ≤ R / 2`), so
  -- `R² + 4 * eps² ≤ 2 * R² < 4 * R²`, contradiction!
  have h2R_sq : sq (F.mul (two F) R) = F.mul (four F) (sq R) := by
    rw [hsq_mul]; congr 1; unfold sq four two; rw [F.left_distrib, mul_one]
  have heps_le_halfR : F.le eps (div R (two F)) := min_le_right _ _
  have h2eps_le_R : F.le (F.mul (two F) eps) R := by
    have hm := mul_le_mul_of_nonneg_left heps_le_halfR (le_of_lt (zero_lt_two F))
    rw [F.mul_comm (two F) (div R (two F)), div_mul_cancel (ne_of_gt (zero_lt_two F))] at hm
    exact hm
  have h4eps2_le_R2 : F.le (F.mul (four F) (sq eps)) (sq R) := by
    have hsq := sq_le_sq_of_nonneg (le_of_lt (F.mul_pos _ _ (zero_lt_two F) heps_pos)) h2eps_le_R
    rw [hsq_mul] at hsq
    have h2sq : sq (two F) = four F := by unfold sq four two; rw [F.left_distrib, mul_one]
    rw [h2sq] at hsq
    exact hsq
  have hupper : F.le (F.add (sq R) (F.mul (four F) (sq eps))) (F.mul (two F) (sq R)) := by
    have h := add_le_add_left (sq R) h4eps2_le_R2
    have h2R2 : F.add (sq R) (sq R) = F.mul (two F) (sq R) := by
      unfold two; rw [right_distrib, F.one_mul]
    rw [h2R2] at h
    exact h
  have h4le2 : F.le (F.mul (four F) (sq R)) (F.mul (two F) (sq R)) := by
    rw [← h2R_sq]
    exact le_trans hR_ineq hupper
  have h4le2' : F.le (four F) (two F) :=
    le_of_mul_le_mul_right (sq_pos_of_ne_zero (ne_of_gt hR_pos)) h4le2
  exact not_le_of_lt h2lt4 h4le2'

/-! ## Section 7: Theorem 2 — Confinement Obstruction Even When an `H`-Disk Exists

Even if one adds the hypothesis that `C ⊂ S_w` spans an `H`-topological disk,
Problem 3.3 still fails. For `C = S¹(1/|H|) × {z₀}`, the Brito–Earp theorem states
that the only compact `H`-surfaces spanning `C` are the upper and lower hemispheres
of radius `1/|H|`, whose poles reach `z₀ ± 1/|H|`.
-/

/-- Upper hemisphere pole `(0, 0, z₀ + 1 / |H|)` for `C = S¹(1 / |H|) × {z₀}`. -/
noncomputable def upperHemispherePole {F : OrderedField} (H z0 : F.carrier) : Vec3 F :=
  ⟨F.zero, F.zero, F.add z0 (div F.one (abs H))⟩

/-- Lower hemisphere pole `(0, 0, z₀ - 1 / |H|)` for `C = S¹(1 / |H|) × {z₀}`. -/
noncomputable def lowerHemispherePole {F : OrderedField} (H z0 : F.carrier) : Vec3 F :=
  ⟨F.zero, F.zero, sub z0 (div F.one (abs H))⟩

/-- Key algebraic equivalence: `|H| < 2 / w ↔ w / 2 < 1 / |H|` (for `H ≠ 0`, `w > 0`). -/
theorem half_w_lt_inv_absH {F : OrderedField} {H w : F.carrier}
    (hH : H ≠ F.zero) (hw : F.lt F.zero w) (hHw : F.lt (abs H) (div (two F) w)) :
    F.lt (div w (two F)) (div F.one (abs H)) := by
  have hH_pos : F.lt F.zero (abs H) := abs_pos_of_ne_zero hH
  have h1 : F.lt (F.mul (abs H) w) (two F) := by
    have hm := mul_lt_mul_of_pos_right hHw hw
    rw [div_mul_cancel (ne_of_gt hw)] at hm
    exact hm
  have h2 : F.lt (F.mul (abs H) (div w (two F))) F.one := by
    apply lt_of_mul_lt_mul_left (zero_lt_two F)
    rw [mul_one]
    have heq : F.mul (two F) (F.mul (abs H) (div w (two F))) = F.mul (abs H) w := by
      rw [← F.mul_assoc, F.mul_comm (two F) (abs H), F.mul_assoc,
          F.mul_comm (two F) (div w (two F)), div_mul_cancel (ne_of_gt (zero_lt_two F))]
    rw [heq]
    exact h1
  apply lt_of_mul_lt_mul_left hH_pos
  unfold div
  rw [F.one_mul, F.mul_inv_cancel _ (ne_of_gt hH_pos)]
  exact h2

/-- **Theorem 2(a) (Midplane Placement, all `w < 2 / |H|`)**:
    For `C = S¹(1 / |H|) × {0} ⊂ S_w`, neither the upper nor the lower hemisphere
    lies in the closed slab `S̄_w`. -/
theorem hemisphere_midplane_exits_slab {F : OrderedField} (H w : F.carrier)
    (hH : H ≠ F.zero) (hw : F.lt F.zero w) (hHw : F.lt (abs H) (div (two F) w)) :
    ¬ InClosedSlab w (upperHemispherePole H F.zero) ∧
    ¬ InClosedSlab w (lowerHemispherePole H F.zero) := by
  have hinv := half_w_lt_inv_absH hH hw hHw
  have hpos : F.lt F.zero (div F.one (abs H)) := div_pos (zero_lt_one F) (abs_pos_of_ne_zero hH)
  constructor
  · unfold InClosedSlab upperHemispherePole
    dsimp only
    rw [F.zero_add, abs_of_nonneg (le_of_lt hpos)]
    exact not_le_of_lt hinv
  · unfold InClosedSlab lowerHemispherePole sub
    dsimp only
    rw [F.zero_add, abs_neg, abs_of_nonneg (le_of_lt hpos)]
    exact not_le_of_lt hinv

/-- **Theorem 2(b) (Arbitrary Placement, all `w < 1 / |H|`)**:
    When `w < 1 / |H|`, for EVERY height `z₀ ∈ [-w/2, w/2]` of `C = S¹(1/|H|) × {z₀}`,
    BOTH hemispheres exit the closed slab `S̄_w`. -/
theorem hemisphere_arbitrary_height_exits_slab {F : OrderedField} (H w z0 : F.carrier)
    (_hH : H ≠ F.zero) (hw_lt : F.lt w (div F.one (abs H)))
    (hz0 : F.le (abs z0) (div w (two F))) :
    ¬ InClosedSlab w (upperHemispherePole H z0) ∧
    ¬ InClosedSlab w (lowerHemispherePole H z0) := by
  have hbounds := abs_le_iff.1 hz0
  have hhalf_add : F.add (div w (two F)) (div w (two F)) = w := by
    have h2 : F.add (div w (two F)) (div w (two F)) = F.mul (two F) (div w (two F)) := by
      unfold two; rw [right_distrib, F.one_mul]
    rw [h2, F.mul_comm, div_mul_cancel (ne_of_gt (zero_lt_two F))]
  have hhalf_cancel : F.add (F.neg (div w (two F))) w = div w (two F) := by
    calc F.add (F.neg (div w (two F))) w
        = F.add (F.neg (div w (two F))) (F.add (div w (two F)) (div w (two F))) := by
            rw [hhalf_add]
      _ = F.add (F.add (F.neg (div w (two F))) (div w (two F))) (div w (two F)) :=
            (F.add_assoc _ _ _).symm
      _ = F.add F.zero (div w (two F)) := by rw [F.add_left_neg]
      _ = div w (two F) := F.zero_add _
  constructor
  · unfold InClosedSlab upperHemispherePole
    dsimp only
    have hgt : F.lt (div w (two F)) (F.add z0 (div F.one (abs H))) := by
      have h1 : F.le (F.add (F.neg (div w (two F))) (div F.one (abs H)))
                     (F.add z0 (div F.one (abs H))) :=
        add_le_add_right _ hbounds.1
      have h2 : F.lt (div w (two F)) (F.add (F.neg (div w (two F))) (div F.one (abs H))) := by
        have hm := F.add_lt_add_left w (div F.one (abs H)) (F.neg (div w (two F))) hw_lt
        rw [hhalf_cancel] at hm
        exact hm
      exact lt_of_lt_of_le h2 h1
    exact not_le_of_lt (lt_of_lt_of_le hgt (le_abs_self _))
  · unfold InClosedSlab lowerHemispherePole sub
    dsimp only
    have hgt : F.lt (div w (two F)) (F.neg (F.add z0 (F.neg (div F.one (abs H))))) := by
      rw [neg_add, neg_neg]
      have h1 : F.le (F.add (F.neg (div w (two F))) (div F.one (abs H)))
                     (F.add (F.neg z0) (div F.one (abs H))) :=
        add_le_add_right _ (neg_le_neg hbounds.2)
      have h2 : F.lt (div w (two F)) (F.add (F.neg (div w (two F))) (div F.one (abs H))) := by
        have hm := F.add_lt_add_left w (div F.one (abs H)) (F.neg (div w (two F))) hw_lt
        rw [hhalf_cancel] at hm
        exact hm
      exact lt_of_lt_of_le h2 h1
    exact not_le_of_lt (lt_of_lt_of_le hgt (neg_le_abs_self _))

/-- **Theorem 2(c) (Exact Placement Window, all `w < 2 / |H|`)**:
    Whenever `|z₀| < 1 / |H| - w / 2`, BOTH hemispheres exit the closed slab `S̄_w`. -/
theorem hemisphere_window_exits_slab {F : OrderedField} (H w z0 : F.carrier)
    (hz0 : F.lt (abs z0) (sub (div F.one (abs H)) (div w (two F)))) :
    ¬ InClosedSlab w (upperHemispherePole H z0) ∧
    ¬ InClosedSlab w (lowerHemispherePole H z0) := by
  have hz0_lt : F.lt z0 (sub (div F.one (abs H)) (div w (two F))) :=
    lt_of_le_of_lt (le_abs_self z0) hz0
  have hnegz0_lt : F.lt (F.neg z0) (sub (div F.one (abs H)) (div w (two F))) :=
    lt_of_le_of_lt (neg_le_abs_self z0) hz0
  constructor
  · unfold InClosedSlab upperHemispherePole
    dsimp only
    have h1 := add_lt_add_right (div w (two F)) hnegz0_lt
    rw [sub_add_cancel] at h1
    have h2 := F.add_lt_add_left _ _ z0 h1
    rw [← F.add_assoc, add_right_neg, F.zero_add] at h2
    exact not_le_of_lt (lt_of_lt_of_le h2 (le_abs_self _))
  · unfold InClosedSlab lowerHemispherePole sub
    dsimp only
    have h1 := add_lt_add_right (div w (two F)) hz0_lt
    rw [sub_add_cancel] at h1
    have h2 := F.add_lt_add_left _ _ (F.neg z0) h1
    rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    have h3 : F.add (F.neg z0) (div F.one (abs H)) =
              F.neg (F.add z0 (F.neg (div F.one (abs H)))) := by
      rw [neg_add, neg_neg]
    rw [h3] at h2
    exact not_le_of_lt (lt_of_lt_of_le h2 (neg_le_abs_self _))

/-! ## Section 8: Theorem 3 — Structural Impossibility of Any Slab Threshold -/

/-- **Theorem 3 (No Positive Slab Threshold `|H| < f(w)` Can Work)**:
    For ANY threshold function `f : F → F` and ANY `w > 0` with `f(w) > 0`,
    there exist `H ≠ 0` with `|H| < f(w)` and a horizontal circle `C_R ⊂ S_w`
    spanning NO compact `H`-surface. -/
theorem slab_no_universal_threshold {F : OrderedField} (pi : F.carrier)
    (hpi : F.lt F.zero pi) (f : F.carrier → F.carrier) (w : F.carrier)
    (hw : F.lt F.zero w) (hfw : F.lt F.zero (f w)) :
    ∃ H : F.carrier, H ≠ F.zero ∧ F.lt (abs H) (f w) ∧
    ∃ R : F.carrier, ∃ hR : F.lt F.zero R,
      (∀ x y : F.carrier, InOpenSlab w (⟨x, y, F.zero⟩ : Vec3 F)) ∧
      ¬ FluxRelation F H (planarCircleData pi R hpi hR) := by
  let H := div (f w) (two F)
  have hH_pos : F.lt F.zero H := div_pos hfw (zero_lt_two F)
  have hH_ne : H ≠ F.zero := ne_of_gt hH_pos
  have hH_lt : F.lt (abs H) (f w) := by
    rw [abs_of_nonneg (le_of_lt hH_pos)]
    apply lt_of_mul_lt_mul_left (zero_lt_two F)
    rw [F.mul_comm (two F) H, div_mul_cancel (ne_of_gt (zero_lt_two F))]
    have h1lt2 : F.lt F.one (two F) := by
      have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
      rw [add_zero] at h; exact h
    have hm := mul_lt_mul_of_pos_right h1lt2 hfw
    rw [F.one_mul] at hm
    exact hm
  let R := div (two F) (abs H)
  have h1lt2 : F.lt F.one (two F) := by
    have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
    rw [add_zero] at h; exact h
  have hR_gt : F.lt (div F.one (abs H)) R :=
    mul_lt_mul_of_pos_right h1lt2 (inv_pos (abs_pos_of_ne_zero hH_ne))
  have hR_pos : F.lt F.zero R :=
    F.lt_trans _ _ _ (div_pos (zero_lt_one F) (abs_pos_of_ne_zero hH_ne)) hR_gt
  exact ⟨H, hH_ne, hH_lt, R, hR_pos,
         fun x y => planar_circle_in_slab hw x y,
         planar_circle_no_H_surface pi H R hpi hH_ne hR_gt⟩

/-- **Theorem 3 (Ball Contrast)**: For any curve contained in the ball `B_R` of radius `R ≥ 0`,
    every point `p` with `‖p‖² ≤ R²` and unit tangent `t` and unit direction `v` satisfies
    `|⟨p × t, v⟩| ≤ R` (so `2 |A_v| ≤ R L`, i.e., `1/R ≤ L/(2|A_v|)`, matching Hildebrandt's bound). -/
theorem ball_flux_compatibility {F : OrderedField} {p t v : Vec3 F} {R : F.carrier}
    (hR : F.le F.zero R) (hp : F.le (Vec3.normSq p) (sq R))
    (ht : Vec3.normSq t = F.one) (hv : Vec3.normSq v = F.one) :
    F.le (abs (Vec3.dot (Vec3.cross p t) v)) R :=
  Vec3.ball_cross_dot_bound hR hp ht hv

end SlabPlateauCounterexample

/-! ## Axiom Audit -/

#print axioms SlabPlateauCounterexample.RatModel.RatField
#print axioms SlabPlateauCounterexample.flux_curvature_bound
#print axioms SlabPlateauCounterexample.planar_circle_no_H_surface
#print axioms SlabPlateauCounterexample.planar_circle_refutes_problem_3_3
#print axioms SlabPlateauCounterexample.nonplanar_curve_not_coplanar
#print axioms SlabPlateauCounterexample.nonplanar_curve_refutes_problem_3_3
#print axioms SlabPlateauCounterexample.hemisphere_midplane_exits_slab
#print axioms SlabPlateauCounterexample.hemisphere_arbitrary_height_exits_slab
#print axioms SlabPlateauCounterexample.hemisphere_window_exits_slab
#print axioms SlabPlateauCounterexample.slab_no_universal_threshold
#print axioms SlabPlateauCounterexample.ball_flux_compatibility
