/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Greedy covers and maxima in random orders

* `exists_cover`: let `R` be a relation between finite sets `X` and `Ω`, such that every `x` is
  related to at least `|Ω| / w` elements of `Ω`. If `|X| < 2 ^ l`, then some `w l` elements of `Ω`
  cover `X`. This is the usual greedy bound (Johnson, Lovász, Stein).
* `factorial_le_mul_card_max`: in a random order of a finite set, a given element `c` is larger than
  all elements of a set `B ∌ c` with probability at least `1 / (|B| + 1)`.

## Proofs

*Cover.* Let `U` be the set of the elements which are not covered yet. The elements of `Ω` cover on
average at least `|U| / w` elements of `U`. So one can choose the next one such that the number of
uncovered elements is multiplied by at most `1 - 1 / w`. As `(1 - 1 / w) ^ w ≤ 1 / 2`, less than one
element is left after `w l` steps.

*Maxima.* Let `x` be the maximum of `B ∪ {c}` in the order `σ`. Exchange the positions of `x` and
`c`. Then `c` is the maximum. The new order and `x` determine `σ`.
-/

namespace GraphCity.RandomOrder

open Finset

theorem two_mul_pow_le (a : ℕ) : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
  have key : ∀ r, a ^ r * (a + r) ≤ a * (a + 1) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h : a ^ r ≤ (a + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      calc a ^ (r + 1) * (a + (r + 1)) = a * (a ^ r * (a + r)) + a * a ^ r := by ring
        _ ≤ a * (a * (a + 1) ^ r) + a * (a + 1) ^ r :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h)
        _ = a * (a + 1) ^ (r + 1) := by ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · refine Nat.le_of_mul_le_mul_left ((le_trans ?_ (key (a + 1)))) ha
    calc a * (2 * a ^ (a + 1)) = a ^ (a + 1) * (2 * a) := by ring
      _ ≤ a ^ (a + 1) * (a + (a + 1)) := Nat.mul_le_mul_left _ (by omega)

section cover

variable {X Ω : Type*} [Fintype Ω] {R : X → Ω → Prop} {w : ℕ}

open Classical in
/-- One step: some `ω` covers at least a fraction `1 / w` of `U`. -/
theorem exists_step [Nonempty Ω] (hw : ∀ x, Fintype.card Ω ≤ w * (univ.filter (R x)).card)
    (U : Finset X) : ∃ ω, U.card ≤ w * (U.filter fun x ↦ R x ω).card := by
  by_contra hne
  push Not at hne
  have h1 : ∑ ω : Ω, w * (U.filter fun x ↦ R x ω).card < ∑ _ω : Ω, U.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun ω _ ↦ hne ω
  have h2 : ∑ ω : Ω, (U.filter fun x ↦ R x ω).card = ∑ x ∈ U, (univ.filter (R x)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [← mul_sum, h2, mul_sum, sum_const, card_univ, smul_eq_mul, mul_comm] at h1
  have h3 := card_nsmul_le_sum U (fun x ↦ w * (univ.filter (R x)).card) _ fun x _ ↦ hw x
  rw [smul_eq_mul] at h3
  omega

open Classical in
/-- **Greedy covers.** -/
theorem exists_cover [Fintype X] [Nonempty Ω] {l : ℕ} (hw0 : 0 < w)
    (hw : ∀ x, Fintype.card Ω ≤ w * (univ.filter (R x)).card) (hX : Fintype.card X < 2 ^ l) :
    ∃ F : Fin (w * l) → Ω, ∀ x, ∃ i, R x (F i) := by
  obtain ⟨a, rfl⟩ : ∃ a, w = a + 1 := ⟨w - 1, by omega⟩
  have key : ∀ r : ℕ, ∃ F : Fin r → Ω, (a + 1) ^ r * (univ.filter fun x ↦ ∀ i, ¬ R x (F i)).card ≤
      a ^ r * Fintype.card X := by
    intro r
    induction r with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ r ih =>
      obtain ⟨F, hF⟩ := ih
      set U := univ.filter fun x ↦ ∀ i, ¬ R x (F i) with hU
      obtain ⟨ω, hω⟩ := exists_step hw U
      refine ⟨Fin.snoc F ω, ?_⟩
      have h1 : (univ.filter fun x ↦ ∀ i, ¬ R x ((Fin.snoc F ω : Fin (r + 1) → Ω) i)) =
          U.filter fun x ↦ ¬ R x ω := by
        ext x
        simp only [hU, mem_filter, mem_univ, true_and, Fin.forall_fin_succ', Fin.snoc_castSucc,
          Fin.snoc_last]
      have h2 := card_filter_add_card_filter_not (s := U) fun x ↦ R x ω
      rw [h1]
      have h3 : (a + 1) * (U.filter fun x ↦ ¬ R x ω).card ≤ a * U.card := by
        have h4 : (a + 1) * (U.filter fun x ↦ R x ω).card +
            (a + 1) * (U.filter fun x ↦ ¬ R x ω).card = (a + 1) * U.card := by rw [← mul_add, h2]
        have h5 : (a + 1) * U.card = a * U.card + U.card := by ring
        omega
      calc (a + 1) ^ (r + 1) * (U.filter fun x ↦ ¬ R x ω).card
          = (a + 1) ^ r * ((a + 1) * (U.filter fun x ↦ ¬ R x ω).card) := by ring
        _ ≤ (a + 1) ^ r * (a * U.card) := Nat.mul_le_mul_left _ h3
        _ = a * ((a + 1) ^ r * U.card) := by ring
        _ ≤ a * (a ^ r * Fintype.card X) := Nat.mul_le_mul_left _ hF
        _ = a ^ (r + 1) * Fintype.card X := by ring
  obtain ⟨F, hF⟩ := key ((a + 1) * l)
  refine ⟨F, fun x ↦ ?_⟩
  by_contra hx
  push Not at hx
  have h1 : 0 < (univ.filter fun x ↦ ∀ i, ¬ R x (F i)).card :=
    card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have h2 : a ^ ((a + 1) * l) * 2 ^ l ≤ (a + 1) ^ ((a + 1) * l) := by
    rw [pow_mul, pow_mul, ← mul_pow, mul_comm (a ^ (a + 1))]
    exact Nat.pow_le_pow_left (two_mul_pow_le a) l
  have h3 : 0 < (a + 1) ^ ((a + 1) * l) := Nat.pow_pos (by omega)
  rcases Nat.eq_zero_or_pos (a ^ ((a + 1) * l)) with h0 | h0
  · rw [h0, zero_mul] at hF
    have := Nat.mul_pos h3 h1
    omega
  · have h4 := (Nat.mul_lt_mul_left h0).2 hX
    have h5 := Nat.le_mul_of_pos_right ((a + 1) ^ ((a + 1) * l)) h1
    omega

end cover

open Classical in
/-- **Maxima in random orders.** -/
theorem factorial_le_mul_card_max {N : ℕ} {B : Finset (Fin N)} {c : Fin N} (hc : c ∉ B) :
    Fintype.card (Equiv.Perm (Fin N)) ≤
      (B.card + 1) * (univ.filter fun σ : Equiv.Perm (Fin N) ↦ ∀ b ∈ B, σ b < σ c).card := by
  have hmax : ∀ σ : Equiv.Perm (Fin N), ∃ x ∈ insert c B, ∀ b ∈ insert c B, σ b ≤ σ x :=
    fun σ ↦ exists_max_image _ σ (insert_nonempty _ _)
  choose x hx hx' using hmax
  rw [← card_insert_of_notMem hc, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun σ ↦ (x σ, σ * Equiv.swap c (x σ))) ?_ ?_
  · intro σ _
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨hx σ, fun b hb ↦ ?_⟩
    have hbc : b ≠ c := fun h ↦ hc (h ▸ hb)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    by_cases hbx : b = x σ
    · rw [← hbx, Equiv.swap_apply_right]
      refine lt_of_le_of_ne (hbx ▸ hx' σ c (mem_insert_self _ _)) fun h ↦ hbc (σ.injective h).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hbc hbx]
      exact lt_of_le_of_ne (hx' σ b (mem_insert_of_mem hb)) fun h ↦ hbx (σ.injective h)
  · intro σ _ τ _ h
    simp only [Prod.mk.injEq] at h
    rw [h.1] at h
    exact mul_right_cancel h.2

end GraphCity.RandomOrder
