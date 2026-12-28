/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Counting functions without given local patterns

We count maps `f : V → Fin q` on a finite set `V` which avoid a pattern on each of several disjoint
sets.

* `card_filter_mul`: if `P f` depends only on the values on a set `A`, and `Q f` only on the values
  outside of `A`, then `|{P ∧ Q}| |{all}| = |{P}| |{Q}|`, that is, `P` and `Q` are independent.
* `card_avoid_le`: let the patterns `B b f`, for `b` in a finite set, depend only on the values on
  disjoint sets, and let every pattern occur in at least a fraction `δ` of all maps. Then at most a
  fraction `(1 - δ) ^ s` of the maps avoids all `s` patterns.
* `card_pattern`: for an injective `x : Fin m → V`, a pattern on the values at `x 0, …, x (m - 1)`
  occurs in the same fraction of the maps `V → Fin q` as of the maps `Fin m → Fin q`.

The first statement is proved by exchanging the values on `A` between two maps.
-/

namespace GraphCity.LocalPatterns

open Finset

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

open Classical in
/-- Conditions on disjoint sets of values are independent. -/
theorem card_filter_mul (A : Finset V) (P Q : (V → K) → Prop)
    (hP : ∀ f g : V → K, (∀ v ∈ A, f v = g v) → P f → P g)
    (hQ : ∀ f g : V → K, (∀ v ∉ A, f v = g v) → Q f → Q g) :
    (univ.filter fun f ↦ P f ∧ Q f).card * Fintype.card (V → K) =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun x ↦ (A.piecewise x.1 x.2, A.piecewise x.2 x.1))
    (fun x ↦ (A.piecewise x.1 x.2, A.piecewise x.2 x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨f, g⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨hP f _ (fun v hv ↦ by simp [hv]) h.1, hQ f _ (fun v hv ↦ by simp [hv]) h.2⟩
  · rintro ⟨f, g⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨hP f _ (fun v hv ↦ by simp [hv]) h.1, hQ g _ (fun v hv ↦ by simp [hv]) h.2⟩
  all_goals
    rintro ⟨f, g⟩ -
    refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) <;> by_cases hv : v ∈ A <;> simp [hv]

open Classical in
/-- **Avoiding patterns on disjoint sets.** -/
theorem card_avoid_le {ι : Type*} (s : Finset ι) (A : ι → Finset V) (B : ι → (V → K) → Prop)
    (hB : ∀ b ∈ s, ∀ f g : V → K, (∀ v ∈ A b, f v = g v) → B b f → B b g)
    (hA : (s : Set ι).PairwiseDisjoint A) {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ b ∈ s, δ * Fintype.card (V → K) ≤ (univ.filter (B b)).card) :
    ((univ.filter fun f ↦ ∀ b ∈ s, ¬ B b f).card : ℝ) ≤
      Fintype.card (V → K) * (1 - δ) ^ s.card := by
  rcases Nat.eq_zero_or_pos (Fintype.card (V → K)) with h0 | h0
  · have : (univ.filter fun f : V → K ↦ ∀ b ∈ s, ¬ B b f).card ≤ 0 := h0 ▸ card_le_univ _
    rw [Nat.le_zero.1 this, h0]
    simp
  have hN : (0 : ℝ) < Fintype.card (V → K) := by exact_mod_cast h0
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih (fun b hb ↦ hB b (mem_insert_of_mem hb))
      (hA.subset (by simp)) fun b hb ↦ h b (mem_insert_of_mem hb)
    have h2 := card_filter_mul (A a) (fun f ↦ ¬ B a f) (fun f ↦ ∀ b ∈ s, ¬ B b f)
      (fun f g hfg hf hg ↦ hf (hB a (mem_insert_self _ _) g f (fun v hv ↦ (hfg v hv).symm) hg))
      (fun f g hfg hf b hb hg ↦ hf b hb (hB b (mem_insert_of_mem hb) g f (fun v hv ↦
        (hfg v fun hva ↦ disjoint_left.1 (hA (mem_coe.2 (mem_insert_self _ _))
          (mem_coe.2 (mem_insert_of_mem hb)) fun he ↦ ha (he ▸ hb)) hva hv).symm) hg))
    have h3 : ((univ.filter fun f : V → K ↦ ¬ B a f).card : ℝ) ≤
        Fintype.card (V → K) * (1 - δ) := by
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (V → K))) (B a)
      rw [card_univ] at h4
      have h5 := h a (mem_insert_self _ _)
      have h6 : ((univ.filter (B a)).card : ℝ) + (univ.filter fun f ↦ ¬ B a f).card =
          Fintype.card (V → K) := by exact_mod_cast h4
      linarith
    have h4 : (univ.filter fun f : V → K ↦ ∀ b ∈ insert a s, ¬ B b f) =
        univ.filter fun f ↦ ¬ B a f ∧ ∀ b ∈ s, ¬ B b f := by
      ext f
      simp
    rw [h4, card_insert_of_notMem ha]
    refine le_of_mul_le_mul_right ?_ hN
    have h5 : ((univ.filter fun f : V → K ↦ ¬ B a f ∧ ∀ b ∈ s, ¬ B b f).card : ℝ) *
        Fintype.card (V → K) = (univ.filter fun f ↦ ¬ B a f).card *
          (univ.filter fun f ↦ ∀ b ∈ s, ¬ B b f).card := by
      norm_cast
      convert h2
    rw [h5]
    calc _ ≤ (Fintype.card (V → K) * (1 - δ)) * (Fintype.card (V → K) * (1 - δ) ^ s.card) :=
          mul_le_mul h3 h1 (by positivity) (mul_nonneg hN.le (by linarith))
      _ = _ := by ring

open Classical in
/-- The fraction of maps with a pattern on given places does not depend on the other places. -/
theorem card_pattern {m : ℕ} {x : Fin m → V} (hx : Function.Injective x) (R : (Fin m → K) → Prop) :
    (univ.filter fun f : V → K ↦ R (f ∘ x)).card * Fintype.card (Fin m → K) =
      (univ.filter R).card * Fintype.card (V → K) := by
  have hE : ∀ (h : Fin m → K) (f : V → K), Function.extend x h f ∘ x = h := fun h f ↦
    funext fun i ↦ hx.extend_apply _ _ _
  rw [← card_univ, ← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun a ↦ (a.1 ∘ x, Function.extend x a.2 a.1))
    (fun a ↦ (Function.extend x a.1 a.2, a.2 ∘ x)) ?_ ?_ ?_ ?_
  · rintro ⟨f, h⟩ hf
    simpa using hf
  · rintro ⟨h, f⟩ hf
    simpa [hE] using hf
  · rintro ⟨f, h⟩ -
    refine Prod.ext (funext fun v ↦ ?_) (hE _ _)
    by_cases hv : ∃ i, x i = v
    · obtain ⟨i, rfl⟩ := hv
      exact hx.extend_apply _ _ _
    · exact (Function.extend_apply' _ _ _ hv).trans (Function.extend_apply' _ _ _ hv)
  · rintro ⟨h, f⟩ -
    refine Prod.ext (hE _ _) (funext fun v ↦ ?_)
    by_cases hv : ∃ i, x i = v
    · obtain ⟨i, rfl⟩ := hv
      exact hx.extend_apply _ _ _
    · exact (Function.extend_apply' _ _ _ hv).trans (Function.extend_apply' _ _ _ hv)

/-- If a pattern on `m ≤ q` places has at least `q (q - 1)` forms, then it occurs in at least a
fraction `(q - 1) / q ^ (q - 1)` of the maps. -/
theorem le_card_pattern {q m : ℕ} (hq : 0 < q) (hm : m ≤ q) {x : Fin m → V}
    (hx : Function.Injective x)
    (R : (Fin m → Fin q) → Prop) [DecidablePred R]
    (hR : q * (q - 1) ≤ (univ.filter R).card) [DecidablePred fun f : V → Fin q ↦ R (f ∘ x)] :
    ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) * Fintype.card (V → Fin q) ≤
      (univ.filter fun f : V → Fin q ↦ R (f ∘ x)).card := by
  classical
  have h1 := card_pattern hx R
  have h2 : (univ.filter R).card = (univ.filter R).card := rfl
  set a := (univ.filter fun f : V → Fin q ↦ R (f ∘ x)).card with ha
  have h3 : a * q ^ m = (univ.filter R).card * Fintype.card (V → Fin q) := by
    rw [ha]
    simp only [Fintype.card_fun, Fintype.card_fin] at h1 ⊢
    convert h1
  have h4 : q * (q - 1) * Fintype.card (V → Fin q) ≤ a * q ^ q := by
    calc q * (q - 1) * Fintype.card (V → Fin q) ≤ a * q ^ m := by
          rw [h3]; exact Nat.mul_le_mul_right _ hR
      _ ≤ a * q ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hm)
  have h5 : (q - 1) * Fintype.card (V → Fin q) ≤ a * q ^ (q - 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * ((q - 1) * Fintype.card (V → Fin q))
      _ = q * (q - 1) * Fintype.card (V → Fin q) := by ring
      _ ≤ a * q ^ q := h4
      _ = q * (a * q ^ (q - 1)) := by
          rw [show q ^ q = q * q ^ (q - 1) by rw [← pow_succ', Nat.sub_add_cancel hq]]
          ring
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact_mod_cast h5

end GraphCity.LocalPatterns
