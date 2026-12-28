/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Random generators of the group `(ℤ/2) ^ m`

For each `η > 0` there are `D` elements of `(ℤ/2) ^ m`, for some `m` and `D`, such that no five of
them, with repetitions, have sum zero, and such that for every character `χ` the sum of the values
of `χ` is at least `- η D`. So the Cayley graph with these generators has no closed walk of length
`5`, and its least eigenvalue is at least `- η` times the degree.

## Main result

* `exists_generators`

## Proof

Take `D` independent uniform elements. Five of them have sum zero with probability `2 ^ (-m)`, since
one of them occurs an odd number of times. For a nontrivial character `χ` the values are independent
signs, and by the exponential moment method the sum is less than `- η D` with probability at most
`exp (- η ^ 2 D / 2)`. So it is enough that `D ^ 5 / 2 ^ m + 2 ^ m exp (- η ^ 2 D / 2) < 1`. Take
`D = K m` with `K η ^ 2 ≥ 4` and `m` large.

This is a version of a theorem of Alon and Roichman for this group.

## Reference

* N. Alon, Y. Roichman, *Random Cayley graphs and expanders*, Random Structures Algorithms 5 (1994)
  271–284.
-/

namespace GraphCity.RandomCayley

open Finset Filter Topology

/-- The nontrivial character of `ℤ/2`. -/
def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b
  have h : ∀ a b : ZMod 2, (a + b = 0) = ((a = 0) = (b = 0)) := by decide
  intro a b
  simp only [sgn, h]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem sgn_eq (z : ZMod 2) : sgn z = 1 ∨ sgn z = -1 := by
  unfold sgn
  split_ifs <;> simp

variable {m D : ℕ}

/-- The character of `(ℤ/2) ^ m` which belongs to `x`. -/
def char (x s : Fin m → ZMod 2) : ℝ := sgn (∑ i, x i * s i)

theorem char_add (x s s' : Fin m → ZMod 2) : char x (s + s') = char x s * char x s' := by
  simp only [char, Pi.add_apply, mul_add, sum_add_distrib, sgn_add]

theorem char_comm (x s : Fin m → ZMod 2) : char x s = char s x := by
  simp only [char, mul_comm]

theorem exists_char_eq_neg_one {x : Fin m → ZMod 2} (hx : x ≠ 0) : ∃ e, char x e = -1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨Pi.single i 1, ?_⟩
  have h1 : ∑ j, x j * (Pi.single i 1 : Fin m → ZMod 2) j = x i := by
    rw [sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun h ↦ absurd (mem_univ i) h), Pi.single_eq_same, mul_one]
  simp only [char, h1, sgn]
  exact if_neg hi

/-- The exponential moment of one character value. -/
theorem sum_exp_char_le {x : Fin m → ZMod 2} (hx : x ≠ 0) (l : ℝ) :
    ∑ s, Real.exp (-(l * char x s)) ≤ (2 : ℝ) ^ m * Real.exp (l ^ 2 / 2) := by
  obtain ⟨e, he⟩ := exists_char_eq_neg_one hx
  have h1 : ∑ s, Real.exp (-(l * char x s)) = ∑ s, Real.exp (l * char x s) := by
    refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun s ↦ ?_
    rw [Equiv.coe_addRight, char_add, he]
    congr 1
    ring
  have h2 : ∑ s, Real.exp (-(l * char x s)) = ∑ _s : Fin m → ZMod 2, Real.cosh l := by
    have h3 : ∑ s, Real.exp (-(l * char x s)) =
        ∑ s, (Real.exp (l * char x s) + Real.exp (-(l * char x s))) / 2 := by
      rw [← sum_div, sum_add_distrib, ← h1]
      ring
    rw [h3]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← Real.cosh_eq]
    rcases sgn_eq (∑ i, x i * s i) with h | h
    · rw [char, h, mul_one]
    · rw [char, h, mul_neg_one, Real.cosh_neg]
  rw [h2, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  gcongr
  exact Real.cosh_le_exp_half_sq l

/-- Few sequences have a small character sum. -/
theorem card_bad_char_le {x : Fin m → ZMod 2} (hx : x ≠ 0) {η : ℝ}
    (hη : 0 ≤ η) : ((univ.filter fun S : Fin D → Fin m → ZMod 2 ↦ ∑ k, char x (S k) < -(η * D)).card
    : ℝ) ≤ ((2 : ℝ) ^ m) ^ D * Real.exp (-(η ^ 2 * D / 2)) := by
  · have h1 : ∑ S : Fin D → Fin m → ZMod 2, Real.exp (-(η * ∑ k, char x (S k))) ≤
        ((2 : ℝ) ^ m * Real.exp (η ^ 2 / 2)) ^ D := by
      calc _ = ∑ S : Fin D → Fin m → ZMod 2, ∏ k, Real.exp (-(η * char x (S k))) := by
            refine sum_congr rfl fun S _ ↦ ?_
            rw [← Real.exp_sum, mul_sum, sum_neg_distrib]
        _ = ∏ _k : Fin D, ∑ s, Real.exp (-(η * char x s)) := by
            rw [prod_univ_sum, Fintype.piFinset_univ]
        _ ≤ _ := by
            rw [prod_const, card_univ, Fintype.card_fin]
            gcongr
            exact sum_exp_char_le hx η
    have h2 : ((univ.filter fun S : Fin D → Fin m → ZMod 2 ↦
        ∑ k, char x (S k) < -(η * D)).card : ℝ) * Real.exp (η * (η * D)) ≤
          ((2 : ℝ) ^ m * Real.exp (η ^ 2 / 2)) ^ D := by
      refine le_trans ?_ h1
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun S hS ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le)
      refine Real.exp_le_exp.2 ?_
      have := (mem_filter.1 hS).2.le
      nlinarith
    rw [← le_div_iff₀ (Real.exp_pos _)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring

/-- Few sequences have five elements, with repetitions, whose sum is zero. -/
theorem card_bad_sum_le (i : Fin 5 → Fin D) :
    2 ^ m * (univ.filter fun S : Fin D → Fin m → ZMod 2 ↦ ∑ j, S (i j) = 0).card ≤
      (2 ^ m) ^ D := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Odd (univ.filter fun j ↦ i j = k).card := by
    by_contra hne
    push Not at hne
    have h1 : Even (∑ k, (univ.filter fun j ↦ i j = k).card) :=
      even_sum _ fun k _ ↦ Nat.not_odd_iff_even.1 (hne k)
    rw [← card_eq_sum_card_fiberwise (fun j _ ↦ mem_univ (i j)), card_univ, Fintype.card_fin] at h1
    exact absurd h1 (by decide)
  have h1 : ∀ (S : Fin D → Fin m → ZMod 2) y, ∑ j, (S + Pi.single k y : Fin D → Fin m → ZMod 2) (i
  j) = (∑ j, S (i j)) + y := by
    intro S y
    simp only [Pi.add_apply, sum_add_distrib]
    congr 1
    have : ∀ j, (Pi.single k y : Fin D → Fin m → ZMod 2) (i j) = if i j = k then y else 0 := by
      intro j
      by_cases h : i j = k
      · rw [h, Pi.single_eq_same, if_pos rfl]
      · rw [Pi.single_eq_of_ne h, if_neg h]
    simp only [this]
    rw [← sum_filter, sum_const]
    obtain ⟨c, hc⟩ := hk
    rw [hc, add_nsmul, mul_nsmul', one_nsmul]
    have : 2 • (c • y) = 0 := by
      ext l
      simp only [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      exact CharTwo.add_self_eq_zero _
    rw [this, zero_add]
  let f : (Fin m → ZMod 2) × {S : Fin D → Fin m → ZMod 2 // ∑ j, S (i j) = 0} →
      (Fin D → Fin m → ZMod 2) := fun p ↦ p.2.1 + Pi.single k p.1
  have hf : Function.Injective f := by
    rintro ⟨y, S⟩ ⟨y', S'⟩ h
    have h2 : y = y' := by
      have h3 : ∑ j, f (y, S) (i j) = ∑ j, f (y', S') (i j) := by rw [h]
      simp only [f, h1, S.2, S'.2, zero_add] at h3
      exact h3
    subst h2
    exact Prod.ext rfl (Subtype.ext (add_right_cancel h))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_fin] at this
  exact this

/-- **Random generators.** -/
theorem exists_generators {η : ℝ} (hη : 0 < η) : ∃ (m D : ℕ) (S : Fin D → Fin m → ZMod 2), 0 < D ∧
    (∀ i : Fin 5 → Fin D, ∑ j, S (i j) ≠ 0) ∧ ∀ x, -(η * D) ≤ ∑ k, char x (S k) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / η ^ 2)
  have hK4 : 4 < K * η ^ 2 := (div_lt_iff₀ (by positivity)).1 hK
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · norm_num at hK4
    · exact h
  have hlim : Tendsto (fun m : ℕ ↦ (K : ℝ) ^ 5 * ((m : ℝ) ^ 5 / 2 ^ m)) atTop
      (𝓝 ((K : ℝ) ^ 5 * 0)) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨m, hm, hm1⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop 1)).exists
  let D := K * m
  have hD : 0 < D := Nat.mul_pos hK0 hm1
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  let B₁ : Finset (Fin D → Fin m → ZMod 2) :=
    univ.biUnion fun i : Fin 5 → Fin D ↦ univ.filter fun S ↦ ∑ j, S (i j) = 0
  let B₂ : Finset (Fin D → Fin m → ZMod 2) :=
    (univ.filter fun x : Fin m → ZMod 2 ↦ x ≠ 0).biUnion fun x ↦
      univ.filter fun S ↦ ∑ k, char x (S k) < -(η * D)
  have h1 : (B₁.card : ℝ) < 1 / 2 * ((2 : ℝ) ^ m) ^ D := by
    have h2 : 2 ^ m * B₁.card ≤ D ^ 5 * (2 ^ m) ^ D := by
      calc 2 ^ m * B₁.card ≤ 2 ^ m * ∑ i : Fin 5 → Fin D,
            (univ.filter fun S : Fin D → Fin m → ZMod 2 ↦ ∑ j, S (i j) = 0).card := by
              gcongr
              exact card_biUnion_le
        _ ≤ ∑ _i : Fin 5 → Fin D, (2 ^ m) ^ D := by
              rw [mul_sum]
              exact sum_le_sum fun i _ ↦ card_bad_sum_le i
        _ = _ := by simp
    have h3 : (2 : ℝ) ^ m * B₁.card ≤ (D : ℝ) ^ 5 * (2 ^ m) ^ D := by exact_mod_cast h2
    have h4 : (D : ℝ) ^ 5 < 1 / 2 * 2 ^ m := by
      have : (K : ℝ) ^ 5 * ((m : ℝ) ^ 5 / 2 ^ m) = (D : ℝ) ^ 5 / 2 ^ m := by
        simp only [D]
        push_cast
        ring
      rw [this, div_lt_iff₀ hP] at hm
      exact hm
    refine lt_of_mul_lt_mul_left (h3.trans_lt ?_) hP.le
    calc (D : ℝ) ^ 5 * (2 ^ m) ^ D < 1 / 2 * 2 ^ m * (2 ^ m) ^ D := by gcongr
      _ = _ := by ring
  have h2 : (B₂.card : ℝ) ≤ 1 / 2 * ((2 : ℝ) ^ m) ^ D := by
    have h3 : (B₂.card : ℝ) ≤ 2 ^ m * (((2 : ℝ) ^ m) ^ D * Real.exp (-(η ^ 2 * D / 2))) := by
      calc (B₂.card : ℝ) ≤ ∑ x : Fin m → ZMod 2 with x ≠ 0,
            ((univ.filter fun S : Fin D → Fin m → ZMod 2 ↦
              ∑ k, char x (S k) < -(η * D)).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ x : Fin m → ZMod 2 with x ≠ 0, ((2 : ℝ) ^ m) ^ D * Real.exp (-(η ^ 2 * D / 2)) :=
              sum_le_sum fun x hx ↦ card_bad_char_le (mem_filter.1 hx).2 hη.le
        _ ≤ ∑ _x : Fin m → ZMod 2, ((2 : ℝ) ^ m) ^ D * Real.exp (-(η ^ 2 * D / 2)) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
        _ = _ := by simp
    have h4 : Real.exp (-(η ^ 2 * D / 2)) ≤ Real.exp (-(2 * m)) := by
      refine Real.exp_le_exp.2 ?_
      have : (4 : ℝ) * m ≤ η ^ 2 * D := by
        simp only [D]
        push_cast
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      linarith
    have h5 : (2 : ℝ) ^ m * Real.exp (-(2 * m)) ≤ 1 / 2 := by
      have h6 : Real.exp (-(2 * m)) = (Real.exp (-2)) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have h7 : 2 * Real.exp (-2) ≤ 1 / 2 := by
        have h8 : (4 : ℝ) ≤ Real.exp 2 := by
          have h9 := Real.exp_one_gt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]
          nlinarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
        linarith
      rw [h6, ← mul_pow]
      exact (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans h7
    calc (B₂.card : ℝ) ≤ 2 ^ m * (((2 : ℝ) ^ m) ^ D * Real.exp (-(2 * m))) := by
          refine h3.trans ?_
          gcongr
      _ = 2 ^ m * Real.exp (-(2 * m)) * ((2 : ℝ) ^ m) ^ D := by ring
      _ ≤ _ := by gcongr
  obtain ⟨S, hS⟩ : ∃ S, S ∉ B₁ ∪ B₂ := by
    by_contra hne
    push Not at hne
    have h3 : (univ : Finset (Fin D → Fin m → ZMod 2)).card ≤ B₁.card + B₂.card :=
      (card_le_card fun S _ ↦ hne S).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin] at h3
    have h4 : ((2 : ℝ) ^ m) ^ D ≤ B₁.card + B₂.card := by exact_mod_cast h3
    linarith
  rw [mem_union, not_or] at hS
  refine ⟨m, D, S, hD, fun i hi ↦ hS.1 ?_, fun x ↦ ?_⟩
  · exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ S, hi⟩⟩
  · by_cases hx : x = 0
    · have : ∀ k, char x (S k) = 1 := by
        intro k
        simp [hx, char, sgn]
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    · by_contra hlt
      exact hS.2 (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩,
        mem_filter.2 ⟨mem_univ S, not_le.1 hlt⟩⟩)

end GraphCity.RandomCayley
