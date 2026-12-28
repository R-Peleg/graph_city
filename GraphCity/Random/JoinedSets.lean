/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Random.ColorClasses
import GraphCity.Random.Density
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Large sets of vertices in a random graph are joined by edges

`prob_not_joined_le`: let `D ≥ 72 q ^ 2`. In the random graph `G(n, D / n)` any two sets of at least
`n / q` vertices, possibly overlapping, are joined by an edge, except with probability at most
`2 ^ (-n)`.

## Proof

Two sets with at least `n / q ≥ 2` vertices contain disjoint sets `S`, `T` with at least `n / (3 q)`
vertices. For given `S` and `T` the probability that there is no edge between them is
`(1 - D / n) ^ (|S| |T|) ≤ exp(-D n / (9 q ^ 2)) ≤ exp(-8 n)`. There are `4 ^ n` pairs `(S, T)`.
-/

namespace GraphCity.BinomialGraph

open Finset SimpleGraph MeasureTheory unitInterval

variable {V : Type*} [Fintype V] {q : ℕ} {p : I}

/-- Any two sets which contain at least a fraction `1 / q` of the vertices are joined by an edge. -/
def Joined (q : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ S T : Finset V, Fintype.card V ≤ q * S.card → Fintype.card V ≤ q * T.card →
    ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

theorem prob_no_edge {S T : Finset V} (h : Disjoint S T) :
    prob p {G : SimpleGraph V | ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y} =
      (1 - p : ℝ) ^ (S.card * T.card) := by
  have h2 : cross S T ⊆ pairs V := by
    intro e he
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_cross.1 he
    refine mem_pairs.2 fun h' ↦ Finset.disjoint_left.1 h hx ?_
    rwa [Sym2.mk_isDiag_iff.1 h']
  rw [← card_cross h, ← prob_avoid h2]
  congr 1
  ext G
  constructor
  · intro h' e he heG
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_cross.1 he
    exact h' x hx y hy heG
  · exact fun h' x hx y hy hxy ↦ h' s(x, y) (mem_cross.2 ⟨x, hx, y, hy, rfl⟩) hxy

omit [Fintype V] in
/-- Large sets contain large disjoint sets. -/
theorem exists_disjoint_subsets {S T : Finset V} {n : ℕ} (hq : 0 < q) (hn : 2 * q ≤ n)
    (hS : n ≤ q * S.card) (hT : n ≤ q * T.card) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧ n ≤ 3 * q * S'.card ∧ n ≤ 3 * q * T'.card := by
  classical
  obtain ⟨m, hm, hm'⟩ : ∃ m, n ≤ q * m ∧ ∀ a, n ≤ q * a → m ≤ a := by
    have : ∃ m, n ≤ q * m := ⟨_, hS⟩
    exact ⟨Nat.find this, Nat.find_spec this, fun a ha ↦ Nat.find_min' this ha⟩
  have hm2 : 2 ≤ m := by
    by_contra h
    have : q * m ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
    omega
  obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (show m / 2 ≤ S.card by have := hm' _ hS; omega)
  have h1 : m / 2 ≤ (T \ S').card := by
    have h2 := le_card_sdiff S' T
    have h3 := hm' _ hT
    omega
  have h2 : ∀ a, m / 2 ≤ a → n ≤ 3 * q * a := fun a ha ↦ by
    calc n ≤ q * m := hm
      _ ≤ q * (3 * a) := Nat.mul_le_mul_left q (by omega)
      _ = 3 * q * a := by ring
  exact ⟨S', hS', T \ S', sdiff_subset, disjoint_sdiff, h2 _ hc.ge, h2 _ h1⟩

/-- **Large sets are joined.** -/
theorem prob_not_joined_le (hq : 0 < q) {D : ℝ} (hD : 72 * q ^ 2 ≤ D) {n : ℕ} (hn : D ≤ n) :
    prob (density D n) {G : SimpleGraph (Fin n) | ¬ Joined q G} ≤ (1 / 2) ^ n := by
  classical
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := coe_density hD0.le hn
  have hn2 : 2 * q ≤ n := by
    have : (2 * q : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  let B : Finset (Fin n) × Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun ST ↦
    {G | (∀ x ∈ ST.1, ∀ y ∈ ST.2, ¬ G.Adj x y) ∧ Disjoint ST.1 ST.2 ∧
      n ≤ 3 * q * ST.1.card ∧ n ≤ 3 * q * ST.2.card}
  have h1 : {G : SimpleGraph (Fin n) | ¬ Joined q G} ⊆ ⋃ ST ∈ univ, B ST := by
    intro G hG
    simp only [Joined, Fintype.card_fin, Set.mem_ofPred_eq, not_forall] at hG
    obtain ⟨S, T, hS, hT, hno⟩ := hG
    obtain ⟨S', hS', T', hT', hd, h1, h2⟩ := exists_disjoint_subsets hq hn2 hS hT
    exact Set.mem_iUnion₂.2 ⟨(S', T'), mem_univ _,
      fun x hx y hy hxy ↦ hno ⟨x, hS' hx, y, hT' hy, hxy⟩, hd, h1, h2⟩
  have h2 : ∀ ST, prob (density D n) (B ST) ≤ Real.exp (-8) ^ n := by
    rintro ⟨S, T⟩
    by_cases h : Disjoint S T ∧ n ≤ 3 * q * S.card ∧ n ≤ 3 * q * T.card
    · obtain ⟨hd, hS, hT⟩ := h
      refine (prob_mono (S' := {G : SimpleGraph (Fin n) | ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y})
        fun G hG ↦ hG.1).trans ?_
      rw [prob_no_edge hd, ← Real.exp_nat_mul]
      have h3 : (0 : ℝ) ≤ 1 - density D n := by linarith [(density D n).2.2]
      calc (1 - density D n : ℝ) ^ (S.card * T.card)
          ≤ Real.exp (-(density D n : ℝ)) ^ (S.card * T.card) :=
            pow_le_pow_left₀ h3 (Real.one_sub_le_exp_neg _) _
        _ = Real.exp ((S.card * T.card : ℕ) * -(density D n : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have hS' : (n : ℝ) ≤ 3 * q * S.card := by exact_mod_cast hS
          have hT' : (n : ℝ) ≤ 3 * q * T.card := by exact_mod_cast hT
          have h4 : (n : ℝ) * n ≤ 9 * q ^ 2 * (S.card * T.card) := by
            calc (n : ℝ) * n ≤ (3 * q * S.card) * (3 * q * T.card) :=
                  mul_le_mul hS' hT' hn0.le (by positivity)
              _ = _ := by ring
          have h5 : (n : ℝ) * 8 ≤ S.card * T.card * (D / n) := by
            rw [mul_div_assoc', le_div_iff₀ hn0]
            have h6 : 72 * (q : ℝ) ^ 2 * (S.card * T.card) ≤ D * (S.card * T.card) := by gcongr
            nlinarith
          rw [hp]
          push_cast
          linarith
    · refine le_trans (le_of_eq ?_) (pow_nonneg (Real.exp_pos _).le n)
      rw [show B (S, T) = ∅ from Set.eq_empty_of_forall_notMem fun G hG ↦ h hG.2]
      simp [prob]
  have h3 : 4 * Real.exp (-8) ≤ 1 / 2 := by
    have h4 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have h5 := inv_anti₀ (by norm_num) h4
    rw [Real.exp_neg]
    linarith
  calc _ ≤ ∑ ST : Finset (Fin n) × Finset (Fin n), prob (density D n) (B ST) :=
        (prob_mono h1).trans (prob_biUnion_le _ _)
    _ ≤ ∑ _ST : Finset (Fin n) × Finset (Fin n), Real.exp (-8) ^ n := sum_le_sum fun ST _ ↦ h2 ST
    _ = (4 * Real.exp (-8)) ^ n := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← mul_pow, ← mul_pow]
        norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 n

end GraphCity.BinomialGraph
