/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Random.BinomialGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Random graphs of large girth

If `p ≤ 1 / 2`, then the binomial random graph `G(V, p)` has no cycle of length at most `g` with
probability at least `exp(-2 ∑ (|V| p) ^ l)`, where `l` runs from `1` to `g`
(`exp_le_prob_largeGirth`). So for `p = D / |V|` the probability is bounded below by a positive
constant which does not depend on `|V|`.

## Proof

Let `Q` be the set of edges of a possible cycle of length `l`. The probability that not all pairs in
`Q` are edges is `1 - p ^ l ≥ exp(-2 p ^ l)`. These events are closed under deleting edges, and
there are at most `|V| ^ l` of them for each `l`. Use Harris' inequality for all of them.

## References

* P. Erdős, A. Rényi, *On the evolution of random graphs*, Magyar Tud. Akad. Mat. Kutató Int. Közl.
  5 (1960) 17–61.
-/

namespace GraphCity.BinomialGraph

open Finset SimpleGraph MeasureTheory unitInterval

variable {V : Type*} [Fintype V] {p : I} {S S' : Set (SimpleGraph V)} {g : ℕ}

/-- The graph has no cycle of length at most `g`. -/
def LargeGirth (g : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → g < p.length

omit [Fintype V] in
theorem LargeGirth.mono {G H : SimpleGraph V} (hGH : G ≤ H) (h : LargeGirth g H) :
    LargeGirth g G := fun v p hp ↦ by
  have := h v (p.mapLe hGH) (hp.mapLe hGH)
  rwa [Walk.length_mapLe] at this

open Classical in
/-- The pairs of consecutive vertices of a closed sequence. -/
noncomputable def cyc {l : ℕ} (v : Fin (l + 1) → V) : Finset (Sym2 V) :=
  univ.image fun j ↦ s(v j, v (j + 1))

omit [Fintype V] in
theorem exists_cyc {G : SimpleGraph V} {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    ∃ (l : ℕ) (v : Fin (l + 1) → V), l + 1 = p.length ∧ (cyc v).card = l + 1 ∧
      ∀ e ∈ cyc v, e ∈ G.edgeSet := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, p.length = l + 1 := ⟨p.length - 1, by have := hp.three_le_length; omega⟩
  have hlt : ∀ j : Fin (l + 1), j.1 < p.edges.length := fun j ↦ by
    rw [Walk.length_edges, hl]; exact j.2
  have h : ∀ j : Fin (l + 1), s(p.getVert j, p.getVert (j + 1 : Fin (l + 1))) =
      p.edges[j.1]'(hlt j) := by
    intro j
    have he : p.edges[j.1]'(hlt j) = s(p.getVert j, p.getVert (j.1 + 1)) := p.getElem_edges _
    rw [he]
    rcases Nat.lt_or_ge (j.1 + 1) (l + 1) with h | h
    · rw [Fin.val_add_one_of_lt' h]
    · have h1 : j.1 = l := by omega
      have h2 : j = Fin.last l := Fin.ext h1
      rw [h2, Fin.last_add_one, Fin.val_last, Fin.val_zero, p.getVert_zero, ← hl, p.getVert_length]
  refine ⟨l, fun j ↦ p.getVert j, hl.symm, ?_, fun e he ↦ ?_⟩
  · rw [cyc, card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b hab
    simp only [h] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.isCircuit.isTrail.edges_nodup).1 hab)
  · obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rw [h]
    exact p.edges_subset_edgeSet (List.getElem_mem _)

theorem exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 := Real.add_one_le_exp (2 * x)
  rw [Real.exp_neg]
  calc (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ := inv_anti₀ (by linarith) h2
    _ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith

/-- **Large girth has positive probability.** -/
theorem exp_le_prob_largeGirth (hp : (p : ℝ) ≤ 1 / 2) :
    Real.exp (-(2 * ∑ l ∈ range g, ((Fintype.card V : ℝ) * p) ^ (l + 1))) ≤
      prob p {G : SimpleGraph V | LargeGirth g G} := by
  classical
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  let J : Finset (Σ l : Fin g, Fin (l + 1) → V) := univ.filter fun c ↦
    (cyc c.2).card = c.1 + 1 ∧ cyc c.2 ⊆ pairs V
  let S : (Σ l : Fin g, Fin (l + 1) → V) → Set (SimpleGraph V) := fun c ↦
    {G | ∀ e ∈ cyc c.2, e ∈ G.edgeSet}ᶜ
  have hS : ∀ c ∈ J, prob p (S c) = 1 - (p : ℝ) ^ (c.1.1 + 1) := by
    intro c hc
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    have := prob_add_compl (p := p) (S := {G : SimpleGraph V | ∀ e ∈ cyc c.2, e ∈ G.edgeSet})
    rw [prob_contains h2, h1] at this
    linarith
  have hdec : ∀ c ∈ J, Decreasing (S c) := fun c _ G H hGH hH h ↦
    hH fun e he ↦ edgeSet_mono hGH (h e he)
  have h1 : (⋂ c ∈ J, S c) ⊆ {G : SimpleGraph V | LargeGirth g G} := by
    intro G hG x q hq
    by_contra hle
    obtain ⟨l, v, hl, hc, he⟩ := exists_cyc q hq
    have hlg : l < g := by omega
    have hmem : (⟨⟨l, hlg⟩, v⟩ : Σ l : Fin g, Fin (l + 1) → V) ∈ J :=
      mem_filter.2 ⟨mem_univ _, hc, fun e h ↦ mem_pairs.2 (G.not_isDiag_of_mem_edgeSet (he e h))⟩
    exact Set.mem_iInter₂.1 hG _ hmem he
  refine le_trans ?_ ((prod_prob_le_biInter J S hdec).1.trans (prob_mono h1))
  have hpow : ∀ l : ℕ, (p : ℝ) ^ (l + 1) ≤ 1 / 2 := fun l ↦
    (pow_le_of_le_one hp0 p.2.2 (by omega)).trans hp
  calc Real.exp (-(2 * ∑ l ∈ range g, ((Fintype.card V : ℝ) * p) ^ (l + 1)))
      ≤ Real.exp (∑ c ∈ J, -(2 * (p : ℝ) ^ (c.1.1 + 1))) := by
        rw [sum_neg_distrib, ← mul_sum]
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
        calc ∑ c ∈ J, (p : ℝ) ^ (c.1.1 + 1)
            ≤ ∑ c : Σ l : Fin g, Fin (l + 1) → V, (p : ℝ) ^ (c.1.1 + 1) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
          _ = _ := by
              rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
                (fun l ↦ ((Fintype.card V : ℝ) * p) ^ (l + 1))]
              refine sum_congr rfl fun l _ ↦ ?_
              dsimp only
              rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_pow]
              push_cast
              ring
    _ = ∏ c ∈ J, Real.exp (-(2 * (p : ℝ) ^ (c.1.1 + 1))) := Real.exp_sum _ _
    _ ≤ ∏ c ∈ J, prob p (S c) := prod_le_prod (fun _ _ ↦ (Real.exp_pos _).le) fun c hc ↦ by
        rw [hS c hc]
        exact exp_le_one_sub (by positivity) (hpow _)

end GraphCity.BinomialGraph
