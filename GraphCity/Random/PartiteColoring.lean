/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Extremal.SparseReplacement
import GraphCity.Random.ColorClasses
import GraphCity.Random.Density
import GraphCity.Random.LargeGirth
import Mathlib.Probability.ConditionalProbability

/-!
# Random graphs with a given number of colours

Take the binomial random graph `G(n, D / n)` and condition on it being `k`-colourable without cycles
of length at most `g`. For large fixed `D` this is a very unlikely event, but we show what such a
graph looks like: with probability tending to `1`, it has a proper colouring `π` with `k` colours
such that all colour classes are nonempty, and any two sets which contain a fraction `1 / q` of two
different colour classes are joined by an edge (`Strong k q G`). In particular its chromatic number
is `k`.

## Proof

Write `M(π)` for the number of pairs of different vertices with the same colour in `π`. The
probability that `π` is a proper colouring is `(1 - p) ^ M(π)`. Let `π₀` have classes of almost
equal size, and `M₀ = M(π₀)`. If the class sizes of `π` are `nᵢ`, then `2 M(π) + n = ∑ nᵢ²`, so
convexity gives:

* `M(π) + k ≥ M₀`, and
* `M(π) + k ≥ M₀ + n² / (8 k²)` if some class has at most `n / (2 k)` elements.

Suppose that `π` is proper but not as claimed. If all classes are larger than `n / (2 k)`, then
there are sets `S`, `T` of size at least `n / (2 k q)` in two different classes, which are not
joined by an edge. For given `S`, `T` the probability is `(1 - p) ^ (M(π) + |S| |T|)`. So in all
cases there is an exponent of at least `M₀ - k + δ n²` with `δ = 1 / (8 k⁴)`. There are at most `k ^
n 4 ^ n` triples `(π, S, T)`. Hence the probability that a bad `π` exists is at most
`(1 - p) ^ M₀ 2 ^ k (4 k) ^ n exp(-δ D n)`.

On the other hand, by Harris' inequality, the probability that `π₀` is proper and there are no short
cycles is at least `c (1 - p) ^ M₀`, where `c > 0` does not depend on `n`. If `exp(δ D) ≥ 8 k`, then
the quotient of the two is at most `2 ^ k 2 ^ (-n) / c`, which tends to `0`.
-/

namespace GraphCity.BinomialGraph

open Finset SimpleGraph MeasureTheory unitInterval GraphCity.SparseReplacement

variable {V : Type*} [Fintype V] {k q g : ℕ} {p : I}


/-- `G` has a proper colouring with `k` colours, all of them used, such that sets which contain a
fraction `1 / q` of two different colour classes are joined by an edge. -/
def Strong (k q : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ π : V → Fin k, (∀ x y, G.Adj x y → π x ≠ π y) ∧ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib
  π)

theorem Strong.not_colorable {G : SimpleGraph V} (h : Strong k q G) {m : ℕ} (hm : m ≤ q)
    (hmk : m < k) : ¬ G.Colorable m := by
  obtain ⟨π, -, hB⟩ := h
  intro h
  have := (hB.colorable hm h).chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin] at this
  exact absurd (by exact_mod_cast this) (not_le.2 hmk)

theorem prob_proper (π : V → Fin k) :
    prob p {G : SimpleGraph V | ∀ x y, G.Adj x y → π x ≠ π y} = (1 - p : ℝ) ^ (mono π).card := by
  rw [← prob_avoid (mono_subset π)]
  congr 1
  ext G
  constructor
  · intro h e he heG
    induction e with
    | h x y => exact h x y heG (mk_mem_mono.1 he).2
  · intro h x y hxy hπ
    exact h s(x, y) (mk_mem_mono.2 ⟨hxy.ne, hπ⟩) hxy

theorem prob_proper_not_joined {π : V → Fin k} {i j : Fin k} (hij : i ≠ j) {S T : Finset V}
    (hS : S ⊆ fib π i) (hT : T ⊆ fib π j) :
    prob p {G : SimpleGraph V | (∀ x y, G.Adj x y → π x ≠ π y) ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y} =
      (1 - p : ℝ) ^ ((mono π).card + S.card * T.card) := by
  classical
  have hd : ∀ x ∈ S, ∀ y ∈ T, π x ≠ π y := fun x hx y hy ↦ by
    rw [mem_fib.1 (hS hx), mem_fib.1 (hT hy)]; exact hij
  have hST : Disjoint S T := Finset.disjoint_left.2 fun x hx hx' ↦ hd x hx x hx' rfl
  have h1 : Disjoint (mono π) (cross S T) := by
    refine Finset.disjoint_left.2 fun e he he' ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_cross.1 he'
    exact hd x hx y hy (mk_mem_mono.1 he).2
  have h2 : mono π ∪ cross S T ⊆ pairs V := by
    refine union_subset (mono_subset π) fun e he ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_cross.1 he
    exact mem_pairs.2 fun h ↦ hd x hx y hy (congrArg π (Sym2.mk_isDiag_iff.1 h))
  rw [← card_cross hST, ← card_union_of_disjoint h1, ← prob_avoid h2]
  congr 1
  ext G
  constructor
  · rintro ⟨h, h'⟩ e he heG
    rcases mem_union.1 he with he | he
    · induction e with
      | h x y => exact h x y heG (mk_mem_mono.1 he).2
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_cross.1 he
      exact h' x hx y hy heG
  · intro h
    exact ⟨fun x y hxy hπ ↦ h s(x, y) (mem_union_left _ (mk_mem_mono.2 ⟨hxy.ne, hπ⟩)) hxy,
      fun x hx y hy hxy ↦ h s(x, y) (mem_union_right _ (mem_cross.2 ⟨x, hx, y, hy, rfl⟩)) hxy⟩

theorem pow_le_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) {M N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : M + r ≤ N + k) : (1 - x) ^ N ≤ 2 ^ k * Real.exp (-(x * r)) * (1 - x) ^ M := by
  have h2 : M ≤ N + k := by
    have : (M : ℝ) ≤ N + k := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h2
  have h3 : r ≤ s := by
    have : (N + k : ℝ) = M + s := by exact_mod_cast hs
    linarith
  have h4 : (1 : ℝ) ≤ 2 ^ k * (1 - x) ^ k := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have h5 : (1 - x) ^ s ≤ Real.exp (-(x * r)) := by
    calc (1 - x) ^ s ≤ Real.exp (-x) ^ s :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) s
      _ = Real.exp (s * -x) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have h6 : 0 ≤ (1 - x) ^ N := pow_nonneg (by linarith) _
  have h7 : 0 ≤ (1 - x) ^ M := pow_nonneg (by linarith) _
  calc (1 - x) ^ N ≤ (2 ^ k * (1 - x) ^ k) * (1 - x) ^ N := le_mul_of_one_le_left h6 h4
    _ = 2 ^ k * (1 - x) ^ (N + k) := by ring
    _ = 2 ^ k * (1 - x) ^ s * (1 - x) ^ M := by rw [hs, pow_add]; ring
    _ ≤ _ := by gcongr

/-- The probability that some proper colouring with `k` colours is not as in `Strong`. -/
theorem prob_not_replacement_le [Nonempty V] (hp : (p : ℝ) ≤ 1 / 2) (hk : 0 < k) (hq : 0 < q)
    (hqk : q ≤ k) {π₀ : V → Fin k} (h₀ : ∀ c, k * (fib π₀ c).card ≤ Fintype.card V + k ∧
      Fintype.card V ≤ k * (fib π₀ c).card + k) :
    prob p {G : SimpleGraph V | ∃ π : V → Fin k, (∀ x y, G.Adj x y → π x ≠ π y) ∧
      ¬ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib π)} ≤
    (4 * k) ^ Fintype.card V * (2 ^ k * Real.exp (-(p * ((Fintype.card V : ℝ) ^ 2 / (8 * k ^ 4)))) *
      (1 - p : ℝ) ^ (mono π₀).card) := by
  classical
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set r : ℝ := (Fintype.card V : ℝ) ^ 2 / (8 * k ^ 4) with hr
  have hr0 : 0 ≤ r := by positivity
  set x : ℝ := 2 ^ k * Real.exp (-(p * r)) * (1 - p : ℝ) ^ (mono π₀).card with hx
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hrk : r ≤ (Fintype.card V : ℝ) ^ 2 / (8 * k ^ 2) := by
    rw [hr]
    gcongr
    norm_num
  have h1 : ∀ π : V → Fin k, prob p {G : SimpleGraph V | (∀ x y, G.Adj x y → π x ≠ π y) ∧
      ¬ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib π)} ≤ 4 ^ Fintype.card V * x := by
    intro π
    by_cases hc : ∃ c, 2 * k * (fib π c).card ≤ Fintype.card V
    · calc _ ≤ prob p {G : SimpleGraph V | ∀ x y, G.Adj x y → π x ≠ π y} :=
            prob_mono fun G hG ↦ hG.1
        _ ≤ x := by
          rw [prob_proper]
          exact pow_le_of_le_half hp0 hp hr0 (card_mono_balanced hk h₀ (.inr ⟨hrk, hc⟩))
        _ ≤ _ := le_mul_of_one_le_left hx0 (one_le_pow₀ (by norm_num))
    · push Not at hc
      let B : Finset V × Finset V → Set (SimpleGraph V) := fun ST ↦
        {G | (∀ x y, G.Adj x y → π x ≠ π y) ∧ (∀ x ∈ ST.1, ∀ y ∈ ST.2, ¬ G.Adj x y) ∧
          ∃ i j, i ≠ j ∧ ST.1 ⊆ fib π i ∧ ST.2 ⊆ fib π j ∧ (fib π i).card ≤ q * ST.1.card ∧
            (fib π j).card ≤ q * ST.2.card}
      have h2 : {G : SimpleGraph V | (∀ x y, G.Adj x y → π x ≠ π y) ∧
          ¬ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib π)} ⊆ ⋃ ST ∈ univ, B ST := by
        rintro G ⟨hG, hne⟩
        by_contra hG'
        refine hne ⟨fun c ↦ card_pos.1 ?_, fun i j hij S hS T hT hSc hTc ↦ ?_⟩
        · have := hc c
          by_contra h0
          rw [Nat.eq_zero_of_not_pos h0] at this
          omega
        · by_contra hno
          push Not at hno
          exact hG' (Set.mem_iUnion₂.2 ⟨(S, T), mem_univ _, hG, hno, i, j, hij, hS, hT, hSc, hTc⟩)
      have h3 : ∀ ST, prob p (B ST) ≤ x := by
        rintro ⟨S, T⟩
        by_cases h : ∃ i j, i ≠ j ∧ S ⊆ fib π i ∧ T ⊆ fib π j ∧ (fib π i).card ≤ q * S.card ∧
            (fib π j).card ≤ q * T.card
        · obtain ⟨i, j, hij, hS, hT, hSc, hTc⟩ := h
          refine (prob_mono (S' := {G : SimpleGraph V | (∀ x y, G.Adj x y → π x ≠ π y) ∧
            ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y}) fun G hG ↦ ⟨hG.1, hG.2.1⟩).trans
            ((prob_proper_not_joined hij hS hT).le.trans (pow_le_of_le_half hp0 hp hr0 ?_))
          have h4 := card_mono_balanced hk h₀ (π := π) (r := 0) (.inl le_rfl)
          have h5 : ∀ {c : Fin k} {U : Finset V}, (fib π c).card ≤ q * U.card →
              (Fintype.card V : ℝ) / (2 * k * k) ≤ U.card := by
            intro c U hU
            rw [div_le_iff₀ (by positivity)]
            have h6 : (Fintype.card V : ℝ) ≤ 2 * k * (fib π c).card := by exact_mod_cast (hc c).le
            have h7 : ((fib π c).card : ℝ) ≤ q * U.card := by exact_mod_cast hU
            calc (Fintype.card V : ℝ) ≤ 2 * k * (q * U.card) := h6.trans (by gcongr)
              _ ≤ 2 * k * (k * U.card) := by gcongr
              _ = _ := by ring
          have h8 : r ≤ S.card * T.card := by
            calc r ≤ (Fintype.card V : ℝ) / (2 * k * k) * ((Fintype.card V : ℝ) / (2 * k * k)) := by
                  rw [hr, div_mul_div_comm, ← sq (Fintype.card V : ℝ)]
                  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                  have : (0 : ℝ) ≤ k ^ 4 := by positivity
                  linarith [show (2 * k * k * (2 * k * k) : ℝ) = 4 * k ^ 4 by ring]
              _ ≤ _ := mul_le_mul (h5 hSc) (h5 hTc) (by positivity) (by positivity)
          push_cast
          linarith
        · refine le_trans (le_of_eq ?_) hx0
          rw [show B (S, T) = ∅ from Set.eq_empty_of_forall_notMem fun G hG ↦ h hG.2.2]
          simp [prob]
      calc _ ≤ prob p (⋃ ST ∈ univ, B ST) := prob_mono h2
        _ ≤ ∑ ST : Finset V × Finset V, prob p (B ST) := prob_biUnion_le _ _
        _ ≤ ∑ _ST : Finset V × Finset V, x := sum_le_sum fun ST _ ↦ h3 ST
        _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul]
          push_cast
          rw [← mul_pow]
          norm_num
  calc _ ≤ prob p (⋃ π ∈ (univ : Finset (V → Fin k)), {G : SimpleGraph V |
          (∀ x y, G.Adj x y → π x ≠ π y) ∧
            ¬ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib π)}) := by
        refine prob_mono fun G hG ↦ ?_
        obtain ⟨π, hπ⟩ := hG
        exact Set.mem_iUnion₂.2 ⟨π, mem_univ _, hπ⟩
    _ ≤ ∑ π : V → Fin k, 4 ^ Fintype.card V * x :=
        (prob_biUnion_le _ _).trans (sum_le_sum fun π _ ↦ h1 π)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_pow]
        push_cast
        ring

/-- A lower bound for the probability of being `k`-colourable without short cycles. -/
theorem le_prob_colorable_largeGirth (hp : (p : ℝ) ≤ 1 / 2) (π₀ : V → Fin k) :
    Real.exp (-(2 * ∑ l ∈ range g, ((Fintype.card V : ℝ) * p) ^ (l + 1))) *
      (1 - p : ℝ) ^ (mono π₀).card ≤
        prob p {G : SimpleGraph V | G.Colorable k ∧ LargeGirth g G} := by
  have h1 : Decreasing {G : SimpleGraph V | ∀ x y, G.Adj x y → π₀ x ≠ π₀ y} :=
    fun G H hGH hH x y hxy ↦ hH x y (hGH hxy)
  have h2 : Decreasing {G : SimpleGraph V | LargeGirth g G} := fun G H hGH hH ↦ hH.mono hGH
  calc _ ≤ prob p {G : SimpleGraph V | LargeGirth g G} *
        prob p {G : SimpleGraph V | ∀ x y, G.Adj x y → π₀ x ≠ π₀ y} := by
        rw [prob_proper]
        exact mul_le_mul_of_nonneg_right (exp_le_prob_largeGirth hp)
          (pow_nonneg (by linarith [p.2.2]) _)
    _ ≤ _ := prob_mul_le_inter h2 h1
    _ ≤ _ := prob_mono (S' := {G : SimpleGraph V | G.Colorable k ∧ LargeGirth g G})
        fun G hG ↦ ⟨⟨Coloring.mk π₀ fun {x y} h ↦ hG.2 x y h⟩, hG.1⟩

/-- **Random `k`-colourable graphs of large girth.** Let `D ≥ 64 k ^ 5`. Among the graphs `G(n, D /
n)` which are `k`-colourable without cycles of length at most `g`, all but a fraction of
`O(2 ^ (-n))` are strongly `k`-coloured. -/
theorem prob_not_strong_le (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ k) {D : ℝ} (hD : 64 * k ^ 5 ≤ D)
    {n : ℕ} (hn : 2 * D ≤ n) :
    0 < prob (density D n) {G : SimpleGraph (Fin n) | G.Colorable k ∧ LargeGirth g G} ∧
    prob (density D n) {G : SimpleGraph (Fin n) | (G.Colorable k ∧ LargeGirth g G) ∧
      ¬ Strong k q G} ≤ 2 ^ k * Real.exp (2 * ∑ l ∈ range g, D ^ (l + 1)) * (1 / 2) ^ n *
        prob (density D n) {G : SimpleGraph (Fin n) | G.Colorable k ∧ LargeGirth g G} := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hp := coe_density hD0.le (n := n) (by linarith)
  have hp2 : (density D n : ℝ) ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ hn0]; linarith
  obtain ⟨π₀, h₀⟩ := exists_balanced (Fin n) hk
  have h1 := prob_not_replacement_le hp2 hk hq hqk h₀
  have h2 := le_prob_colorable_largeGirth (g := g) hp2 π₀
  rw [Fintype.card_fin] at h1 h2
  have h3 : (n : ℝ) * density D n = D := by rw [hp]; field_simp
  rw [h3] at h2
  set x : ℝ := (1 - density D n : ℝ) ^ (mono π₀).card with hx
  have hx0 : 0 < x := pow_pos (by linarith) _
  set E : ℝ := ∑ l ∈ range g, D ^ (l + 1) with hE
  refine ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) hx0) h2, ?_⟩
  have h4 : (4 * k : ℝ) ^ n * Real.exp (-(density D n * ((n : ℝ) ^ 2 / (8 * k ^ 4)))) ≤
      (1 / 2) ^ n := by
    have h5 : Real.exp (-(density D n * ((n : ℝ) ^ 2 / (8 * k ^ 4)))) ≤ (1 / (8 * k) : ℝ) ^ n := by
      have h6 : (8 * k : ℝ) ≤ D / (8 * k ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [show (8 * k * (8 * k ^ 4) : ℝ) = 64 * k ^ 5 by ring]
      have h7 : (8 * k : ℝ) ≤ Real.exp (8 * k) := by linarith [Real.add_one_le_exp (8 * k : ℝ)]
      calc _ ≤ Real.exp (n * -(8 * k)) := by
            refine Real.exp_le_exp.2 ?_
            rw [hp, show D / n * ((n : ℝ) ^ 2 / (8 * k ^ 4)) = n * (D / (8 * k ^ 4)) by field_simp]
            nlinarith
        _ = Real.exp (-(8 * k)) ^ n := Real.exp_nat_mul _ _
        _ ≤ _ := by
            refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by positivity) h7
    calc _ ≤ (4 * k : ℝ) ^ n * (1 / (8 * k) : ℝ) ^ n := by gcongr
      _ = _ := by
          rw [← mul_pow]
          congr 1
          field_simp
          norm_num
  have h5 : 1 = Real.exp (2 * E) * Real.exp (-(2 * E)) := by
    rw [← Real.exp_add]; simp
  calc _ ≤ prob (density D n) {G : SimpleGraph (Fin n) | ∃ π : Fin n → Fin k,
          (∀ x y, G.Adj x y → π x ≠ π y) ∧
            ¬ IsReplacement G (⊤ : SimpleGraph (Fin k)) q (fib π)} := by
        refine prob_mono fun G hG ↦ ?_
        obtain ⟨⟨⟨c⟩, -⟩, hs⟩ := hG
        exact ⟨c, fun x y h ↦ c.valid h, fun h ↦ hs ⟨c, fun x y h ↦ c.valid h, h⟩⟩
    _ ≤ _ := h1
    _ = 2 ^ k * ((4 * k : ℝ) ^ n *
          Real.exp (-(density D n * ((n : ℝ) ^ 2 / (8 * k ^ 4))))) * x := by ring
    _ ≤ 2 ^ k * (1 / 2) ^ n * x := by gcongr
    _ = 2 ^ k * Real.exp (2 * E) * (1 / 2) ^ n * (Real.exp (-(2 * E)) * x) := by
        linear_combination (2 ^ k * (1 / 2) ^ n * x) * h5
    _ ≤ _ := by gcongr

/-- **Random `k`-colourable graphs of large girth.** Let `D ≥ 64 k ^ 5`, and condition the random
graph `G(n, D / n)` on being `k`-colourable without cycles of length at most `g`. Then the
probability that it is strongly `k`-coloured tends to `1`. -/
theorem tendsto_strong (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ k) {D : ℝ} (hD : 64 * k ^ 5 ≤ D) :
    Filter.Tendsto (fun n ↦ (ProbabilityTheory.cond (SimpleGraph.binomialRandom (Fin n) (density D
    n)) {G | G.Colorable k ∧ LargeGirth g G}).real {G | Strong k q G}) Filter.atTop (nhds 1) := by
  refine tendsto_cond_one (ε := fun n ↦ 2 ^ k * Real.exp (2 * ∑ l ∈ range g, D ^ (l + 1)) *
    (1 / 2) ^ n) ?_ ?_
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 ^ k * Real.exp (2 * ∑ l ∈ range g, D ^ (l + 1)))
  · filter_upwards [Filter.eventually_ge_atTop ⌈2 * D⌉₊] with n hn
    exact prob_not_strong_le hk hq hqk hD (Nat.ceil_le.1 hn)

end GraphCity.BinomialGraph
