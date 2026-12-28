/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Graphs of large girth in which large sets are joined by edges

For all `k ≥ 2` and `g` there is a finite `k`-colourable graph `G` without cycles of length at most
`g`, such that any two sets of at least `|G| / (k - 1)` vertices, possibly overlapping, are joined
by an edge. In particular an independent set has fewer than `|G| / (k - 1)` vertices, so
`χ(G) = k`. This sharpens the theorem of Erdős that graphs of large girth and large chromatic number
exist.

## Proof

This is the probabilistic argument of Erdős, written as counting. Take `k` parts of size `m`, and a
random sequence of `K` pairs of vertices in different parts. A union bound shows that, with
probability more than `1/2`, for any two sets of `ε m` vertices in different parts and any `r`
places of the sequence, some other place holds a pair joining the two sets. The expected number of
short cycles is bounded by `r / 2`, for a constant `r`. So with probability at least `1/2` there are
at most `r` short cycles, and we remove one pair from each.

## Main results

* `exists_sparse_parts`: the graph with parts, in which small sets in different parts are joined.
* `exists_sparse_expander`

## Reference

* P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959) 34–38.
-/

namespace GraphCity.SparseExpander

open Finset SimpleGraph

section counting

variable {E : Type*} [Fintype E] [DecidableEq E] {K l : ℕ}

theorem card_forall_mem (B : Fin K → Finset E) :
    (univ.filter fun ω : Fin K → E ↦ ∀ i, ω i ∈ B i).card = ∏ i, (B i).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω
  simp [Fintype.mem_piFinset]

/-- Sequences whose entries outside `I` avoid `Q`. -/
theorem card_avoid (I : Finset (Fin K)) (Q : Finset E) :
    (univ.filter fun ω : Fin K → E ↦ ∀ i ∉ I, ω i ∉ Q).card =
      Fintype.card E ^ I.card * (Fintype.card E - Q.card) ^ (K - I.card) := by
  have h := card_forall_mem (fun i : Fin K ↦ if i ∈ I then (univ : Finset E) else Qᶜ)
  have h1 : (univ.filter fun ω : Fin K → E ↦ ∀ i ∉ I, ω i ∉ Q) =
      univ.filter fun ω : Fin K → E ↦ ∀ i, ω i ∈ if i ∈ I then (univ : Finset E) else Qᶜ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hi]
  rw [h1, h, ← Finset.prod_mul_prod_compl I]
  congr 1
  · rw [Finset.prod_congr rfl fun i hi ↦ by rw [if_pos hi], Finset.prod_const, card_univ]
  · rw [Finset.prod_congr rfl fun i hi ↦ by rw [if_neg (mem_compl.1 hi)], Finset.prod_const,
      card_compl, card_compl, Fintype.card_fin]

/-- Sequences with prescribed sets of at most two values at `l` different places. -/
theorem card_hit (ι : Fin l → Fin K) (hι : Function.Injective ι) (A : Fin l → Finset E)
    (hA : ∀ j, (A j).card ≤ 2) :
    (univ.filter fun ω : Fin K → E ↦ ∀ j, ω (ι j) ∈ A j).card * Fintype.card E ^ l ≤
      2 ^ l * Fintype.card E ^ K := by
  let B : Fin K → Finset E := fun i ↦ univ.filter fun e ↦ ∀ j, ι j = i → e ∈ A j
  have h1 : (univ.filter fun ω : Fin K → E ↦ ∀ j, ω (ι j) ∈ A j) =
      univ.filter fun ω : Fin K → E ↦ ∀ i, ω i ∈ B i := by
    ext ω
    simp only [B, mem_filter, mem_univ, true_and]
    exact ⟨fun h i j hj ↦ hj ▸ h j, fun h j ↦ h _ j rfl⟩
  have hB : ∀ j, B (ι j) = A j := by
    intro j
    ext e
    simp only [B, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h j rfl, fun h j' hj' ↦ hι hj' ▸ h⟩
  have hl : (univ.image ι).card = l := by
    rw [card_image_of_injective _ hι, card_univ, Fintype.card_fin]
  have hlK : l ≤ K := by
    have := card_le_univ (univ.image ι)
    rwa [hl, Fintype.card_fin] at this
  rw [h1, card_forall_mem, ← Finset.prod_mul_prod_compl (univ.image ι)]
  have h2 : ∏ i ∈ univ.image ι, (B i).card ≤ 2 ^ l := by
    rw [prod_image fun a _ b _ h ↦ hι h]
    calc ∏ j, (B (ι j)).card ≤ ∏ _j : Fin l, 2 :=
          prod_le_prod' fun j _ ↦ by rw [hB]; exact hA j
      _ = 2 ^ l := by simp
  have h3 : ∏ i ∈ (univ.image ι)ᶜ, (B i).card ≤ Fintype.card E ^ (K - l) := by
    calc ∏ i ∈ (univ.image ι)ᶜ, (B i).card ≤ ∏ _i ∈ (univ.image ι)ᶜ, Fintype.card E :=
          prod_le_prod' fun j _ ↦ card_le_univ _
      _ = _ := by rw [prod_const, card_compl, hl, Fintype.card_fin]
  calc _ ≤ 2 ^ l * Fintype.card E ^ (K - l) * Fintype.card E ^ l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlK]

end counting

/-- `(1 - 1 / M) ^ M ≤ 1 / 2`. -/
theorem one_sub_inv_pow_le {M : ℕ} (hM : 0 < M) : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / M)) := by
    have := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have h0 : 0 ≤ 1 - 1 / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hM']
    exact_mod_cast hM
  calc (1 - 1 / (M : ℝ)) ^ M ≤ Real.exp (-(1 / M)) ^ M := pow_le_pow_left₀ h0 h1 M
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.add_one_le_exp 1
      linarith

/-- Exponential growth beats polynomial growth. -/
theorem exists_large (a r : ℕ) : ∃ t : ℕ, r < t ∧ 2 * ((a : ℝ) * t) ^ r < 2 ^ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt r (one_lt_two (α := ℝ))
  have h' : ∀ᶠ t : ℕ in Filter.atTop, (t : ℝ) ^ r / 2 ^ t < 1 / (2 * (a : ℝ) ^ r + 1) :=
    h.eventually_lt_const (by positivity)
  obtain ⟨t, h1, h2⟩ := (h'.and (Filter.eventually_gt_atTop r)).exists
  refine ⟨t, h2, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have : 0 ≤ (t : ℝ) ^ r := by positivity
  rw [mul_pow]
  nlinarith

/-- The pairs of vertices in different parts. -/
abbrev Pair (k m : ℕ) : Type := {e : (Fin k × Fin m) × (Fin k × Fin m) // e.1.1 ≠ e.2.1}

theorem card_pair (k m : ℕ) : Fintype.card (Pair k m) = k * (k - 1) * m ^ 2 := by
  let e : Pair k m ≃ {p : Fin k × Fin k // p.1 ≠ p.2} × (Fin m × Fin m) :=
    { toFun := fun e ↦ (⟨(e.1.1.1, e.1.2.1), e.2⟩, (e.1.1.2, e.1.2.2))
      invFun := fun p ↦ ⟨((p.1.1.1, p.2.1), (p.1.1.2, p.2.2)), p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype]
  have : (univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2) = univ.offDiag := by
    ext p
    simp
  rw [this, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one, sq]

/-- The entries `i ∉ I` of `ω`, as edges. -/
def graphOf {k m K : ℕ} (ω : Fin K → Pair k m) (I : Finset (Fin K)) :
    SimpleGraph (Fin k × Fin m) where
  Adj x y := ∃ i ∉ I, (ω i).1 = (x, y) ∨ (ω i).1 = (y, x)
  symm := ⟨fun _ _ ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, _, h⟩ ↦ (ω i).2 (by rcases h with h | h <;> rw [h])⟩

/-- `v` runs along a closed walk of length `l`, whose edges are found at the places `ι` of `ω`. -/
def IsShort {k m K l : ℕ} (ω : Fin K → Pair k m) (v : Fin l → Fin k × Fin m)
    (ι : Fin l → Fin K) : Prop :=
  ∀ j : Fin l, (ω (ι j)).1 = (v j, v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩) ∨
    (ω (ι j)).1 = (v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩, v j)

/-- Short cycles use distinct entries of `ω`. -/
theorem exists_isShort_of_isCycle {k m K : ℕ} {ω : Fin K → Pair k m} {I : Finset (Fin K)}
    {x : Fin k × Fin m} (p : (graphOf ω I).Walk x x) (hp : p.IsCycle) :
    ∃ (v : Fin p.length → Fin k × Fin m) (ι : Fin p.length → Fin K), Function.Injective ι ∧
      IsShort ω v ι ∧ ∀ j, ι j ∉ I := by
  have h : ∀ j : Fin p.length, ∃ i ∉ I, (ω i).1 = (p.getVert j, p.getVert (j + 1)) ∨
      (ω i).1 = (p.getVert (j + 1), p.getVert j) := fun j ↦ p.adj_getVert_succ j.2
  choose ι hιI hι using h
  have hsym : ∀ j : Fin p.length, s((ω (ι j)).1.1, (ω (ι j)).1.2) = p.edges[j.1]'(by simp) := by
    intro j
    have he : p.edges[j.1]'(by simp) = s(p.getVert j, p.getVert (j + 1)) :=
      p.getElem_edges _
    rw [he]
    rcases hι j with h | h <;> rw [h]
    exact Sym2.eq_swap
  refine ⟨fun j ↦ p.getVert j, ι, fun a b hab ↦ ?_, fun j ↦ ?_, hιI⟩
  · have h1 := hsym a
    rw [hab, hsym b] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.isCircuit.isTrail.edges_nodup).1 h1).symm
  · have : p.getVert ((j + 1) % p.length) = p.getVert (j + 1) := by
      rcases Nat.lt_or_ge (j.1 + 1) p.length with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have : j.1 + 1 = p.length := by omega
        rw [this, Nat.mod_self, p.getVert_zero, p.getVert_length]
    simp only [this]
    exact hι j

/-- A set of at most `r` places is covered by a sequence of length `r`. -/
theorem exists_subset_image {K r : ℕ} (hK : 0 < K) (I : Finset (Fin K)) (hI : I.card ≤ r) :
    ∃ τ : Fin r → Fin K, I ⊆ univ.image τ := by
  refine ⟨fun j ↦ I.toList.getD j ⟨0, hK⟩, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
  have hj' : j < r := by
    rw [Finset.length_toList] at hj
    omega
  refine mem_image.2 ⟨⟨j, hj'⟩, mem_univ _, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjx]

/-- The pairs from `S` to `T`. -/
def between {k m : ℕ} (S T : Finset (Fin k × Fin m)) : Finset (Pair k m) :=
  univ.filter fun e ↦ e.1.1 ∈ S ∧ e.1.2 ∈ T

theorem le_card_between {k m t : ℕ} {S T : Finset (Fin k × Fin m)} (hS : S.card = t)
    (hT : T.card = t) (h : ∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1) : t ^ 2 ≤ (between S T).card := by
  rw [sq]
  calc t * t = (S ×ˢ T).card := by rw [card_product, hS, hT]
    _ ≤ ((between S T).image Subtype.val).card := by
      refine card_le_card fun p hp ↦ ?_
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact mem_image.2 ⟨⟨p, h _ h1 _ h2⟩, by simp [between, h1, h2], rfl⟩
    _ ≤ _ := card_image_le

/-- The first property: joining pairs outside any `r` places. -/
def Joins {k m K : ℕ} (t r : ℕ) (ω : Fin K → Pair k m) : Prop :=
  ∀ S T : Finset (Fin k × Fin m), S.card = t → T.card = t → (∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1) →
    ∀ I : Finset (Fin K), I.card ≤ r → ∃ i ∉ I, (ω i).1.1 ∈ S ∧ (ω i).1.2 ∈ T

open Classical in
/-- Most sequences have the first property. -/
theorem card_not_joins {k m K t r M L : ℕ} (hM : 0 < M) (hK : 0 < K) (hr : r + M * (L * t) ≤ K)
    (hN : Fintype.card (Pair k m) = M * t ^ 2) (ht : 0 < t) (hL : 2 * (k * m) + t = L * t)
    (hlarge : 2 * (K : ℝ) ^ r < 2 ^ t) :
    2 * ((univ.filter fun ω : Fin K → Pair k m ↦ ¬ Joins t r ω).card : ℝ) <
      (Fintype.card (Pair k m) : ℝ) ^ K := by
  set N := Fintype.card (Pair k m) with hNdef
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let q : ℝ := 1 - 1 / M
  have hq0 : 0 ≤ q := by
    simp only [q]
    rw [sub_nonneg, div_le_one hM']
    exact_mod_cast hM
  have hq1 : q ≤ 1 := by
    simp only [q]
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  let X := Finset (Fin k × Fin m) × Finset (Fin k × Fin m) × (Fin r → Fin K)
  let bad : X → Finset (Fin K → Pair k m) := fun p ↦
    if p.1.card = t ∧ p.2.1.card = t ∧ ∀ x ∈ p.1, ∀ y ∈ p.2.1, x.1 ≠ y.1 then
      univ.filter fun ω ↦ ∀ i ∉ univ.image p.2.2, ω i ∉ between p.1 p.2.1 else ∅
  have hsub : (univ.filter fun ω : Fin K → Pair k m ↦ ¬ Joins t r ω) ⊆ univ.biUnion bad := by
    intro ω hω
    have hω := (mem_filter.1 hω).2
    simp only [Joins, not_forall] at hω
    obtain ⟨S, T, hS, hT, hST, I, hI, hno⟩ := hω
    push Not at hno
    obtain ⟨τ, hτ⟩ := exists_subset_image hK I hI
    refine mem_biUnion.2 ⟨(S, T, τ), mem_univ _, ?_⟩
    simp only [bad]
    rw [if_pos ⟨hS, hT, hST⟩]
    refine mem_filter.2 ⟨mem_univ _, fun i hi hmem ↦ ?_⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hmem
    exact hno i (fun h ↦ hi (hτ h)) h1 h2
  have hbad : ∀ p, ((bad p).card : ℝ) ≤ N ^ K * (1 / 2) ^ (L * t) := by
    intro p
    simp only [bad]
    split_ifs with h
    swap
    · simp only [card_empty, Nat.cast_zero]
      positivity
    have hQ := le_card_between h.1 h.2.1 h.2.2
    have hJ : (univ.image p.2.2).card ≤ r := by
      simpa using card_image_le (s := (univ : Finset (Fin r))) (f := p.2.2)
    have hJK : (univ.image p.2.2).card ≤ K := by omega
    have hca : (univ.filter fun ω : Fin K → Pair k m ↦
        ∀ i ∉ univ.image p.2.2, ω i ∉ between p.1 p.2.1).card =
          N ^ (univ.image p.2.2).card *
            (N - (between p.1 p.2.1).card) ^ (K - (univ.image p.2.2).card) := by
      convert card_avoid (univ.image p.2.2) (between p.1 p.2.1)
    rw [hca]
    generalize (univ.image p.2.2).card = j at hJ hJK
    have h1 : ((N - (between p.1 p.2.1).card : ℕ) : ℝ) ≤ N * q := by
      have h2 : (N - (between p.1 p.2.1).card : ℕ) ≤ N - t ^ 2 := by omega
      have h3 : t ^ 2 ≤ N := by
        rw [hN]
        exact Nat.le_mul_of_pos_left _ hM
      calc ((N - (between p.1 p.2.1).card : ℕ) : ℝ) ≤ ((N - t ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
        _ = N - (t : ℝ) ^ 2 := by rw [Nat.cast_sub h3]; push_cast; ring
        _ = N * q := by
          have : (N : ℝ) = M * (t : ℝ) ^ 2 := by exact_mod_cast hN
          simp only [q]
          rw [this]
          field_simp
    calc ((N ^ j * (N - (between p.1 p.2.1).card) ^ (K - j) : ℕ) : ℝ)
        ≤ (N : ℝ) ^ j * (N * q) ^ (K - j) := by
          push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _)
            (by positivity)
      _ = N ^ K * q ^ (K - j) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hJK]
      _ ≤ N ^ K * q ^ (M * (L * t)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by positivity)
      _ ≤ _ := by
          rw [pow_mul q]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hq0 _)
            (one_sub_inv_pow_le hM) _) (by positivity)
  have hX : (Fintype.card X : ℝ) = 2 ^ (2 * (k * m)) * (K : ℝ) ^ r := by
    simp only [X, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun]
    push_cast
    ring
  have htot : ((univ.filter fun ω : Fin K → Pair k m ↦ ¬ Joins t r ω).card : ℝ) ≤
      Fintype.card X * (N ^ K * (1 / 2) ^ (L * t)) := by
    calc _ ≤ ((univ.biUnion bad).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ ((∑ p, (bad p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ p, ((bad p).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _p : X, (N : ℝ) ^ K * (1 / 2) ^ (L * t) := sum_le_sum fun p _ ↦ hbad p
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have he : (2 : ℝ) ^ (2 * (k * m)) * (1 / 2) ^ (L * t) = 1 / 2 ^ t := by
    rw [← hL, pow_add, ← mul_assoc, ← mul_pow, one_div_pow]
    norm_num
  have hNK : (0 : ℝ) < N ^ K := by positivity
  calc 2 * _ ≤ 2 * (Fintype.card X * ((N : ℝ) ^ K * (1 / 2) ^ (L * t))) := by linarith
    _ = (2 * (K : ℝ) ^ r) * (2 ^ (2 * (k * m)) * (1 / 2) ^ (L * t)) * N ^ K := by rw [hX]; ring
    _ = (2 * (K : ℝ) ^ r) / 2 ^ t * N ^ K := by rw [he]; ring
    _ < 1 * N ^ K := by
      refine mul_lt_mul_of_pos_right ?_ hNK
      rwa [div_lt_one (by positivity)]
    _ = _ := one_mul _

open Classical in
/-- The short cycles which use distinct places of `ω`. -/
noncomputable def shorts {k m K : ℕ} (g : ℕ) (ω : Fin K → Pair k m) :
    Finset (Σ l : Fin (g + 1), (Fin l → Fin k × Fin m) × (Fin l → Fin K)) :=
  univ.filter fun σ ↦ Function.Injective σ.2.2 ∧ IsShort ω σ.2.1 σ.2.2

/-- The expected number of short cycles is bounded. -/
theorem sum_card_shorts {k m K g c : ℕ} (hN : 0 < Fintype.card (Pair k m))
    (hc : 2 * (k * m) * K ≤ c * Fintype.card (Pair k m)) :
    ∑ ω : Fin K → Pair k m, (shorts g ω).card ≤
      (∑ l ∈ range (g + 1), c ^ l) * Fintype.card (Pair k m) ^ K := by
  classical
  set N := Fintype.card (Pair k m)
  have h1 : ∀ σ : Σ l : Fin (g + 1), (Fin l → Fin k × Fin m) × (Fin l → Fin K),
      (univ.filter fun ω : Fin K → Pair k m ↦ Function.Injective σ.2.2 ∧
        IsShort ω σ.2.1 σ.2.2).card * N ^ (σ.1 : ℕ) ≤ 2 ^ (σ.1 : ℕ) * N ^ K := by
    rintro ⟨l, v, ι⟩
    by_cases hι : Function.Injective ι
    · simp only [hι, true_and]
      let A : Fin l → Finset (Pair k m) := fun j ↦ univ.filter fun e ↦
        e.1 = (v j, v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩) ∨
          e.1 = (v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩, v j)
      have hA : ∀ j, (A j).card ≤ 2 := by
        intro j
        rw [← card_image_of_injective _ Subtype.val_injective]
        refine (card_le_card ?_).trans (card_le_two
          (a := (v j, v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩))
          (b := (v ⟨(j + 1) % l, Nat.mod_lt _ j.pos⟩, v j)))
        intro p hp
        obtain ⟨e, he, rfl⟩ := mem_image.1 hp
        simpa using (mem_filter.1 he).2
      have := card_hit ι hι A hA
      simp only [A, mem_filter, mem_univ, true_and] at this
      convert this
      exact Iff.rfl
    · simp [hι]
  have h2 : ∑ ω : Fin K → Pair k m, (shorts g ω).card =
      ∑ σ : Σ l : Fin (g + 1), (Fin l → Fin k × Fin m) × (Fin l → Fin K),
        (univ.filter fun ω : Fin K → Pair k m ↦ Function.Injective σ.2.2 ∧
          IsShort ω σ.2.1 σ.2.2).card := by
    simp only [shorts, card_filter]
    exact sum_comm
  rw [h2, Fintype.sum_sigma, sum_mul, ← Fin.sum_univ_eq_sum_range (fun l ↦ c ^ l * N ^ K)]
  refine sum_le_sum fun l _ ↦ ?_
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hN (l : ℕ))
  rw [sum_mul]
  calc _ ≤ ∑ _y : (Fin l → Fin k × Fin m) × (Fin l → Fin K), 2 ^ (l : ℕ) * N ^ K :=
        sum_le_sum fun y _ ↦ h1 ⟨l, y⟩
    _ = (2 * (k * m) * K) ^ (l : ℕ) * N ^ K := by
      rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ (c * N) ^ (l : ℕ) * N ^ K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = _ := by ring

open Classical in
/-- Most sequences have at most `r` short cycles. -/
theorem card_many_shorts {k m K g c r : ℕ} (hN : 0 < Fintype.card (Pair k m))
    (hc : 2 * (k * m) * K ≤ c * Fintype.card (Pair k m))
    (hr : 2 * ∑ l ∈ range (g + 1), c ^ l = r) :
    2 * (univ.filter fun ω : Fin K → Pair k m ↦ r < (shorts g ω).card).card <
      Fintype.card (Pair k m) ^ K := by
  set N := Fintype.card (Pair k m)
  set b := (univ.filter fun ω : Fin K → Pair k m ↦ r < (shorts g ω).card).card
  have h1 : b * (r + 1) ≤ ∑ ω : Fin K → Pair k m, (shorts g ω).card := by
    calc b * (r + 1) = ∑ _ω ∈ univ.filter fun ω : Fin K → Pair k m ↦ r < (shorts g ω).card,
          (r + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ univ.filter fun ω : Fin K → Pair k m ↦ r < (shorts g ω).card,
          (shorts g ω).card := sum_le_sum fun ω hω ↦ (mem_filter.1 hω).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h2 := h1.trans (sum_card_shorts (g := g) hN hc)
  have h3 : 0 < N ^ K := pow_pos hN K
  by_contra hge
  rw [not_lt] at hge
  have h4 : 2 * b * (r + 1) ≤ r * N ^ K := by
    calc 2 * b * (r + 1) = 2 * (b * (r + 1)) := by ring
      _ ≤ 2 * ((∑ l ∈ range (g + 1), c ^ l) * N ^ K) := Nat.mul_le_mul_left _ h2
      _ = r * N ^ K := by rw [← mul_assoc, hr]
  have h5 := Nat.mul_le_mul_right (r + 1) hge
  nlinarith

/-- A large set has many vertices in some part other than a given one. -/
theorem exists_part {a t : ℕ} (ht : 0 < t) (A : Finset (Fin (a + 1) × Fin (a ^ 2 * t)))
    (ha : 0 < a) (hA : (a + 1) * (a ^ 2 * t) ≤ a * A.card) (i₀ : Fin (a + 1)) :
    ∃ i ≠ i₀, t ≤ (A.filter fun x ↦ x.1 = i).card := by
  classical
  by_contra hne
  push Not at hne
  have h1 := card_eq_sum_card_fiberwise (f := Prod.fst) (s := A) (t := univ)
    (fun _ _ ↦ mem_coe.2 (mem_univ _))
  rw [← add_sum_erase _ _ (mem_univ i₀)] at h1
  have h2 : (A.filter fun x ↦ x.1 = i₀).card ≤ a ^ 2 * t := by
    rw [← card_image_of_injOn (f := Prod.snd)]
    · simpa using card_le_univ ((A.filter fun x ↦ x.1 = i₀).image Prod.snd)
    · intro x hx y hy hxy
      have hx' := (mem_filter.1 hx).2
      have hy' := (mem_filter.1 hy).2
      exact Prod.ext (hx'.trans hy'.symm) hxy
  have h3 : ∑ i ∈ univ.erase i₀, (A.filter fun x ↦ x.1 = i).card ≤ a * (t - 1) := by
    calc _ ≤ ∑ _i ∈ univ.erase i₀, (t - 1) :=
          sum_le_sum fun i hi ↦ by have := hne i (ne_of_mem_erase hi); omega
      _ = _ := by simp
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  have h4 : A.card ≤ a ^ 2 * (s + 1) + a * s := by omega
  have h5 := Nat.mul_le_mul_left a h4
  nlinarith

/-- **Sparse graphs with parts.** For `k ≥ 2`, `s ≥ 1` and any `g` there are `t ≥ 1` and a graph
with `k` independent parts of `s t` vertices, without cycles of length at most `g`, in which any two
sets of `t` vertices in different parts are joined by an edge. -/
theorem exists_sparse_parts {k s : ℕ} (hk : 2 ≤ k) (hs : 0 < s) (g : ℕ) :
    ∃ (t : ℕ) (G : SimpleGraph (Fin k × Fin (s * t))), 0 < t ∧
      (∀ x y, G.Adj x y → x.1 ≠ y.1) ∧ (∀ x (p : G.Walk x x), p.IsCycle → g < p.length) ∧
      ∀ S T : Finset (Fin k × Fin (s * t)), S.card = t → T.card = t →
        (∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
  classical
  let M := k * (k - 1) * s ^ 2
  let L := 2 * (k * s) + 1
  let c := 2 * (k * s) * (L + 1)
  let r := 2 * ∑ l ∈ range (g + 1), c ^ l
  obtain ⟨t, hrt, hlarge⟩ := exists_large (M * (L + 1)) r
  have ht : 0 < t := by omega
  let m := s * t
  let K := M * (L + 1) * t
  have hk1 : 0 < k - 1 := by omega
  have hk0 : 0 < k := by omega
  have hM : 0 < M := by positivity
  have hm : 0 < m := by positivity
  have hK : 0 < K := by positivity
  have hN : Fintype.card (Pair k m) = M * t ^ 2 := by
    rw [card_pair]
    simp only [M, m]
    ring
  have hN0 : 0 < Fintype.card (Pair k m) := by rw [hN]; positivity
  have h1 := card_not_joins (k := k) (m := m) (K := K) (t := t) (r := r) (M := M) (L := L) hM hK
    (by
      have : r ≤ M * t := hrt.le.trans (Nat.le_mul_of_pos_left _ hM)
      simp only [K]
      nlinarith) hN ht (by simp only [L, m]; ring) (by simpa only [K, Nat.cast_mul] using hlarge)
  have h2 := card_many_shorts (k := k) (m := m) (K := K) (g := g) (c := c) (r := r) hN0
    (by rw [hN]; simp only [m, K, c]; apply le_of_eq; ring) rfl
  obtain ⟨ω, hω⟩ : ∃ ω : Fin K → Pair k m,
      ω ∉ (univ.filter fun ω : Fin K → Pair k m ↦ ¬ Joins t r ω) ∪
        univ.filter fun ω : Fin K → Pair k m ↦ r < (shorts g ω).card := by
    by_contra hne
    push Not at hne
    have h3 := card_le_card (fun ω _ ↦ hne ω : (univ : Finset (Fin K → Pair k m)) ⊆ _)
    have h4 := h3.trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h4
    have h5 : ((Fintype.card (Pair k m) ^ K : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h4
    have h6 : ((2 * (univ.filter fun ω : Fin K → Pair k m ↦
      r < (shorts g ω).card).card : ℕ) : ℝ) < _ := Nat.cast_lt.2 h2
    push_cast at h5 h6
    linarith
  rw [mem_union, not_or] at hω
  have hJ : Joins t r ω := by simpa using hω.1
  have hS : (shorts g ω).card ≤ r := by simpa using hω.2
  let pick : (Σ l : Fin (g + 1), (Fin l → Fin k × Fin m) × (Fin l → Fin K)) → Fin K :=
    fun σ ↦ if h : 0 < (σ.1 : ℕ) then σ.2.2 ⟨0, h⟩ else ⟨0, hK⟩
  let I := (shorts g ω).image pick
  have hI : I.card ≤ r := card_image_le.trans hS
  refine ⟨t, graphOf ω I, ht, ?_, fun x p hp ↦ ?_, fun S T hS hT hST ↦ ?_⟩
  · rintro x y ⟨i, -, h⟩ he
    refine (ω i).2 ?_
    rcases h with h | h <;> rw [h]
    exacts [he, he.symm]
  · by_contra hle
    rw [not_lt] at hle
    obtain ⟨v, ι, hι, hshort, hιI⟩ := exists_isShort_of_isCycle p hp
    have h0 : 0 < p.length := by have := hp.three_le_length; omega
    refine hιI ⟨0, h0⟩ (mem_image.2 ⟨⟨⟨p.length, by omega⟩, v, ι⟩, ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, hι, hshort⟩
    · simp only [pick, h0, dite_true]
  · obtain ⟨p, hp, h3, h4⟩ := hJ S T hS hT hST I hI
    exact ⟨_, h3, _, h4, p, hp, Or.inl rfl⟩

/-- The main theorem, for graphs in `Type`. For `k ≥ 2` and any `g` there is a finite nonempty
`k`-colourable graph without cycles of length at most `g`, in which any two sets of at least
`|V| / (k - 1)` vertices, possibly overlapping, are joined by an edge. -/
theorem exists_sparse_expander_aux {k : ℕ} (hk : 2 ≤ k) (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Nonempty V ∧ G.Colorable k ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
      ∀ A B : Finset V, Fintype.card V ≤ (k - 1) * A.card → Fintype.card V ≤ (k - 1) * B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have ha : 0 < a := by omega
  obtain ⟨t, G, ht, hcol, hg, hG⟩ := exists_sparse_parts (s := a ^ 2) hk (by positivity) g
  have hm : 0 < a ^ 2 * t := by positivity
  refine ⟨_, inferInstance, G, ⟨(0, ⟨0, hm⟩)⟩, ⟨Coloring.mk Prod.fst fun h ↦ hcol _ _ h⟩, hg,
    fun A B hA hB ↦ ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel] at hA hB
  obtain ⟨i, -, hi⟩ := exists_part ht A ha hA 0
  obtain ⟨j, hji, hj⟩ := exists_part ht B ha hB i
  obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq hi
  obtain ⟨T, hTB, hT⟩ := exists_subset_card_eq hj
  obtain ⟨x, hx, y, hy, hxy⟩ := hG S T hS hT fun x hx y hy he ↦ hji (by
    rw [← (mem_filter.1 (hSA hx)).2, ← (mem_filter.1 (hTB hy)).2, he])
  exact ⟨x, (mem_filter.1 (hSA hx)).1, y, (mem_filter.1 (hTB hy)).1, hxy⟩

universe u in
/-- **Sparse expanders.** For `k ≥ 2` and any `g` there is a finite nonempty `k`-colourable graph
without cycles of length at most `g`, in which any two sets of at least `|V| / (k - 1)` vertices,
possibly overlapping, are joined by an edge. -/
theorem exists_sparse_expander {k : ℕ} (hk : 2 ≤ k) (g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Nonempty V ∧ G.Colorable k ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
      ∀ A B : Finset V, Fintype.card V ≤ (k - 1) * A.card → Fintype.card V ≤ (k - 1) * B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  classical
  obtain ⟨V, _, G, hV, hcol, hg, h⟩ := exists_sparse_expander_aux hk g
  let f : G.comap ULift.down →g G := ⟨ULift.down.{u}, fun h ↦ h⟩
  refine ⟨ULift.{u} V, inferInstance, G.comap ULift.down, inferInstance, hcol.of_hom f,
    fun x p hp ↦ ?_, fun A B hA hB ↦ ?_⟩
  · have := hg _ (p.map f) (hp.map ULift.down_injective)
    rwa [Walk.length_map] at this
  · rw [Fintype.card_ulift] at hA hB
    obtain ⟨a, ha, b, hb, hab⟩ := h (A.image ULift.down) (B.image ULift.down)
      (by rwa [card_image_of_injective _ ULift.down_injective])
      (by rwa [card_image_of_injective _ ULift.down_injective])
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    exact ⟨a', ha', b', hb', hab⟩

end GraphCity.SparseExpander
