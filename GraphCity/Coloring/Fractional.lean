/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Pinned
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fractional colourings, and graphs with a transitive group of translations

A *fractional colouring* of `G` gives a weight `w(I) ≥ 0` to each independent set `I`, such that
each vertex is in sets of total weight at least `1`. The least total weight is the fractional
chromatic number. It is at most the chromatic number.

* `card_le_indepNum_mul`: the total weight is at least `|V(G)| / α(G)`.

Let `C` be a graph on a finite group `Γ`, such that all translations are automorphisms, that is, a
Cayley graph.

* `card_mul_card_lt`: let `F → C`. If each independent set of `F` has less than `1 / r` of the
  vertices, the same holds for `C`. This is a case of the no-homomorphism lemma of M. Albertson and
  K. Collins, *Homomorphisms of 3-chromatic graphs*, Discrete Math. 54 (1985) 127–132.
* `chromaticNumber_blowup`: if `α = α(C)`, then `C[K_{α m}]` has chromatic number `|Γ| m`.
* `exists_iso_blowup`: `C[K_q]` is vertex-transitive.

So for `G = C[K_{α m}]` the chromatic number is `|V(G)| / α(G)`, and it is equal to the fractional
chromatic number. This is well known: `χ_f(C) = |Γ| / α(C)`, and `χ(C[K_q]) = q χ_f(C)` for a
suitable `q`; see E. Scheinerman, D. Ullman, *Fractional Graph Theory*, Wiley 1997.

## Proofs

For the first statement count the pairs `(v, I)` with `v ∈ I` by weight. For the second one let `J`
be independent in `C`. For each `t ∈ Γ` the vertices `x` of `F` with `φ(x) + t ∈ J` form an
independent set. Sum over `t`. For the third one let `A` be an independent set with `α` elements.
Identify the vertices of `K_{α m}` with `A × [m]`, and colour `(x, (a, s))` with `(-a + x, s)`. The
lower bound holds since each colour is used at most `α` times.
-/

namespace GraphCity.Fractional

open SimpleGraph Finset Pinned

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Weights on independent sets, such that each vertex has weight at least `1`. -/
structure IsFractionalColoring [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ w I
  isIndepSet : ∀ I, w I ≠ 0 → G.IsIndepSet I
  one_le : ∀ v, 1 ≤ ∑ I with v ∈ I, w I

/-- **The total weight of a fractional colouring** is at least `|V(G)| / α(G)`. -/
theorem card_le_indepNum_mul [DecidableEq V] {w : Finset V → ℝ} (h : IsFractionalColoring G w) :
    (Fintype.card V : ℝ) ≤ G.indepNum * ∑ I, w I := by
  calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v, ∑ I with v ∈ I, w I := sum_le_sum fun v _ ↦ h.one_le v
    _ = ∑ I, ∑ v with v ∈ I, w I := by simp only [sum_filter]; exact sum_comm
    _ = ∑ I, (I.card : ℝ) * w I := by simp
    _ ≤ ∑ I, (G.indepNum : ℝ) * w I := by
        refine sum_le_sum fun I _ ↦ ?_
        by_cases hI : w I = 0
        · simp [hI]
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (h.isIndepSet I hI).card_le_indepNum) (h.nonneg I)
    _ = _ := (mul_sum _ _ _).symm

omit [Fintype V] in
theorem indepNum_blowup [Finite V] {q : ℕ} (hq : 0 < q) : (blowup G q).indepNum = G.indepNum := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (blowup G q).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← card_image_of_injOn (f := Prod.fst)]
    · refine IsIndepSet.card_le_indepNum ?_
      intro x hx y hy _ hxy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨y', hy', rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact hs.isIndepSet hx' hy' (fun h ↦ hxy.ne (congrArg Prod.fst h)) (Or.inl hxy)
    · intro x hx y hy hxy
      by_contra hne
      exact hs.isIndepSet hx hy hne (Or.inr ⟨hxy, fun h ↦ hne (Prod.ext hxy h)⟩)
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← card_image_of_injective s
      (f := fun x ↦ (x, (⟨0, hq⟩ : Fin q))) fun x y h ↦ congrArg Prod.fst h]
    refine IsIndepSet.card_le_indepNum ?_
    intro x hx y hy hne hxy
    obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨y', hy', rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rcases hxy with hxy | hxy
    · exact hs.isIndepSet hx' hy' hxy.ne hxy
    · exact hxy.2 rfl

section translation

variable {Γ : Type*} [AddGroup Γ] [Fintype Γ] {C : SimpleGraph Γ}

/-- **The independence ratio does not increase** along homomorphisms into Cayley graphs. -/
theorem card_mul_card_lt [Nonempty V] (hC : ∀ t f g, C.Adj f g → C.Adj (f + t) (g + t))
    (φ : G →g C) {r : ℕ} (hG : ∀ I : Finset V, G.IsIndepSet I → r * I.card < Fintype.card V)
    (J : Finset Γ) (hJ : C.IsIndepSet J) : r * J.card < Fintype.card Γ := by
  classical
  let I : Γ → Finset V := fun t ↦ univ.filter fun x ↦ φ x + t ∈ J
  have hI : ∀ t, G.IsIndepSet (I t) := by
    intro t x hx y hy _ h
    have hadj := hC t _ _ (φ.map_adj h)
    exact hJ (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 hadj.ne hadj
  have hsum : ∑ t, (I t).card = Fintype.card V * J.card := by
    simp only [I, card_filter]
    rw [sum_comm]
    have : ∀ x : V, (∑ t : Γ, if φ x + t ∈ J then 1 else 0) = J.card := by
      intro x
      refine (Equiv.sum_comp (Equiv.addLeft (φ x)) (fun t ↦ if t ∈ J then 1 else 0)).trans ?_
      simp
    simp [this]
  have h1 : ∑ t, r * (I t).card < ∑ _t : Γ, Fintype.card V :=
    sum_lt_sum_of_nonempty univ_nonempty fun t _ ↦ hG _ (hI t)
  rw [← mul_sum, hsum, sum_const, card_univ, smul_eq_mul] at h1
  refine Nat.lt_of_mul_lt_mul_left (a := Fintype.card V) ?_
  calc Fintype.card V * (r * J.card) = r * (Fintype.card V * J.card) := by ring
    _ < _ := h1
    _ = _ := mul_comm _ _

/-- The blowup of a Cayley graph by cliques of size `α(C) m` has a colouring in which each colour is
used `α(C)` times. -/
theorem blowup_colorable (hC : ∀ t f g, C.Adj f g → C.Adj (f + t) (g + t)) (m : ℕ) :
    (blowup C (C.indepNum * m)).Colorable (Fintype.card Γ * m) := by
  classical
  obtain ⟨A, hA⟩ := C.exists_isNIndepSet_indepNum
  let e : Fin (C.indepNum * m) ≃ A × Fin m :=
    finProdFinEquiv.symm.trans ((A.equivFinOfCardEq hA.card_eq).symm.prodCongr (Equiv.refl _))
  let κ : (blowup C (C.indepNum * m)).Coloring (Γ × Fin m) :=
    Coloring.mk (fun x ↦ (-((e x.2).1 : Γ) + x.1, (e x.2).2)) fun {x y} h he ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      dsimp only at h1 h2
      set a := (e x.2).1 with ha
      set b := (e y.2).1 with hb
      have hx : x.1 = a + (-(a : Γ) + x.1) := by rw [add_neg_cancel_left]
      have hy : y.1 = b + (-(a : Γ) + x.1) := by rw [h1, add_neg_cancel_left]
      rcases h with h | ⟨h, hne⟩
      · have h3 := hC (-(-(a : Γ) + x.1)) _ _ h
        rw [hy] at h3
        nth_rw 1 [hx] at h3
        rw [add_neg_cancel_right, add_neg_cancel_right] at h3
        exact hA.isIndepSet a.2 b.2 h3.ne h3
      · have h3 : (a : Γ) = b := by
          rw [h] at h1
          exact neg_injective (add_right_cancel h1)
        exact hne (e.injective (Prod.ext (Subtype.ext h3) h2))
  simpa using κ.colorable

theorem chromaticNumber_blowup [Nonempty Γ] (hC : ∀ t f g, C.Adj f g → C.Adj (f + t) (g + t))
    (m : ℕ) : (blowup C (C.indepNum * m)).chromaticNumber = (Fintype.card Γ * m : ℕ) := by
  classical
  refine le_antisymm (blowup_colorable hC m).chromaticNumber_le ?_
  refine le_chromaticNumber_iff_colorable.2 fun k hk ↦ Nat.cast_le.2 ?_
  have h1 := card_mul_le_of_colorable_blowup (a := C.indepNum)
    (fun I hI ↦ IsIndepSet.card_le_indepNum fun x hx y hy _ ↦ hI x hx y hy) hk
  have h2 : 0 < C.indepNum := by
    obtain ⟨v⟩ := ‹Nonempty Γ›
    have : C.IsIndepSet ((({v} : Finset Γ) : Finset Γ) : Set Γ) := by simp [IsIndepSet]
    exact Nat.succ_le_iff.1 (by simpa using this.card_le_indepNum)
  refine Nat.le_of_mul_le_mul_right ?_ h2
  calc Fintype.card Γ * m * C.indepNum = Fintype.card Γ * (C.indepNum * m) := by ring
    _ ≤ _ := h1

omit [Fintype Γ] in
/-- The blowups are vertex-transitive. -/
theorem exists_iso_blowup (hC : ∀ t f g, C.Adj (f + t) (g + t) ↔ C.Adj f g) {q : ℕ}
    (x y : Γ × Fin q) : ∃ φ : blowup C q ≃g blowup C q, φ x = y := by
  refine ⟨⟨(Equiv.addRight (-x.1 + y.1)).prodCongr (Equiv.swap x.2 y.2), ?_⟩, ?_⟩
  · intro a b
    simp only [blowup, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, hC,
      add_left_inj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · refine Prod.ext ?_ ?_
    · simp
    · simp

end translation

end GraphCity.Fractional
