/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.WideWalks

/-!
# A local obstruction for exponential graphs

Let `V(G)` be divided into at most `p` classes, and let `D_i` be the set of ends of walks of length
two which begin in the class `i`. Suppose that each `G[D_i]` has a proper colouring with `b_i`
colours which uses at most `a_i` colours on the vertices of `D_i` with a neighbour outside `D_i`. If
`a_i + max(b_i, p - 1) + 2 ≤ n` for all `i`, then `K_n ^ G`, with its loops, has no proper
`n`-colouring. So if `G` is not `n`-colourable, then `K_n ^ G` is not `n`-colourable
(`not_colorable_colorGraph_of_local`). Unlike theorems on wide colourings this applies to some
graphs with short odd cycles.

## Proof

Let `Ψ` be a proper `n`-colouring of `K_n ^ G` such that `Ψ f` is a value of `f`
(`exists_isSuited`). Give different colours to the classes, and let `f` be this map. Let `a = Ψ f`
be the colour of the class `i`. Take a set `P` of `max(b_i, p - 1)` colours which contains the
colours of the other classes but not `a`, and colour `G[D_i]` properly by elements of `P`. For each
`t ≠ a` which is not used on the boundary of `D_i` let `g_t` be this colouring on `D_i` and `t`
elsewhere. These maps are pairwise co-proper, so `Ψ` takes different values on them. If `t ∈ P`,
then all values of `g_t` are in `P`. If `t ∉ P`, then `f` does not have the value `t`, and so
`Ψ(g_t) ≠ t` (`Wins.apply_ne`). Hence all values `Ψ(g_t)` are in `P`. But there are at least `n - 1
- a_i > |P|` colours `t`.

## Reference

This is a variant of the argument of Y. Shitov (*Counterexamples to Hedetniemi's conjecture*, Ann.
of Math. 190 (2019) 663–667), see X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078,
Theorem 3.6. This form is from Section 6 of the notes *Which graphs satisfy Hedetniemi's formula
with every partner?*, https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit
`cdb07b9`, which were written by a language model.
-/

namespace GraphCity.Wide

open SimpleGraph Exponential Finset

variable {V : Type*} {G : SimpleGraph V} {ι : Type*} {n : ℕ}

/-- The set `D` has a proper colouring with `b` colours which uses at most `a` colours on the
vertices of `D` with a neighbour outside `D`. -/
def BoundaryColorable (G : SimpleGraph V) (D : Set V) (a b : ℕ) : Prop :=
  ∃ (κ : V → Fin b) (Q : Finset (Fin b)), Q.card ≤ a ∧
    (∀ ⦃u v⦄, u ∈ D → v ∈ D → G.Adj u v → κ u ≠ κ v) ∧
    ∀ ⦃u v⦄, u ∈ D → v ∉ D → G.Adj u v → κ u ∈ Q

/-- **Local obstruction.** -/
theorem not_exists_coloring_of_local [Fintype ι] (hn : 0 < n) (c : V → ι) (a b : ι → ℕ)
    (h : ∀ i, BoundaryColorable G (nbr G (nbr G (c ⁻¹' {i}))) (a i) (b i))
    (hab : ∀ i, a i + max (b i) (Fintype.card ι - 1) + 2 ≤ n) :
    ¬ ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  classical
  rintro ⟨Ψ₀, hΨ₀⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isSuited hΨ₀
  obtain ⟨v₁, -⟩ := hΨ.mem fun _ ↦ ⟨0, hn⟩
  have hιn : Fintype.card ι ≤ n := by have := hab (c v₁); omega
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin n) (by simpa using hιn)
  obtain ⟨v₀, hv₀⟩ := hΨ.mem fun v ↦ name (c v)
  set i := c v₀
  obtain ⟨κ, Q, hQ, hκ, hκQ⟩ := h i
  have hi := hab i
  set D := nbr G (nbr G (c ⁻¹' {i}))
  -- the palette `P`
  have hP₀ : ((univ.image name).erase (name i)).card = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),
      card_image_of_injective _ name.injective, card_univ]
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_subsuperset_card_eq
    (s := (univ.image name).erase (name i)) (t := univ.erase (name i))
    (n := max (b i) (Fintype.card ι - 1)) (erase_subset_erase _ (subset_univ _))
    (by rw [hP₀]; exact le_max_right _ _)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have haP : name i ∉ P := fun h ↦ ne_of_mem_erase (hP2 h) rfl
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (b i)) (β := P) (by
    rw [Fintype.card_fin, Fintype.card_coe, hP3]
    exact le_max_left _ _)
  -- the maps `g t`
  let g : Fin n → V → Fin n := fun t v ↦ if v ∈ D then ε (κ v) else t
  let T : Finset (Fin n) := (univ.erase (name i)) \ Q.image fun q ↦ (ε q : Fin n)
  have hT : ∀ {t}, t ∈ T → t ≠ name i ∧ ∀ q ∈ Q, (ε q : Fin n) ≠ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    exact ⟨ne_of_mem_erase h1, fun q hq h3 ↦ h2 (mem_image.2 ⟨q, hq, h3⟩)⟩
  have hTcard : P.card < T.card := by
    have h1 := le_card_sdiff (Q.image fun q ↦ (ε q : Fin n)) (univ.erase (name i))
    have h2 := card_image_le (s := Q) (f := fun q ↦ (ε q : Fin n))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    rw [hP3]
    have h3 : T.card = ((univ.erase (name i)) \ Q.image fun q ↦ (ε q : Fin n)).card := rfl
    omega
  have hmaps : ∀ t ∈ T, Ψ (g t) ∈ P := by
    intro t ht
    obtain ⟨hta, -⟩ := hT ht
    obtain ⟨v, hv⟩ := hΨ.mem (g t)
    by_cases hvD : v ∈ D
    · rw [hv]
      simp only [g, hvD, if_true]
      exact (ε (κ v)).2
    have hgv : Ψ (g t) = t := by rw [hv]; simp only [g, hvD, if_false]
    by_cases htP : t ∈ P
    · rwa [hgv]
    · refine absurd hgv (Wins.apply_ne hΨ (X := c ⁻¹' {i}) (a := name i)
        ⟨_, fun w hw ↦ ?_, hv₀, fun w hw ↦ name.injective hw⟩ (fun w ↦ ?_) fun w hw ↦ ?_)
      · refine htP (hP1 (mem_erase.2 ⟨hta, hw ▸ mem_image_of_mem _ (mem_univ _)⟩))
      · simp only [g]
        split_ifs
        · exact fun h5 ↦ haP (h5 ▸ (ε (κ w)).2)
        · exact hta
      · have hwD : w ∈ D := hw
        simp only [g, hwD, if_true]
        exact fun h5 ↦ htP (h5 ▸ (ε (κ w)).2)
  obtain ⟨t, ht, t', ht', hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hTcard hmaps
  refine hΨ.proper (f := g t) (g := g t') (fun u v huv ↦ ?_) he
  simp only [g, completeGraph, top_adj]
  split_ifs with hu hv hv
  · exact fun h5 ↦ hκ hu hv huv (ε.injective (Subtype.ext h5))
  · exact (hT ht').2 _ (hκQ hu hv huv)
  · exact ((hT ht).2 _ (hκQ hv hu huv.symm)).symm
  · exact hne

/-- The local obstruction for the exponential graph. -/
theorem not_colorable_colorGraph_of_local [Fintype ι] (hG : ¬ G.Colorable n) (c : V → ι)
    (a b : ι → ℕ) (h : ∀ i, BoundaryColorable G (nbr G (nbr G (c ⁻¹' {i}))) (a i) (b i))
    (hab : ∀ i, a i + max (b i) (Fintype.card ι - 1) + 2 ≤ n) :
    ¬ (colorGraph n G).Colorable n := by
  refine not_colorable_of_not_exists hG (not_exists_coloring_of_local ?_ c a b h hab)
  by_contra hn
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  have := hab (c (Classical.arbitrary V))
  omega

end GraphCity.Wide
