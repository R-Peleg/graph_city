/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Degenerate graphs above a given graph

A graph is `d`-degenerate if each nonempty finite set of vertices contains a vertex with at most `d`
neighbours in the set. Such a graph is `(d + 1)`-colourable, so a graph which is not `n`-colourable
is not `(n - 1)`-degenerate.

* `IsDegenerate.colorable`: a finite `d`-degenerate graph is `(d + 1)`-colourable.
* `exists_isDegenerate_hom`: let `H` be a finite graph which is not `n`-colourable. Then there is a
  finite `n`-degenerate graph `G` with `G → H` which is not `n`-colourable.

So the least possible degeneracy, and average degrees less than `2 n` in all subgraphs, do not
restrict which homomorphisms to `H` exist. The construction is similar to those of B. Descartes and
A. Zykov for triangle-free graphs of large chromatic number. We did not find this statement in the
literature.

## Proof

Let `π : G → H` be given. Add for each vertex `h` of `H`, and each set `S` of at most `n` vertices
of `G` with `π(S) ⊆ N(h)`, a new vertex above `h` with the neighbourhood `S`. The new graph is
`n`-degenerate if `G` is.

For an `n`-colouring `φ` of `G` let `L(h)` be the set of the colours on `π⁻¹(h)`, and
`M(h) = ⋃ L(h')`, where `h'` runs through the neighbours of `h`. If each `L(h)` contains a colour
`c(h)` which is not in `M(h)`, then `c` is a proper colouring of `H`. So `L(h) ⊆ M(h)` for some `h`.
Take a set `S` above `N(h)` which has each colour in `M(h)` exactly once. In every extension of `φ`
the new vertex for `(S, h)` has a colour which is not in `M(h)`. So it is a new colour above `h`.

So the minimum of `∑ |L(h)|` over all colourings increases in each step. It is at most `n |V(H)|`,
so after `n |V(H)| + 1` steps there is no colouring.
-/

namespace GraphCity

open SimpleGraph Finset

/-- Each nonempty finite set of vertices contains a vertex with at most `d` neighbours in it. -/
def IsDegenerate {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, ∀ t ⊆ s, (∀ w ∈ t, G.Adj v w) → t.card ≤ d

/-- A `d`-degenerate graph is `(d + 1)`-colourable. -/
theorem IsDegenerate.colorable {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : IsDegenerate G d) : G.Colorable (d + 1) := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ (m : ℕ) (s : Finset V), s.card = m →
      ∃ f : V → Fin (d + 1), ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
    intro m
    induction m with
    | zero =>
      intro s hs
      obtain rfl := card_eq_zero.1 hs
      exact ⟨fun _ ↦ 0, by simp⟩
    | succ m ih =>
      intro s hs
      obtain ⟨v, hv, hdeg⟩ := h s (card_pos.1 (by omega))
      obtain ⟨f, hf⟩ := ih (s.erase v) (by rw [card_erase_of_mem hv]; omega)
      obtain ⟨c, hc⟩ : ∃ c, c ∉ (s.filter (G.Adj v)).image f := by
        by_contra hcon
        push Not at hcon
        have h1 := card_le_card fun c (_ : c ∈ (univ : Finset (Fin (d + 1)))) ↦ hcon c
        rw [card_univ, Fintype.card_fin] at h1
        have h2 := hdeg _ (filter_subset _ s) fun w hw ↦ (mem_filter.1 hw).2
        exact absurd (h1.trans (card_image_le.trans h2)) (by omega)
      have hc' : ∀ w ∈ s, G.Adj v w → f w ≠ c := fun w hw hvw he ↦
        hc (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw⟩, he⟩)
      refine ⟨Function.update f v c, fun a ha b hb hab ↦ ?_⟩
      by_cases h1 : a = v
      · subst h1
        rw [Function.update_self, Function.update_of_ne hab.ne']
        exact (hc' b hb hab).symm
      · by_cases h2 : b = v
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1]
          exact hc' a ha hab.symm
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hf a (mem_erase.2 ⟨h1, ha⟩) b (mem_erase.2 ⟨h2, hb⟩) hab
  obtain ⟨f, hf⟩ := key _ univ rfl
  exact ⟨Coloring.mk f fun {a b} hab ↦ hf a (mem_univ _) b (mem_univ _) hab⟩

namespace Degenerate

universe u

variable {V W : Type u} {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ}

/-- The new vertices: a vertex `h` and a set of at most `n` vertices above its neighbours. -/
abbrev New (H : SimpleGraph W) (n : ℕ) (π : V → W) : Type u :=
  {p : W × Finset V // p.2.card ≤ n ∧ ∀ v ∈ p.2, H.Adj (π v) p.1}

/-- Add all new vertices. -/
def extend (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) (π : V → W) :
    SimpleGraph (V ⊕ New H n π) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl v, .inr p | .inr p, .inl v => v ∈ p.1.2
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with v | p <;> rcases y with w | q
    exacts [G.adj_symm h, h, h, h]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with v | p
    exacts [G.irrefl h, h]⟩

theorem isDegenerate_extend {π : V → W} (hG : IsDegenerate G n) :
    IsDegenerate (extend G H n π) n := by
  classical
  intro s hs
  by_cases hnew : ∃ p, Sum.inr p ∈ s
  · obtain ⟨p, hp⟩ := hnew
    refine ⟨_, hp, fun t _ htp ↦ ?_⟩
    have : t ⊆ p.1.2.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      have := htp x hx
      rcases x with v | q
      · exact mem_map.2 ⟨v, this, rfl⟩
      · exact this.elim
    exact (card_le_card this).trans ((card_map _).trans_le p.2.1)
  · push Not at hnew
    have hinl : ∀ x ∈ s, ∃ v, x = Sum.inl v := by
      rintro (v | p) hx
      · exact ⟨v, rfl⟩
      · exact (hnew p hx).elim
    obtain ⟨x, hx⟩ := hs
    obtain ⟨v₀, rfl⟩ := hinl x hx
    obtain ⟨v, hv, h⟩ := hG (s.preimage Sum.inl Sum.inl_injective.injOn) ⟨v₀, mem_preimage.2 hx⟩
    refine ⟨.inl v, mem_preimage.1 hv, fun t hts htv ↦ ?_⟩
    have h1 := h (t.preimage Sum.inl Sum.inl_injective.injOn)
      (fun w hw ↦ mem_preimage.2 (hts (mem_preimage.1 hw))) fun w hw ↦ htv _ (mem_preimage.1 hw)
    have h2 : t ⊆ (t.preimage Sum.inl Sum.inl_injective.injOn).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      obtain ⟨w, rfl⟩ := hinl x (hts hx)
      exact mem_map.2 ⟨w, mem_preimage.2 hx, rfl⟩
    exact (card_le_card h2).trans ((card_map _).trans_le h1)

open Classical in
/-- The colours above `h`. -/
noncomputable def colours (π : V → W) (φ : V → Fin n) (h : W) : Finset (Fin n) :=
  univ.filter fun c ↦ ∃ v, π v = h ∧ φ v = c

theorem mem_colours {π : V → W} {φ : V → Fin n} {h : W} {c : Fin n} :
    c ∈ colours π φ h ↔ ∃ v, π v = h ∧ φ v = c := by simp [colours]

/-- One step of the construction. -/
theorem exists_new_colour (hH : ¬ H.Colorable n) (π : V → W)
    (Φ : (extend G H n π).Coloring (Fin n)) : ∃ (h : W) (p : New H n π), p.1.1 = h ∧
      Φ (.inr p) ∉ colours π (fun v ↦ Φ (.inl v)) h := by
  classical
  set φ : V → Fin n := fun v ↦ Φ (.inl v)
  obtain ⟨h, hh⟩ : ∃ h, ∀ c ∈ colours π φ h, ∃ h', H.Adj h' h ∧ c ∈ colours π φ h' := by
    by_contra hcon
    push Not at hcon
    choose c hc hc' using hcon
    exact hH ⟨Coloring.mk c fun {a b} hab he ↦ hc' a b hab.symm (he ▸ hc b)⟩
  let M : Finset (Fin n) := univ.filter fun c ↦ ∃ v, H.Adj (π v) h ∧ φ v = c
  have hM : ∀ c : M, ∃ v, H.Adj (π v) h ∧ φ v = c := fun c ↦ (mem_filter.1 c.2).2
  choose s hs hs' using hM
  let S : Finset V := univ.image s
  have hS : S.card ≤ n := by
    refine card_image_le.trans ?_
    simpa using card_le_univ M
  have hSh : ∀ v ∈ S, H.Adj (π v) h := by
    intro v hv
    obtain ⟨c, -, rfl⟩ := mem_image.1 hv
    exact hs c
  refine ⟨h, ⟨(h, S), hS, hSh⟩, rfl, fun hmem ↦ ?_⟩
  obtain ⟨h', hadj, hc'⟩ := hh _ hmem
  obtain ⟨v, rfl, hv⟩ := mem_colours.1 hc'
  let c : M := ⟨φ v, mem_filter.2 ⟨mem_univ _, v, hadj, rfl⟩⟩
  have hadj' : (extend G H n π).Adj (.inl (s c)) (.inr ⟨(h, S), hS, hSh⟩) :=
    mem_image_of_mem s (mem_univ c)
  exact Φ.valid hadj' ((hs' c).trans hv)

/-- **Degenerate graphs above `H`.** -/
theorem exists_isDegenerate_hom [Finite W] (hH : ¬ H.Colorable n) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (_ : G →g H),
      IsDegenerate G n ∧ ¬ G.Colorable n := by
  classical
  have := Fintype.ofFinite W
  have key : ∀ s : ℕ, ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (π : G →g H),
      IsDegenerate G n ∧ ∀ φ : G.Coloring (Fin n), s ≤ ∑ h, (colours π φ h).card := by
    intro s
    induction s with
    | zero =>
      refine ⟨PEmpty, inferInstance, ⊥, ⟨PEmpty.elim, fun h ↦ h.elim⟩, ?_, fun _ ↦ Nat.zero_le _⟩
      rintro s ⟨v, -⟩
      exact v.elim
    | succ s ih =>
      obtain ⟨V, _, G, π, hdeg, hG⟩ := ih
      let π' : extend G H n π →g H :=
        ⟨Sum.elim π fun p ↦ p.1.1, by
          rintro (v | p) (w | q) h
          · exact π.map_adj h
          · exact q.2.2 _ h
          · exact (p.2.2 _ h).symm
          · exact h.elim⟩
      have := Fintype.ofFinite V
      have : Finite (New H n π) := Subtype.finite
      refine ⟨V ⊕ New H n π, inferInstance, extend G H n π, π', isDegenerate_extend hdeg,
        fun Φ ↦ ?_⟩
      let φ : G.Coloring (Fin n) :=
        Coloring.mk (fun v ↦ Φ (.inl v)) fun {v w} h ↦
          Φ.valid (show (extend G H n π).Adj (.inl v) (.inl w) from h)
      obtain ⟨h, p, hp, hnew⟩ := exists_new_colour hH π Φ
      refine (hG φ).trans_lt (sum_lt_sum (fun h _ ↦ card_le_card fun c hc ↦ ?_)
        ⟨h, mem_univ _, card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ hnew (hsub ?_)⟩⟩)
      · obtain ⟨v, h1, h2⟩ := mem_colours.1 hc
        exact mem_colours.2 ⟨.inl v, h1, h2⟩
      · obtain ⟨v, h1, h2⟩ := mem_colours.1 hc
        exact mem_colours.2 ⟨.inl v, h1, h2⟩
      · exact mem_colours.2 ⟨.inr p, hp, rfl⟩
  obtain ⟨V, hV, G, π, hdeg, hG⟩ := key (Fintype.card W * n + 1)
  refine ⟨V, hV, G, π, hdeg, fun ⟨φ⟩ ↦ ?_⟩
  have h1 := hG φ
  have h2 : ∑ h, (colours π φ h).card ≤ ∑ _h : W, n :=
    sum_le_sum fun h _ ↦ by simpa using card_le_univ (colours π φ h)
  rw [sum_const, card_univ, smul_eq_mul] at h2
  omega

end Degenerate

end GraphCity
