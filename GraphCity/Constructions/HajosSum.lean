/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Hajós sums of critical graphs

Let `xy` be an edge of `F` and `ab` an edge of `R`. The Hajós sum is obtained from the disjoint
union by deleting both edges, identifying `x` with `a`, and adding the edge `yb`.

`IsCritical G n` says that `G` is `(n + 1)`-critical: it is not `n`-colourable, but deleting any
edge makes it so, and no vertex is isolated.

## Main results

* `not_colorable_hajosSum`: if `F` and `R` are not `n`-colourable, neither is the sum.
* `IsCritical.hajosSum`: the sum of two `(n + 1)`-critical graphs is `(n + 1)`-critical, `n ≥ 2`.
* `exists_isCritical`: a finite graph which is not `n`-colourable, `n ≥ 1`, contains an
  `(n + 1)`-critical graph.

## Reference

* G. Hajós, *Über eine Konstruktion nicht n-färbbarer Graphen*, Wiss. Z. Martin-Luther-Univ.
  Halle-Wittenberg 10 (1961) 116–117.
-/

namespace GraphCity.HajosSum

open SimpleGraph

variable {V U : Type*} {F : SimpleGraph V} {R : SimpleGraph U} {x y : V} {a b : U} {n : ℕ}

/-- `G` is not `n`-colourable, deleting any edge makes it `n`-colourable, and there are no isolated
vertices. -/
structure IsCritical (G : SimpleGraph V) (n : ℕ) : Prop where
  not_colorable : ¬ G.Colorable n
  exists_adj : ∀ v, ∃ w, G.Adj v w
  delete : ∀ ⦃v w⦄, G.Adj v w → (G.deleteEdges {s(v, w)}).Colorable n

/-- The Hajós sum of `F` and `R` along `xy` and `ab`. The vertex `a` of `R` is represented by
`x`. -/
def hajosSum (F : SimpleGraph V) (R : SimpleGraph U) (x y : V) (a b : U) :
    SimpleGraph (V ⊕ {u : U // u ≠ a}) where
  Adj p q := match p, q with
    | .inl v, .inl v' => F.Adj v v' ∧ s(v, v') ≠ s(x, y)
    | .inr u, .inr u' => R.Adj u u'
    | .inl v, .inr u => v = x ∧ R.Adj a u ∧ u.1 ≠ b ∨ v = y ∧ u.1 = b
    | .inr u, .inl v => v = x ∧ R.Adj a u ∧ u.1 ≠ b ∨ v = y ∧ u.1 = b
  symm := ⟨by
    rintro (v | u) (v' | u') h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v | u) h
    · exact F.irrefl h.1
    · exact R.irrefl h⟩

/-- Data for colouring a Hajós sum, possibly with one edge missing: colourings `f`, `g` of the two
sides which agree at the common vertex. -/
theorem colorable_of_gluing {S : SimpleGraph (V ⊕ {u : U // u ≠ a})}
    (hS : S ≤ hajosSum F R x y a b) (f : V → Fin n) (g : U → Fin n) (hfg : f x = g a)
    (h1 : ∀ v v', S.Adj (.inl v) (.inl v') → f v ≠ f v')
    (h2 : ∀ u u', S.Adj (.inr u) (.inr u') → g u ≠ g u')
    (h3 : ∀ u, S.Adj (.inl x) (.inr u) → u.1 ≠ b → g a ≠ g u)
    (h4 : ∀ u, S.Adj (.inl y) (.inr u) → u.1 = b → f y ≠ g b) : S.Colorable n := by
  have key : ∀ v u, S.Adj (.inl v) (.inr u) → f v ≠ g u := by
    intro v u h
    rcases hS h with ⟨rfl, -, hub⟩ | ⟨rfl, hub⟩
    · rw [hfg]
      exact h3 u h hub
    · rw [hub]
      exact h4 u h hub
  refine ⟨Coloring.mk (Sum.elim f fun u ↦ g u) ?_⟩
  rintro (v | u) (v' | u') h
  · exact h1 v v' h
  · exact key v u' h
  · exact (key v' u h.symm).symm
  · exact h2 u u' h

/-- The Hajós sum of graphs which are not `n`-colourable is not `n`-colourable. -/
theorem not_colorable_hajosSum (hF : ¬ F.Colorable n) (hR : ¬ R.Colorable n) (hab : R.Adj a b) :
    ¬ (hajosSum F R x y a b).Colorable n := by
  classical
  rintro ⟨c⟩
  by_cases hxy : c (.inl x) = c (.inl y)
  · -- then `R` is coloured
    have hb : c (.inl y) ≠ c (.inr ⟨b, hab.ne'⟩) := c.valid (Or.inr ⟨rfl, rfl⟩)
    have key : ∀ u : {u // u ≠ a}, R.Adj a u → c (.inl x) ≠ c (.inr u) := by
      intro u hu
      by_cases hub : u.1 = b
      · rw [hxy, show u = ⟨b, hab.ne'⟩ from Subtype.ext hub]
        exact hb
      · exact c.valid (Or.inl ⟨rfl, hu, hub⟩)
    refine hR ⟨Coloring.mk (fun u ↦ if h : u = a then c (.inl x) else c (.inr ⟨u, h⟩))
      fun {u u'} huu' ↦ ?_⟩
    by_cases hu : u = a <;> by_cases hu' : u' = a <;> simp only [hu, hu', dite_true, dite_false]
    · exact absurd (hu.trans hu'.symm) huu'.ne
    · exact key ⟨u', hu'⟩ (hu ▸ huu')
    · exact (key ⟨u, hu⟩ (hu' ▸ huu'.symm)).symm
    · exact c.valid (v := .inr ⟨u, hu⟩) (w := .inr ⟨u', hu'⟩) huu'
  · refine hF ⟨Coloring.mk (fun v ↦ c (.inl v)) fun {v v'} h ↦ ?_⟩
    by_cases he : s(v, v') = s(x, y)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact fun h ↦ hxy h.symm
    · exact c.valid (v := .inl v) (w := .inl v') ⟨h, he⟩

/-- A colouring of `G` minus an edge gives equal colours to the ends of the edge, if `G` is not
`n`-colourable. -/
theorem eq_of_not_colorable {G : SimpleGraph V} (hG : ¬ G.Colorable n) {v w : V}
    (c : (G.deleteEdges {s(v, w)}).Coloring (Fin n)) : c v = c w := by
  by_contra hne
  refine hG ⟨Coloring.mk c fun {s t} hst ↦ ?_⟩
  by_cases he : s(s, t) = s(v, w)
  · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun h ↦ hne h.symm
  · exact c.valid (by rw [deleteEdges_adj]; exact ⟨hst, he⟩)

/-- Rename colours so that `c u` becomes `i`. -/
theorem exists_coloring_eq {G : SimpleGraph U} (c : G.Coloring (Fin n)) (u : U) (i : Fin n) :
    ∃ c' : G.Coloring (Fin n), c' u = i ∧ ∀ v w, c' v = c' w ↔ c v = c w :=
  ⟨Coloring.mk (fun v ↦ Equiv.swap (c u) i (c v)) fun h he ↦
    c.valid h ((Equiv.swap (c u) i).injective he), by simp [Coloring.mk],
    fun _ _ ↦ (Equiv.swap (c u) i).injective.eq_iff⟩

/-- **Hajós.** The Hajós sum of two `(n + 1)`-critical graphs is `(n + 1)`-critical, for `n ≥ 2`.
For `n = 1` the common vertex becomes isolated. -/
theorem IsCritical.hajosSum (hn : 2 ≤ n) (hF : IsCritical F n) (hR : IsCritical R n)
    (hxy : F.Adj x y) (hab : R.Adj a b) : IsCritical (hajosSum F R x y a b) n := by
  classical
  obtain ⟨f₀⟩ := hF.delete hxy
  obtain ⟨g₀'⟩ := hR.delete hab
  have hf₀ : f₀ x = f₀ y := eq_of_not_colorable hF.not_colorable f₀
  obtain ⟨g₀, hg₀a, hg₀⟩ := exists_coloring_eq g₀' a (f₀ x)
  have hg₀b : g₀ a = g₀ b := (hg₀ a b).2 (eq_of_not_colorable hR.not_colorable g₀')
  have hf₀' : ∀ v v', (HajosSum.hajosSum F R x y a b).Adj (.inl v) (.inl v') → f₀ v ≠ f₀ v' :=
    fun v v' h ↦ f₀.valid (by rw [deleteEdges_adj]; exact h)
  have hsab : ∀ u u' : {u : U // u ≠ a}, s(u.1, u'.1) ≠ s(a, b) := by
    intro u u' h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact u.2 h
    · exact u'.2 h
  have hg₀' : ∀ u u' : {u : U // u ≠ a}, R.Adj u u' → g₀ u ≠ g₀ u' := fun u u' h ↦
    g₀.valid (by rw [deleteEdges_adj]; exact ⟨h, hsab u u'⟩)
  have hg₀x : ∀ u : {u : U // u ≠ a}, R.Adj a u → u.1 ≠ b → g₀ a ≠ g₀ u := fun u h hub ↦
    g₀.valid (by
      rw [deleteEdges_adj]
      refine ⟨h, fun h' ↦ ?_⟩
      rcases Sym2.eq_iff.1 h' with ⟨-, h⟩ | ⟨h, -⟩
      · exact hub h
      · exact hab.ne h)
  have hcross : ∀ {u : {u : U // u ≠ a}},
      (HajosSum.hajosSum F R x y a b).Adj (.inl x) (.inr u) → u.1 ≠ b → R.Adj a u := by
    rintro u (h | h) hub
    · exact h.2.1
    · exact absurd h.2 hub
  refine ⟨not_colorable_hajosSum hF.not_colorable hR.not_colorable hab, ?_, ?_⟩
  · have hb' : b ≠ a := hab.ne'
    rintro (v | u)
    · by_cases hvy : v = y
      · exact ⟨.inr ⟨b, hb'⟩, Or.inr ⟨hvy, rfl⟩⟩
      by_cases hvx : v = x
      · -- `x` keeps a neighbour, as `F` or `R` has another edge there
        by_contra hno
        push Not at hno
        -- then `f₀` could be changed at `x`
        have hx : ∀ w, F.Adj x w → w = y := by
          intro w hw
          by_contra hwy
          refine hno (.inl w) ?_
          rw [hvx]
          refine ⟨hw, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
          · exact hwy h
          · exact hxy.ne h
        obtain ⟨i, hi⟩ : ∃ i, i ≠ f₀ y := by
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
          exact exists_ne _
        refine hF.not_colorable ⟨Coloring.mk (fun w ↦ if w = x then i else f₀ w) fun {s t} h ↦ ?_⟩
        by_cases hs : s = x <;> by_cases ht : t = x <;> simp only [hs, ht, if_true, if_false]
        · exact absurd (hs.trans ht.symm) h.ne
        · rw [hx t (hs ▸ h)]
          exact hi
        · rw [hx s (ht ▸ h.symm)]
          exact hi.symm
        · refine f₀.valid ?_
          rw [deleteEdges_adj]
          refine ⟨h, fun h' ↦ ?_⟩
          rcases Sym2.eq_iff.1 h' with ⟨h, -⟩ | ⟨-, h⟩
          · exact hs h
          · exact ht h
      · obtain ⟨w, hw⟩ := hF.exists_adj v
        refine ⟨.inl w, hw, fun h ↦ ?_⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hvx h
        · exact hvy h
    · obtain ⟨w, hw⟩ := hR.exists_adj u
      by_cases hwa : w = a
      · by_cases hub : u.1 = b
        · exact ⟨.inl y, Or.inr ⟨rfl, hub⟩⟩
        · exact ⟨.inl x, Or.inl ⟨rfl, hwa ▸ hw.symm, hub⟩⟩
      · exact ⟨.inr ⟨w, hwa⟩, hw⟩
  · -- deleting an edge
    have del : ∀ {p q : V ⊕ {u : U // u ≠ a}} {e : Set (Sym2 (V ⊕ {u : U // u ≠ a}))},
        ((HajosSum.hajosSum F R x y a b).deleteEdges e).Adj p q →
          (HajosSum.hajosSum F R x y a b).Adj p q := fun h ↦ deleteEdges_le _ h
    have main : ∀ p q, (HajosSum.hajosSum F R x y a b).Adj p q →
        (∃ v v', p = .inl v ∧ q = .inl v') ∨ (∃ u u', p = .inr u ∧ q = .inr u') ∨
          (∃ v u, p = .inl v ∧ q = .inr u) ∨ ∃ v u, p = .inr u ∧ q = .inl v := by
      rintro (v | u) (v' | u') -
      · exact Or.inl ⟨v, v', rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨v, u', rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v', u, rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨u, u', rfl, rfl⟩)
    -- a colouring of `R` minus an edge other than `ab`, glued to `f₀`
    have hRe : ∀ u u' : U, R.Adj u u' → s(u, u') ≠ s(a, b) → ∃ g : U → Fin n, f₀ x = g a ∧
        g a ≠ g b ∧ ∀ s t, R.Adj s t → s(s, t) ≠ s(u, u') → g s ≠ g t := by
      intro u u' huu' hne
      obtain ⟨g'⟩ := hR.delete huu'
      obtain ⟨g, hga, -⟩ := exists_coloring_eq g' a (f₀ x)
      exact ⟨g, hga.symm, g.valid (by rw [deleteEdges_adj]; exact ⟨hab, fun h ↦ hne h.symm⟩),
        fun s t hst h ↦ g.valid (by rw [deleteEdges_adj]; exact ⟨hst, h⟩)⟩
    have hmixed : ∀ v u, (HajosSum.hajosSum F R x y a b).Adj (.inl v) (.inr u) →
        ((HajosSum.hajosSum F R x y a b).deleteEdges {s(.inl v, .inr u)}).Colorable n := by
      rintro v u (⟨rfl, hau, hub⟩ | ⟨rfl, hub⟩)
      · obtain ⟨g, hga, hgab, hg⟩ := hRe a u hau fun h ↦ by
          rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
          · exact hub h
          · exact hab.ne h
        refine colorable_of_gluing (deleteEdges_le _) f₀ g hga ?_ ?_ ?_ ?_
        · exact fun v v' h ↦ hf₀' v v' (del h)
        · refine fun s t h ↦ hg s t (del h) fun h' ↦ ?_
          rcases Sym2.eq_iff.1 h' with ⟨h, -⟩ | ⟨-, h⟩
          · exact s.2 h
          · exact t.2 h
        · intro s h hsb
          rw [deleteEdges_adj] at h
          refine hg a s (hcross h.1 hsb) fun h' ↦ h.2 ?_
          rcases Sym2.eq_iff.1 h' with ⟨-, h'⟩ | ⟨-, h'⟩
          · rw [show s = u from Subtype.ext h']
            rfl
          · exact absurd h' s.2
        · intro s _ _
          rw [← hf₀, hga]
          exact hgab
      · refine colorable_of_gluing (deleteEdges_le _) f₀ g₀ hg₀a.symm ?_ ?_ ?_ ?_
        · exact fun v v' h ↦ hf₀' v v' (del h)
        · exact fun s t h ↦ hg₀' s t (del h)
        · exact fun s h hsb ↦ hg₀x s (hcross (del h) hsb) hsb
        · intro s h hsb
          rw [deleteEdges_adj] at h
          refine absurd ?_ h.2
          rw [show s = u from Subtype.ext (hsb.trans hub.symm)]
          rfl
    intro p q hpq
    rcases main p q hpq with ⟨v, v', rfl, rfl⟩ | ⟨u, u', rfl, rfl⟩ | ⟨v, u, rfl, rfl⟩ |
      ⟨v, u, rfl, rfl⟩
    · obtain ⟨f⟩ := hF.delete hpq.1
      have hfxy : f x ≠ f y := f.valid (by
        rw [deleteEdges_adj]; exact ⟨hxy, fun h ↦ hpq.2 h.symm⟩)
      obtain ⟨g, hga, hg⟩ := exists_coloring_eq g₀ a (f x)
      have hgne : ∀ {s t}, g₀ s ≠ g₀ t → g s ≠ g t := fun h h' ↦ h ((hg _ _).1 h')
      refine colorable_of_gluing (deleteEdges_le _) f g hga.symm ?_ ?_ ?_ ?_
      · intro s t h
        rw [deleteEdges_adj] at h
        refine f.valid ?_
        rw [deleteEdges_adj]
        refine ⟨h.1.1, fun h' ↦ h.2 ?_⟩
        rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · exact fun s t h ↦ hgne (hg₀' s t (del h))
      · exact fun s h hsb ↦ hgne (hg₀x s (hcross (del h) hsb) hsb)
      · intro s _ _
        rw [← (hg a b).2 hg₀b, hga]
        exact hfxy.symm
    · obtain ⟨g, hga, hgab, hg⟩ := hRe u u' hpq (hsab u u')
      refine colorable_of_gluing (deleteEdges_le _) f₀ g hga ?_ ?_ ?_ ?_
      · exact fun v v' h ↦ hf₀' v v' (del h)
      · intro s t h
        rw [deleteEdges_adj] at h
        refine hg s t h.1 fun h' ↦ h.2 ?_
        rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show s = u from Subtype.ext h1, show t = u' from Subtype.ext h2]
          rfl
        · rw [show s = u' from Subtype.ext h1, show t = u from Subtype.ext h2]
          exact Sym2.eq_swap
      · intro s h hsb
        refine hg a s (hcross (del h) hsb) fun h' ↦ ?_
        rcases Sym2.eq_iff.1 h' with ⟨h, -⟩ | ⟨h, -⟩
        · exact u.2 h.symm
        · exact u'.2 h.symm
      · intro s _ _
        rw [← hf₀, hga]
        exact hgab
    · exact hmixed v u hpq
    · rw [Sym2.eq_swap]
      exact hmixed v u hpq.symm

/-- A finite graph which is not `n`-colourable, `n ≥ 1`, contains an `(n + 1)`-critical graph. -/
theorem exists_isCritical [Finite V] {G : SimpleGraph V} (hn : 0 < n) (hG : ¬ G.Colorable n) :
    ∃ (s : Set V) (G' : SimpleGraph s), IsCritical G' n ∧ ∀ v w, G'.Adj v w → G.Adj v w := by
  classical
  obtain ⟨M, ⟨hMG, hM⟩, hmin⟩ := (Set.toFinite {H : SimpleGraph V | H ≤ G ∧ ¬ H.Colorable n}
    ).exists_minimal ⟨G, le_rfl, hG⟩
  refine ⟨M.support, M.induce M.support, ⟨?_, ?_, ?_⟩, fun v w h ↦ hMG h⟩
  · rintro ⟨c⟩
    refine hM ⟨Coloring.mk (fun v ↦ if h : v ∈ M.support then c ⟨v, h⟩ else ⟨0, hn⟩)
      fun {v w} h ↦ ?_⟩
    have hv : v ∈ M.support := ⟨w, h⟩
    have hw : w ∈ M.support := ⟨v, h.symm⟩
    simp only [hv, hw, dite_true]
    exact c.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) h
  · rintro ⟨v, w, h⟩
    exact ⟨⟨w, v, h.symm⟩, h⟩
  · rintro v w h
    have h1 : (M.deleteEdges {s(v.1, w.1)}).Colorable n := by
      by_contra hne
      have := hmin ⟨(deleteEdges_le _).trans hMG, hne⟩ (deleteEdges_le _) h
      rw [deleteEdges_adj] at this
      exact this.2 rfl
    obtain ⟨c⟩ := h1
    refine ⟨Coloring.mk (fun u ↦ c u) fun {s t} hst ↦ c.valid ?_⟩
    rw [deleteEdges_adj] at hst ⊢
    refine ⟨hst.1, fun h' ↦ hst.2 ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
      rfl
    · rw [Subtype.ext h1, Subtype.ext h2]
      exact Sym2.eq_swap

end GraphCity.HajosSum
