/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Touching

/-!
# Touching families at the exact threshold

Let `μ` be a positive probability weight on the vertices of `G`. If any two sets of weight at least
`1 / n` are joined by an edge, then `K_n ^ G` is `n`-colourable (`colorGraph_colorable_of_weight`).
Here we show that pairs of sets of weight exactly `1 / n` need not be joined.

## Main result

* `colorGraph_colorable_of_weight_le`: suppose that two sets which are not joined by an edge never
  have weights `≥ 1 / n` and `> 1 / n`. Then `K_n ^ G` is `n`-colourable.

## Proof

If some colour class of `f : V → Fin n` has weight more than `1 / n`, give `f` this colour.
Otherwise all classes of `f` have weight exactly `1 / n`; call `f` balanced. A neighbour `g` of `f`
in `K_n ^ G` has no edge between the classes of `f` and `g` of the same colour. So `g` is balanced
if and only if `f` is. If `f` is balanced, then the class of colour `c` of `g` has weight `1 / n`
and it is in the set of the vertices which are not joined to the class of colour `c` of `f`. This
set has weight at most `1 / n`. So `g` is determined by `f`, and the balanced maps induce a
matching. Use two colours for them. The weight has to be positive: a graph with an `n`-clique has a
weight which satisfies the other conditions.
-/

namespace GraphCity.Touching

open SimpleGraph Exponential

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}

/-- **Expansion at the exact threshold.** -/
theorem colorGraph_colorable_of_weight_le (hn : 0 < n) (μ : V → ℝ) (hpos : ∀ v, 0 < μ v)
    (hμ : ∑ v, μ v = 1)
    (h : ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 1 / (n : ℝ) ≤ ∑ v ∈ A, μ v →
      ∑ v ∈ B, μ v ≤ 1 / (n : ℝ)) : (colorGraph n G).Colorable n := by
  classical
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact ⟨Coloring.mk (fun _ ↦ 0) fun {f g} hfg ↦ absurd (Subsingleton.elim f g) hfg.ne⟩
  let w : (V → Fin n) → Fin n → ℝ := fun f c ↦ ∑ v with f v = c, μ v
  have hsum : ∀ f, ∑ c, w f c = 1 := fun f ↦ by simp only [w]; rw [Finset.sum_fiberwise, hμ]
  have hadj : ∀ {f g}, (colorGraph n G).Adj f g → ∀ c, 1 / (n : ℝ) ≤ w f c →
      w g c ≤ 1 / (n : ℝ) := by
    intro f g hfg c hc
    refine h _ _ (fun a ha b hb hab ↦ ?_) hc
    exact hfg.2 hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  let Big : (V → Fin n) → Prop := fun f ↦ ∃ c, 1 / (n : ℝ) < w f c
  have hbal : ∀ f, ¬ Big f → ∀ c, w f c = 1 / (n : ℝ) := by
    intro f hf c
    have hle : ∀ c ∈ Finset.univ, w f c ≤ 1 / (n : ℝ) := fun c _ ↦ not_lt.1 fun hc ↦ hf ⟨c, hc⟩
    refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_ c (Finset.mem_univ c)
    have : (n : ℝ) ≠ 0 := by positivity
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel this]
  have hbig : ∀ {f g}, (colorGraph n G).Adj f g → Big f → Big g := by
    rintro f g hfg ⟨c, hc⟩
    by_contra hg
    exact absurd (hadj hfg.symm c (hbal g hg c).ge) (not_le.2 hc)
  have huniq : ∀ {f g g'}, ¬ Big f → (colorGraph n G).Adj f g → (colorGraph n G).Adj f g' →
      g = g' := by
    intro f g g' hf hg hg'
    have key : ∀ {k}, (colorGraph n G).Adj f k → ∀ c, (Finset.univ.filter fun v ↦ k v = c) =
        Finset.univ.filter fun v ↦ ∀ a, f a = c → ¬ G.Adj a v := by
      intro k hk c
      have hk' : ¬ Big k := fun h' ↦ hf (hbig hk.symm h')
      have hsub : (Finset.univ.filter fun v ↦ k v = c) ⊆
          Finset.univ.filter fun v ↦ ∀ a, f a = c → ¬ G.Adj a v := by
        intro v hv
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha hav ↦ ?_⟩
        exact hk.2 hav (ha.trans (Finset.mem_filter.1 hv).2.symm)
      by_contra hne
      obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hne)
      have hlt := Finset.sum_lt_sum_of_subset hsub hv hv' (hpos v) fun u _ _ ↦ (hpos u).le
      have hle := h (Finset.univ.filter fun v ↦ f v = c)
        (Finset.univ.filter fun v ↦ ∀ a, f a = c → ¬ G.Adj a v)
        (fun a ha b hb ↦ (Finset.mem_filter.1 hb).2 a (Finset.mem_filter.1 ha).2) (hbal f hf c).ge
      exact absurd (hbal k hk' c) (hlt.trans_le hle).ne
    funext v
    have h1 := (key hg (g v)).trans (key hg' (g v)).symm
    have h3 : v ∈ Finset.univ.filter fun u ↦ g u = g v :=
      Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
    rw [h1] at h3
    exact (Finset.mem_filter.1 h3).2.symm
  let e := Fintype.equivFin (V → Fin n)
  let Ψ : (V → Fin n) → Fin n := fun f ↦
    if hf : Big f then hf.choose
    else if ∃ g, (colorGraph n G).Adj f g ∧ e g < e f then ⟨1, h2⟩ else ⟨0, hn⟩
  have hlt : ∀ {f g}, ¬ Big f → (colorGraph n G).Adj f g → e g < e f → Ψ f ≠ Ψ g := by
    intro f g hf hfg hgf
    have hg : ¬ Big g := fun h' ↦ hf (hbig hfg.symm h')
    have h1 : Ψ f = ⟨1, h2⟩ := by
      simp only [Ψ, hf, dite_false]
      exact if_pos ⟨g, hfg, hgf⟩
    have h0 : Ψ g = ⟨0, hn⟩ := by
      simp only [Ψ, hg, dite_false]
      refine if_neg ?_
      rintro ⟨k, hk, hkg⟩
      rw [huniq hg hk hfg.symm] at hkg
      exact lt_asymm hkg hgf
    rw [h1, h0]
    simp
  refine ⟨Coloring.mk Ψ fun {f g} hfg ↦ ?_⟩
  by_cases hf : Big f
  · have hg := hbig hfg hf
    have h1 : 1 / (n : ℝ) < w f (Ψ f) := by
      simp only [Ψ, hf, dite_true]
      exact hf.choose_spec
    have h3 : 1 / (n : ℝ) < w g (Ψ g) := by
      simp only [Ψ, hg, dite_true]
      exact hg.choose_spec
    intro he
    rw [← he] at h3
    exact absurd (hadj hfg _ h1.le) (not_le.2 h3)
  · rcases lt_or_gt_of_ne fun h' ↦ hfg.ne (e.injective h') with h' | h'
    · exact (hlt (fun h'' ↦ hf (hbig hfg.symm h'')) hfg.symm h').symm
    · exact hlt hf hfg h'

end GraphCity.Touching
