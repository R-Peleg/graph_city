/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.BigFamily
import GraphCity.Coloring.Selector
import GraphCity.Products.ElZaharSauer

/-!
# Selectors at level three

The theorem of El-Zahar and Sauer says that `K_3 ^ G` is `3`-colourable if `G` is a finite graph
which is not `3`-colourable. We show that the colouring can be chosen independently of the names of
the colours: `G` has a selector at level `3`, without extra colours (`hasSelector_three`).

## Proof

Let `G` be connected, and take a big family `D` which contains every vertex set or its complement.
A *lift* of `f : V → ℤ/3` is a function `P : V → ℤ` with `P ≡ f`, which changes by at most one
between vertices with a common neighbour.

* If `f`, `g` are co-proper and `P` is a lift of `f`, then `g` has a lift `Q` such that
  `Q u - P v ∈ {1, 2}` for all edges `u ~ v`.
* Lifts of `f` differ by constant multiples of `3`, as `G` is connected and not bipartite.
* The *median* of `P` is the largest `t` with `{P ≥ t} ∈ D`. It is a value of `P`. If `P` and `Q`
  are as above, their medians differ by `1` or `2`.

So the median, modulo `3`, is a proper colouring of the maps which have a lift. If `f` has at most
two values, it has a lift, and its colour is the value which it takes on a member of `D`. This does
not depend on the names of the colours. All values occur in a map without lift, so its palette is
determined. For these maps we use the theorem of El-Zahar and Sauer.

## References

* M. El-Zahar, N. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
* Lifts to `ℤ` are the viewpoint of C. Tardif, M. Wrochna, *Hedetniemi's conjecture and strongly
  multiplicative graphs*, SIAM J. Discrete Math. 33 (2019) 2218–2250.
-/

namespace GraphCity.Selector

open SimpleGraph BigFamily Categorical Exponential

variable {V : Type*} {G : SimpleGraph V} {D : Set (Set V)} {f g : V → ZMod 3} {P Q : V → ℤ}

/-- A lift of `f` to the integers, which changes by at most one between vertices with a common
neighbour. -/
structure IsLift (G : SimpleGraph V) (f : V → ZMod 3) (P : V → ℤ) : Prop where
  cast : ∀ v, (P v : ZMod 3) = f v
  close : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → P v - P w ≤ 1

theorem three_dvd_iff {a : ℤ} : (a : ZMod 3) = 0 ↔ 3 ∣ a := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 3

/-- Lifts propagate to co-proper maps. -/
theorem IsLift.exists_next (hiso : ∀ u, ∃ v, G.Adj u v) (hfg : ∀ ⦃u v⦄, G.Adj u v → f u ≠ g v)
    (hP : IsLift G f P) :
    ∃ Q, IsLift G g Q ∧ ∀ ⦃u v⦄, G.Adj u v → Q u - P v = 1 ∨ Q u - P v = 2 := by
  choose nb hnb using hiso
  let r : V → ℤ := fun u ↦ ((g u - f (nb u)).val : ℤ)
  have hr : ∀ u, 1 ≤ r u ∧ r u ≤ 2 := fun u ↦ by
    have h1 := ZMod.val_lt (g u - f (nb u))
    have h2 : (g u - f (nb u)).val ≠ 0 := fun h ↦
      hfg (hnb u).symm (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
    simp only [r]
    omega
  have hcast : ∀ u, ((P (nb u) + r u : ℤ) : ZMod 3) = g u := by
    intro u
    simp only [r]
    push_cast
    rw [hP.cast, ZMod.natCast_zmod_val]
    ring
  have hQ : ∀ ⦃u v⦄, G.Adj u v → P (nb u) + r u - P v = 1 ∨ P (nb u) + r u - P v = 2 := by
    intro u v huv
    have h1 := hP.close (hnb u) huv
    have h2 := hP.close huv (hnb u)
    have h3 : ¬ (3 : ℤ) ∣ P (nb u) + r u - P v := by
      rw [← three_dvd_iff, Int.cast_sub, hcast, hP.cast, sub_eq_zero]
      exact fun h ↦ hfg huv.symm h.symm
    have := hr u
    omega
  refine ⟨fun u ↦ P (nb u) + r u, ⟨hcast, fun u v w huv huw ↦ ?_⟩, hQ⟩
  have h1 := hQ huv.symm
  have h2 := hQ huw.symm
  omega

/-- Two lifts of the same map differ by a constant multiple of `3`. -/
theorem IsLift.exists_eq_add (hG : G.Connected) (h2 : ¬ G.Colorable 2) (hP : IsLift G f P)
    (hQ : IsLift G f Q) : ∃ k : ℤ, ∀ v, Q v = P v + 3 * k := by
  classical
  have hdvd : ∀ v, 3 ∣ Q v - P v := fun v ↦ by
    rw [← three_dvd_iff, Int.cast_sub, hP.cast, hQ.cast, sub_self]
  have hstep : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → Q v - P v = Q w - P w := by
    intro u v w huv huw
    have h1 := hP.close huv huw
    have h2 := hP.close huw huv
    have h3 := hQ.close huv huw
    have h4 := hQ.close huw huv
    have h5 := hdvd v
    have h6 := hdvd w
    omega
  by_cases h : ∃ a b, G.Adj a b ∧ Q a - P a = Q b - P b
  · obtain ⟨a, b, hab, he⟩ := h
    have key : ∀ {x y : V} (_ : G.Walk x y), (Q x - P x = Q a - P a ∧ ∃ z, G.Adj x z ∧
        Q z - P z = Q a - P a) → Q y - P y = Q a - P a := by
      intro x y w
      induction w with
      | nil => exact And.left
      | cons hxz _ ih =>
        rintro ⟨h1, z, hz, h3⟩
        exact ih ⟨(hstep hxz hz).trans h3, _, hxz.symm, h1⟩
    obtain ⟨k, hk⟩ := hdvd a
    refine ⟨k, fun v ↦ ?_⟩
    obtain ⟨w⟩ := hG.preconnected a v
    have := key w ⟨rfl, b, hab, he.symm⟩
    omega
  · -- otherwise the difference alternates between two values
    push Not at h
    obtain ⟨a⟩ := hG.nonempty
    have key : ∀ {x y : V} (_ : G.Walk x y), (Q x - P x = Q a - P a ∨ ∀ z, G.Adj x z →
        Q z - P z = Q a - P a) → (Q y - P y = Q a - P a ∨ ∀ z, G.Adj y z →
          Q z - P z = Q a - P a) := by
      intro x y w
      induction w with
      | nil => exact id
      | cons hxz _ ih =>
        rintro (h1 | h1)
        · exact ih (Or.inr fun z hz ↦ (hstep hz hxz.symm).trans h1)
        · exact ih (Or.inl (h1 _ hxz))
    have c : G.Coloring Bool := Coloring.mk (fun v ↦ decide (Q v - P v = Q a - P a))
      fun {x y} hxy he ↦ by
        rw [decide_eq_decide] at he
        obtain ⟨w⟩ := hG.preconnected a x
        rcases key w (Or.inl rfl) with h1 | h1
        · exact h x y hxy (h1.trans (he.1 h1).symm)
        · have h3 := h1 y hxy
          exact h x y hxy ((he.2 h3).trans h3.symm)
    exact absurd (by simpa using c.colorable) h2

/-- `t` is the median of `P` with respect to `D`. -/
def IsMedian (D : Set (Set V)) (P : V → ℤ) (t : ℤ) : Prop :=
  {v | t ≤ P v} ∈ D ∧ {v | t + 1 ≤ P v} ∉ D

theorem IsMedian.exists_eq (hD : IsBigFamily G D) (hult : ∀ X, X ∈ D ∨ Xᶜ ∈ D) {t : ℤ}
    (h : IsMedian D P t) : ∃ v, P v = t := by
  obtain ⟨v, h1, h2⟩ := hD.inter h.1 ((hult _).resolve_left h.2)
  refine ⟨v, le_antisymm ?_ h1⟩
  have : ¬ t + 1 ≤ P v := h2
  omega

theorem IsMedian.unique (hD : IsBigFamily G D) {s t : ℤ} (hs : IsMedian D P s)
    (ht : IsMedian D P t) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hs.2 (hD.mono ht.1 fun v (hv : t ≤ P v) ↦ show s + 1 ≤ P v by omega)
  · exact ht.2 (hD.mono hs.1 fun v (hv : s ≤ P v) ↦ show t + 1 ≤ P v by omega)

theorem exists_isMedian [Finite V] [Nonempty V] (hD : IsBigFamily G D)
    (hult : ∀ X, X ∈ D ∨ Xᶜ ∈ D) (P : V → ℤ) : ∃ t, IsMedian D P t := by
  obtain ⟨a, ha⟩ := (Set.finite_range P).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range P).bddAbove
  have huniv : (Set.univ : Set V) ∈ D := by
    refine (hult Set.univ).resolve_right fun h ↦ ?_
    obtain ⟨v, hv, -⟩ := hD.inter h h
    exact hv trivial
  obtain ⟨t, ht, ht'⟩ := Int.exists_greatest_of_bdd (P := fun t ↦ {v | t ≤ P v} ∈ D)
    ⟨b, fun z hz ↦ by
      obtain ⟨v, hv, -⟩ := hD.inter hz hz
      exact (hv : z ≤ P v).trans (hb ⟨v, rfl⟩)⟩
    ⟨a, hD.mono huniv fun v _ ↦ ha ⟨v, rfl⟩⟩
  exact ⟨t, ht, fun h ↦ by have := ht' _ h; omega⟩

/-- Medians of related lifts differ by `1` or `2`. -/
theorem IsMedian.sub_eq (hD : IsBigFamily G D) (hult : ∀ X, X ∈ D ∨ Xᶜ ∈ D)
    (h : ∀ ⦃u v⦄, G.Adj u v → Q u - P v = 1 ∨ Q u - P v = 2) {s t : ℤ} (hs : IsMedian D Q s)
    (ht : IsMedian D P t) : s - t = 1 ∨ s - t = 2 := by
  have h1 : t + 1 ≤ s := by
    by_contra hlt
    refine hs.2 (hD.mono (hD.nbr_mem ht.1) ?_)
    rintro v ⟨u, hu, huv⟩
    have h3 : t ≤ P u := hu
    have h4 := h huv.symm
    change s + 1 ≤ Q v
    omega
  obtain ⟨v, ⟨u, hu, huv⟩, hv⟩ := hD.inter (hD.nbr_mem ((hult _).resolve_left ht.2)) hs.1
  have h3 : ¬ t + 1 ≤ P u := hu
  have h4 : s ≤ Q v := hv
  have h5 := h huv.symm
  omega

/-- A map with two values has a lift. If it has the value `c` on a member of `D`, then `c` is the
median. -/
theorem exists_isLift_of_two {c d : ZMod 3} (h : ∀ v, f v = c ∨ f v = d) :
    ∃ P, IsLift G f P ∧ ∀ D : Set (Set V), IsBigFamily G D → {v | f v = c} ∈ D →
      IsMedian D P c.val := by
  classical
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℤ, (s : ZMod 3) = d - c ∧ -1 ≤ s ∧ s ≤ 1 := by
    revert c d
    intro c d _
    generalize d - c = x
    have : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
    rcases this with rfl | rfl | rfl
    · exact ⟨0, by simp, by norm_num, by norm_num⟩
    · exact ⟨1, by simp, by norm_num, by norm_num⟩
    · exact ⟨-1, by decide, by norm_num, by norm_num⟩
  refine ⟨fun v ↦ if f v = c then c.val else c.val + s, ⟨fun v ↦ ?_, fun u v w _ _ ↦ ?_⟩,
    fun D hD hc ↦ ⟨hD.mono hc fun v hv ↦ ?_, fun h' ↦ ?_⟩⟩
  · by_cases hv : f v = c
    · simp [hv]
    · rw [if_neg hv, (h v).resolve_left hv]
      push_cast
      rw [hs, ZMod.natCast_zmod_val]
      ring
  · split_ifs <;> omega
  · have hv : f v = c := hv
    simp [hv]
  · obtain ⟨v, hv, hv'⟩ := hD.inter hc h'
    have hv : f v = c := hv
    simp [hv] at hv'

/-- **El-Zahar–Sauer, natural form.** Let `G` be a finite connected graph which is not
`3`-colourable, and let `D` be a big family containing every vertex set or its complement. There is
a proper colouring of `K_3 ^ G` which gives every map `f` one of its values. If `f` has at most two
values, its colour is the value which `f` takes on a member of `D`. -/
theorem exists_natural_coloring [Finite V] (hG : G.Connected) (h3 : ¬ G.Colorable 3)
    (hD : IsBigFamily G D) (hult : ∀ X, X ∈ D ∨ Xᶜ ∈ D) :
    ∃ col : (V → ZMod 3) → ZMod 3, (∀ f, ∃ v, f v = col f) ∧
      (∀ f g : V → ZMod 3, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → col f ≠ col g) ∧
        ∀ (f : V → ZMod 3) (a b c : ZMod 3), (∀ v, f v = a ∨ f v = b) → {v | f v = c} ∈ D →
          col f = c := by
  classical
  have := hG.nonempty
  have h2 : ¬ G.Colorable 2 := fun h ↦ h3 (h.mono (by omega))
  have hiso : ∀ u, ∃ v, G.Adj u v := by
    intro u
    by_contra hno
    push Not at hno
    refine h2 ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy ↦ ?_⟩
    have hx : ∀ x, x = u := by
      intro x
      obtain ⟨w⟩ := hG.preconnected u x
      cases w with
      | nil => rfl
      | cons h _ => exact absurd h (hno _)
    exact absurd (hx x ▸ hxy) (hno _)
  obtain ⟨ψ⟩ : (colorGraph 3 G).Colorable 3 :=
    (ElZaharSauer.colorable_three (product_colorGraph_colorable 3 G)).resolve_left h3
  have hemp := isEmpty_hom_iff.2 h3
  have hψ : ∀ f g : V → ZMod 3, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) →
      (ψ f : ZMod 3) ≠ (ψ g : ZMod 3) := fun f g hfg ↦ ψ.valid (adj_iff_coproper.2 hfg)
  let ψ' : (V → ZMod 3) → ZMod 3 := fun f ↦ ψ f
  let col : (V → ZMod 3) → ZMod 3 := fun f ↦ if hf : ∃ P, IsLift G f P then
    (((exists_isMedian hD hult hf.choose).choose : ℤ) : ZMod 3) else ψ' f
  -- the colour does not depend on the choice of the lift
  have hcol : ∀ {f P t}, IsLift G f P → IsMedian D P t → col f = (t : ZMod 3) := by
    intro f P t hP ht
    have hf : ∃ P, IsLift G f P := ⟨P, hP⟩
    have hs := (exists_isMedian hD hult hf.choose).choose_spec
    have hcf : col f = (((exists_isMedian hD hult hf.choose).choose : ℤ) : ZMod 3) := dif_pos hf
    rw [hcf]
    generalize (exists_isMedian hD hult hf.choose).choose = s at hs ⊢
    obtain ⟨k, hk⟩ := hP.exists_eq_add hG h2 hf.choose_spec
    have : IsMedian D hf.choose (t + 3 * k) := by
      refine ⟨?_, ?_⟩
      · convert ht.1 using 3 with v
        rw [hk]
        omega
      · convert ht.2 using 4 with v
        rw [hk]
        omega
    rw [hs.unique hD this]
    push_cast
    rw [show (3 : ZMod 3) = 0 from rfl]
    simp
  have hcol' : ∀ {f}, (¬ ∃ P, IsLift G f P) → col f = ψ' f := fun hf ↦ dif_neg hf
  refine ⟨col, fun f ↦ ?_, fun f g hfg ↦ ?_, fun f a b c hab hc ↦ ?_⟩
  · by_cases hf : ∃ P, IsLift G f P
    · obtain ⟨P, hP⟩ := hf
      obtain ⟨t, ht⟩ := exists_isMedian hD hult P
      obtain ⟨v, hv⟩ := ht.exists_eq hD hult
      exact ⟨v, by rw [hcol hP ht, ← hv, hP.cast]⟩
    · -- all values occur
      by_contra hne
      push Not at hne
      refine hf ?_
      obtain ⟨P, hP, -⟩ := exists_isLift_of_two (G := G) (f := f) (c := col f + 1)
        (d := col f + 2) fun v ↦ by
          have : ∀ x z : ZMod 3, x ≠ z → x = z + 1 ∨ x = z + 2 := by decide
          exact this _ _ (hne v)
      exact ⟨P, hP⟩
  · have hgf : ∀ ⦃u v⦄, G.Adj u v → g u ≠ f v := fun u v huv ↦ (hfg huv.symm).symm
    by_cases hf : ∃ P, IsLift G f P
    · obtain ⟨P, hP⟩ := hf
      obtain ⟨Q, hQ, hPQ⟩ := hP.exists_next hiso hfg
      obtain ⟨t, ht⟩ := exists_isMedian hD hult P
      obtain ⟨s, hs⟩ := exists_isMedian hD hult Q
      rw [hcol hP ht, hcol hQ hs]
      intro he
      have h1 : (3 : ℤ) ∣ s - t := by
        rw [← three_dvd_iff, Int.cast_sub, he, sub_self]
      have := hs.sub_eq hD hult hPQ ht
      omega
    · have hg : ¬ ∃ P, IsLift G g P := fun ⟨Q, hQ⟩ ↦ by
        obtain ⟨P, hP, -⟩ := hQ.exists_next hiso hgf
        exact hf ⟨P, hP⟩
      rw [hcol' hf, hcol' hg]
      exact hψ f g hfg
  · obtain ⟨v, hv, -⟩ := hD.inter hc hc
    have hv : f v = c := hv
    obtain ⟨d, hd⟩ : ∃ d, ∀ v, f v = c ∨ f v = d := by
      rcases hab v with h | h
      · exact ⟨b, fun w ↦ (hab w).imp (fun h' ↦ h'.trans (h.symm.trans hv)) id⟩
      · exact ⟨a, fun w ↦ (hab w).symm.imp (fun h' ↦ h'.trans (h.symm.trans hv)) id⟩
    obtain ⟨P, hP, hP'⟩ := exists_isLift_of_two (G := G) hd
    rw [hcol hP (hP' D hD hc)]
    simp

theorem hasSelector_three_of_connected [Finite V] (hG : G.Connected) (h3 : ¬ G.Colorable 3) :
    HasSelector G 3 Empty := fun N ↦ by
  classical
  obtain ⟨D, -, hD, hult⟩ := exists_ultra (fun h ↦ h3 (h.mono (by omega))) (isBigFamily_empty G)
  obtain ⟨col, h1, h2, h4⟩ := exists_natural_coloring hG h3 hD hult
  -- names for the colours in each palette
  have hε : ∀ T : Finset (Fin N), ∃ ε : Fin N → ZMod 3, T.card ≤ 3 → Set.InjOn ε T := by
    intro T
    by_cases hT : T.card ≤ 3
    · obtain ⟨e⟩ : Nonempty (T ↪ ZMod 3) := Function.Embedding.nonempty_of_card_le (by
        rwa [Fintype.card_coe, ZMod.card])
      refine ⟨fun c ↦ if hc : c ∈ T then e ⟨c, hc⟩ else 0, fun _ c hc d hd hcd ↦ ?_⟩
      have hc' : c ∈ T := hc
      have hd' : d ∈ T := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (e.injective hcd)
    · exact ⟨0, fun h ↦ absurd h hT⟩
  choose ε hε using hε
  let im : (V → Fin N) → Finset (Fin N) := fun f ↦ Finset.univ.filter fun c ↦ ∃ v, f v = c
  have him : ∀ f v, f v ∈ im f := fun f v ↦ by simp [im]
  choose w hw using fun f : V → Fin N ↦ h1 (ε (im f) ∘ f)
  -- the choice of names does not matter
  have key : ∀ (f : V → Fin N) (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ 3 →
      ε S (f (w f)) = col (ε S ∘ f) := by
    intro f S hf hS
    have hsub : im f ⊆ S := by
      intro c hc
      obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 hc).2
      exact hf v
    rcases hsub.eq_or_ssubset with he | hlt
    · rw [← he]
      exact hw f
    · have hcard : (im f).card ≤ 2 := by
        have := Finset.card_lt_card hlt
        omega
      obtain ⟨a, b, hab⟩ : ∃ a b, ∀ v, f v = a ∨ f v = b := by
        obtain ⟨v₀⟩ := hG.nonempty
        by_cases h : ∃ v, f v ≠ f v₀
        · obtain ⟨v, hv⟩ := h
          refine ⟨f v₀, f v, fun u ↦ ?_⟩
          by_contra hne
          push Not at hne
          have : ({f v₀, f v, f u} : Finset (Fin N)).card ≤ (im f).card :=
            Finset.card_le_card (by simp [Finset.insert_subset_iff, him])
          rw [Finset.card_eq_three.2 ⟨_, _, _, hv.symm, hne.1.symm, hne.2.symm, rfl⟩] at this
          omega
        · push Not at h
          exact ⟨f v₀, f v₀, fun v ↦ Or.inl (h v)⟩
      obtain ⟨c, hc⟩ : ∃ c, {v | f v = c} ∈ D := by
        rcases hult {v | f v = a} with h | h
        · exact ⟨a, h⟩
        · exact ⟨b, hD.mono h fun v hv ↦ (hab v).resolve_left hv⟩
      obtain ⟨v, hv, -⟩ := hD.inter hc hc
      have hv : f v = c := hv
      have hblock : ∀ η : Fin N → ZMod 3, col (η ∘ f) = η c := fun η ↦
        h4 _ (η a) (η b) _ (fun v ↦ (hab v).imp (congrArg η) (congrArg η))
          (hD.mono hc fun v hv ↦ congrArg η hv)
      have h5 : f (w f) = c := hε (im f) (by omega) (him f _) (hv ▸ him f v)
        ((hw f).trans (hblock _))
      rw [h5, hblock]
  refine ⟨fun f ↦ .inl (f (w f)), fun f c hc ↦ ⟨w f, Sum.inl_injective hc⟩,
    fun f g S hf hg hS hfg he ↦ ?_⟩
  have he : f (w f) = g (w g) := Sum.inl_injective he
  refine h2 (ε S ∘ f) (ε S ∘ g) (fun u v huv he' ↦ ?_) ?_
  · exact hfg huv (hε S hS (hf u) (hg v) he')
  · rw [← key f S hf hS, ← key g S hg hS, he]

/-- **Selectors at level three.** A finite graph which is not `3`-colourable has a selector at level
`3`, without extra colours. This strengthens the El-Zahar–Sauer theorem: the colouring of `K_3 ^ G`
can be chosen independently of the names of the colours. -/
theorem hasSelector_three [Finite V] (h3 : ¬ G.Colorable 3) : HasSelector G 3 Empty := by
  rw [colorable_iff_forall_connectedComponent] at h3
  push Not at h3
  obtain ⟨C, hC⟩ := h3
  exact (hasSelector_three_of_connected C.connected_toSimpleGraph hC).of_hom C.toSimpleGraph_hom

end GraphCity.Selector
