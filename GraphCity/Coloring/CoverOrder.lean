/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Persistent
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Minimal

/-!
# Persistence as a condition on linear orders

For a set `A` of vertices let `opp A` be the set of vertices without a neighbour in `A`. Call `A`
closed if `opp (opp A) = A`. We consider tuples `A = (A₁, …, A_q)` of closed sets which cover the
vertices, ordered by inclusion in every coordinate. A minimal cover `A` is *live* if its opposite
`opps A = (opp A₁, …, opp A_q)` is also a cover.

* `persistent_iff_orders`: `G` is persistent at `q` iff there are `q` linear orders on the set of
  live minimal covers and their opposites, which extend inclusion, such that every live minimal
  cover `A` comes strictly after `opps A` in at least one of them.
* `minimal_iff`: a closed cover `A` is minimal iff each `Aᵢ` is the closure of its private part
  `Aᵢ \ ⋃_{j ≠ i} Aⱼ`.
* `ncard_closed_le`: let `b` be the largest size of an induced matching in the bipartite double
  cover of `G`. Then there are at most `∑_{j ≤ b} C(n, j)` closed sets, so for fixed `b` and `q`
  only polynomially many tuples have to be ordered (`ncard_coverPoset_le`).

The first condition mentions neither products nor other graphs.

## Proof

*Sufficiency.* Let `φ` be a colouring of `G × H` with `q` colours. For a vertex `h` of `H` let
`B(h)` be the tuple of the closures of the colour classes of `φ(·, h)`. If `h` and `h'` are
adjacent, then there is no edge of `G` between the classes of the same colour, so `B(h) ≤ opps
B(h')`. Choose a minimal cover `A(h) ≤ B(h)`. Then `A(h) ≤ opps A(h')` for adjacent `h`, `h'`, so
`A(h)` is live. Colour `h` with an order in which `A(h)` comes after `opps A(h)`. If adjacent `h`
and `h'` had the same colour, then in this order `opps A(h) < A(h) ≤ opps A(h') < A(h') ≤ opps
A(h)`, a contradiction.

*Necessity.* Join two live minimal covers `A`, `B` if `A ≤ opps B`. This relation is symmetric, and
`A ≤ opps A` would give a proper colouring of `G`. The product of `G` with this graph is
`q`-colourable: colour `(v, A)` with some `i` such that `v ∈ Aᵢ`. By persistence the graph of covers
has a colouring `ψ` with `q` colours. For a colour `c` let `U` be the set of all tuples above a
cover of colour `c`. If `ψ A = c`, then `A ∈ U` and `opps A ∉ U`. Take a linear order which extends
inclusion and in which the elements of `U` come last.

## References

* https://github.com/elazarg/fresh, `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`,
  Section 2. These notes were written by a language model.
-/

namespace GraphCity.Persistence

open SimpleGraph Categorical

variable {V : Type*} {G : SimpleGraph V} {q : ℕ} {A B : Set V}

/-! ### Closed sets -/

/-- The vertices without a neighbour in `A`. -/
def opp (G : SimpleGraph V) (A : Set V) : Set V := {v | ∀ a ∈ A, ¬ G.Adj a v}

theorem subset_opp_comm : A ⊆ opp G B ↔ B ⊆ opp G A :=
  ⟨fun h _ hb _ ha hab ↦ h ha _ hb hab.symm, fun h _ ha _ hb hab ↦ h hb _ ha hab.symm⟩

theorem opp_anti (h : A ⊆ B) : opp G B ⊆ opp G A := fun _ hv a ha ↦ hv a (h ha)

theorem subset_opp_opp : A ⊆ opp G (opp G A) := subset_opp_comm.1 subset_rfl

theorem opp_opp_opp : opp G (opp G (opp G A)) = opp G A :=
  (opp_anti subset_opp_opp).antisymm subset_opp_opp

/-- The tuple of the opposite sets. -/
def opps (G : SimpleGraph V) (A : Fin q → Set V) : Fin q → Set V := fun i ↦ opp G (A i)

theorem le_opps_comm {A B : Fin q → Set V} : A ≤ opps G B ↔ B ≤ opps G A :=
  ⟨fun h i ↦ subset_opp_comm.1 (h i), fun h i ↦ subset_opp_comm.1 (h i)⟩

theorem opps_anti {A B : Fin q → Set V} (h : A ≤ B) : opps G B ≤ opps G A := fun i ↦ opp_anti (h i)

/-- A tuple of closed sets which covers the vertices. -/
structure IsCover (G : SimpleGraph V) (A : Fin q → Set V) : Prop where
  closed : ∀ i, opp G (opp G (A i)) = A i
  covers : ∀ v, ∃ i, v ∈ A i

/-- The minimal covers whose opposite is also a cover. -/
def liveCovers (G : SimpleGraph V) (q : ℕ) : Set (Fin q → Set V) :=
  {A | Minimal (IsCover G) A ∧ ∀ v, ∃ i, v ∈ opps G A i}

/-- The live minimal covers and their opposites, ordered by inclusion in every coordinate. -/
def coverPoset (G : SimpleGraph V) (q : ℕ) : Set (Fin q → Set V) :=
  liveCovers G q ∪ opps G '' liveCovers G q

/-! ### The order criterion -/

theorem exists_linear_extension {P : Type*} (r : PartialOrder P) :
    ∃ L : LinearOrder P, ∀ a b : P, r.le a b → L.le a b :=
  ⟨(inferInstance : LinearOrder (LinearExtension P)), fun _ _ h ↦ toLinearExtension.monotone h⟩

/-- For an upper set `U` there is a linear extension in which the elements of `U` come last. -/
theorem exists_linearOrder {P : Type*} [PartialOrder P] {U : Set P} (hU : IsUpperSet U) :
    ∃ L : LinearOrder P, (∀ a b : P, a ≤ b → L.le a b) ∧ ∀ a ∉ U, ∀ b ∈ U, L.lt a b := by
  let r : PartialOrder P :=
    { le := fun a b ↦ a ≤ b ∨ (a ∉ U ∧ b ∈ U)
      lt := fun a b ↦ (a ≤ b ∨ (a ∉ U ∧ b ∈ U)) ∧ ¬ (b ≤ a ∨ (b ∉ U ∧ a ∈ U))
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_refl := fun a ↦ .inl le_rfl
      le_trans := by
        rintro a b c (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
        · exact .inl (h.trans k)
        · exact .inr ⟨fun ha ↦ k (hU h ha), k'⟩
        · exact .inr ⟨h, hU k h'⟩
        · exact absurd h' k
      le_antisymm := by
        rintro a b (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
        · exact le_antisymm h k
        · exact absurd (hU h k') k
        · exact absurd (hU k h') h
        · exact absurd h' k }
  obtain ⟨L, hL⟩ := exists_linear_extension r
  refine ⟨L, fun a b h ↦ hL a b (Or.inl h), fun a ha b hb ↦ ?_⟩
  exact @lt_of_le_of_ne P L.toPartialOrder a b (hL a b (Or.inr ⟨ha, hb⟩)) fun h ↦ ha (h ▸ hb)

theorem not_cycle {P : Type*} (L : LinearOrder P) {a b c d : P} (h1 : L.lt a b) (h2 : L.le b c)
    (h3 : L.lt c d) (h4 : L.le d a) : False := by
  let := L
  exact lt_irrefl _ (((h1.trans_le h2).trans h3).trans_le h4)

/-- **Order criterion.** `G` is persistent at `q` iff there are `q` linear orders extending
inclusion on the live minimal covers and their opposites, such that each live minimal cover comes
strictly after its opposite in one of them. -/
theorem persistent_iff_orders [Finite V] : Persistent G q ↔
    ∃ L : Fin q → LinearOrder (coverPoset G q), (∀ c A B, A ≤ B → (L c).le A B) ∧
      ∀ A, ∀ hA : A ∈ liveCovers G q, ∃ c, (L c).lt ⟨opps G A, .inr ⟨A, hA, rfl⟩⟩ ⟨A, .inl hA⟩ := by
  constructor
  · intro hG
    have hcov : ∀ (A : liveCovers G q) (v : V), ∃ i, v ∈ A.1 i := fun A ↦ A.2.1.1.covers
    choose κ hκ using hcov
    let J : SimpleGraph (liveCovers G q) :=
      { Adj := fun A B ↦ A.1 ≤ opps G B.1
        symm := ⟨fun _ _ h ↦ le_opps_comm.1 h⟩
        loopless := ⟨fun A h ↦ hG.not_colorable ⟨Coloring.mk (κ A) fun {v w} hvw he ↦
          h _ (hκ A v) w (he ▸ hκ A w) hvw.symm⟩⟩ }
    obtain ⟨ψ⟩ := hG.colorable (H := J) ⟨Coloring.mk (fun x ↦ κ x.2 x.1) fun {x y} hxy he ↦
      hxy.2 _ (hκ x.2 x.1) y.1 (he ▸ hκ y.2 y.1) hxy.1.symm⟩
    let U : Fin q → Set (coverPoset G q) := fun c ↦ {X | ∃ A, ψ A = c ∧ A.1 ≤ X.1}
    have hU : ∀ c, IsUpperSet (U c) := by
      rintro c X Y hXY ⟨A, hA, hAX⟩
      exact ⟨A, hA, hAX.trans hXY⟩
    choose L hL hL' using fun c ↦ exists_linearOrder (hU c)
    refine ⟨L, hL, fun A hA ↦ ⟨ψ ⟨A, hA⟩, hL' _ _ ?_ _ ⟨⟨A, hA⟩, rfl, le_rfl⟩⟩⟩
    rintro ⟨B, hB, hBA⟩
    exact ψ.valid (v := B) (w := ⟨A, hA⟩) hBA hB
  · rintro ⟨L, hL, hL'⟩ W _ H ⟨φ⟩
    have hV : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      have hs : ∀ X Y : Fin q → Set V, X = Y := fun X Y ↦ funext fun i ↦ Subsingleton.elim _ _
      have hA : (fun _ ↦ ∅ : Fin q → Set V) ∈ liveCovers G q :=
        ⟨⟨⟨fun i ↦ Subsingleton.elim _ _, fun v ↦ isEmptyElim v⟩, fun B _ _ ↦ (hs _ _).le⟩,
          fun v ↦ isEmptyElim v⟩
      obtain ⟨c, hc⟩ := hL' _ hA
      exact @ne_of_lt _ (L c).toPreorder _ _ hc (Subtype.ext (hs _ _))
    let cls : W → Fin q → Set V := fun h i ↦ {v | φ (v, h) = i}
    have h1 : ∀ h, IsCover G (opps G (opps G (cls h))) := fun h ↦
      ⟨fun i ↦ opp_opp_opp, fun v ↦ ⟨φ (v, h), subset_opp_opp rfl⟩⟩
    choose A hAle hA using fun h ↦ exists_minimal_le_of_wellFoundedLT (IsCover G) _ (h1 h)
    have h2 : ∀ h h', H.Adj h h' → A h ≤ opps G (A h') := by
      intro h h' hh
      have h3 : cls h ≤ opps G (cls h') := fun i v hv a ha hav ↦
        φ.map_adj (show (product G H).Adj (v, h) (a, h') from ⟨hav.symm, hh⟩)
          ((hv : φ (v, h) = i).trans (ha : φ (a, h') = i).symm)
      calc A h ≤ opps G (opps G (cls h)) := hAle h
        _ ≤ opps G (opps G (opps G (cls h'))) := opps_anti (opps_anti h3)
        _ ≤ opps G (A h') := opps_anti (hAle h')
    have hlive : ∀ h, (∃ h', H.Adj h h') → A h ∈ liveCovers G q := by
      rintro h ⟨h', hh⟩
      refine ⟨hA h, fun v ↦ ?_⟩
      obtain ⟨i, hi⟩ := (hA h').1.covers v
      exact ⟨i, h2 h' h hh.symm i hi⟩
    classical
    let c : W → Fin q := fun h ↦ if hh : ∃ h', H.Adj h h' then (hL' _ (hlive h hh)).choose
      else φ (Classical.arbitrary V, h)
    have hc : ∀ h (hh : ∃ h', H.Adj h h'),
        (L (c h)).lt ⟨opps G (A h), .inr ⟨_, hlive h hh, rfl⟩⟩ ⟨A h, .inl (hlive h hh)⟩ := by
      intro h hh
      rw [show c h = (hL' _ (hlive h hh)).choose from dif_pos hh]
      exact (hL' _ (hlive h hh)).choose_spec
    refine ⟨Coloring.mk c fun {h h'} hh he ↦ ?_⟩
    have k1 := hc h ⟨h', hh⟩
    have k2 := hc h' ⟨h, hh.symm⟩
    rw [← he] at k2
    exact not_cycle (L (c h)) k1 (hL (c h) _ _ (h2 h h' hh)) k2 (hL (c h) _ _ (h2 h' h hh.symm))

/-! ### Minimal covers and the number of closed sets -/

/-- The part of `Aᵢ` which is not covered by the other sets. -/
def priv (A : Fin q → Set V) (i : Fin q) : Set V := {v | v ∈ A i ∧ ∀ j ≠ i, v ∉ A j}

/-- A closed cover is minimal iff each of its sets is the closure of its private part. -/
theorem minimal_iff {A : Fin q → Set V} (hA : IsCover G A) :
    Minimal (IsCover G) A ↔ ∀ i, opp G (opp G (priv A i)) = A i := by
  classical
  constructor
  · intro h i
    have h1 : opp G (opp G (priv A i)) ⊆ A i := by
      rw [← hA.closed i]
      exact opp_anti (opp_anti fun v hv ↦ hv.1)
    refine h1.antisymm ?_
    have h2 : IsCover G (Function.update A i (opp G (opp G (priv A i)))) := by
      refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
      · rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, opp_opp_opp]
        · rw [Function.update_of_ne hj]; exact hA.closed j
      · by_cases hv : ∃ j ≠ i, v ∈ A j
        · obtain ⟨j, hj, hv⟩ := hv
          exact ⟨j, by rwa [Function.update_of_ne hj]⟩
        · push Not at hv
          obtain ⟨j, hj⟩ := hA.covers v
          obtain rfl : j = i := by
            by_contra hne
            exact hv j hne hj
          exact ⟨j, by rw [Function.update_self]; exact subset_opp_opp ⟨hj, hv⟩⟩
    have h3 : Function.update A i (opp G (opp G (priv A i))) ≤ A := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hj]
    have h4 := h.2 h2 h3 i
    rwa [Function.update_self] at h4
  · refine fun h ↦ ⟨hA, fun B hB hBA i ↦ ?_⟩
    have h1 : priv A i ⊆ B i := by
      rintro v ⟨-, hv⟩
      obtain ⟨j, hj⟩ := hB.covers v
      obtain rfl : j = i := by
        by_contra hne
        exact hv j hne (hBA j hj)
      exact hj
    rw [← h i, ← hB.closed i]
    exact opp_anti (opp_anti h1)

/-- Every closed set is the opposite of a set `S` such that the bipartite double cover has an
induced matching which covers `S`. -/
theorem exists_matching_generator [Finite V] (A : Set V) : ∃ S : Finset V, opp G S = opp G A ∧
    ∃ x y : Fin S.card → V, ∀ i j, G.Adj (x i) (y j) ↔ i = j := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS, hmin⟩ : ∃ S : Finset V, opp G S = opp G A ∧
      ∀ T : Finset V, opp G T = opp G A → S.card ≤ T.card := by
    have hne : ∃ n, ∃ S : Finset V, opp G S = opp G A ∧ S.card = n :=
      ⟨_, A.toFinset, by rw [Set.coe_toFinset], rfl⟩
    obtain ⟨S, hS, hc⟩ := Nat.find_spec hne
    exact ⟨S, hS, fun T hT ↦ hc ▸ Nat.find_min' hne ⟨T, hT, rfl⟩⟩
  refine ⟨S, hS, ?_⟩
  have key : ∀ x ∈ S, ∃ y, G.Adj x y ∧ ∀ z ∈ S, G.Adj z y → z = x := by
    intro x hx
    by_contra hne
    push Not at hne
    refine absurd (hmin (S.erase x) (hS ▸ Set.Subset.antisymm (fun v hv a ha hav ↦ ?_)
      (opp_anti (by simp)))) (by
            rw [Finset.card_erase_of_mem hx]
            have := Finset.card_pos.2 ⟨x, hx⟩
            omega)
    rcases eq_or_ne a x with rfl | hne'
    · obtain ⟨z, hz, hzv, hza⟩ := hne v hav
      exact hv z (by simpa using ⟨hz, hza⟩) hzv
    · exact hv a (by simpa using ⟨ha, hne'⟩) hav
  choose! y hy hy' using key
  let e := S.equivFin
  refine ⟨fun i ↦ (e.symm i).1, fun i ↦ y (e.symm i).1, fun i j ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact e.symm.injective (Subtype.ext (hy' _ (e.symm j).2 _ (e.symm i).2 h))
  · rintro rfl
    exact hy _ (e.symm i).2

/-- The number of closed sets is polynomial, if the induced matchings of the bipartite double cover
have bounded size. -/
theorem ncard_closed_le [Fintype V] {b : ℕ}
    (hb : ∀ (m : ℕ) (x y : Fin m → V), (∀ i j, G.Adj (x i) (y j) ↔ i = j) → m ≤ b) :
    {A : Set V | opp G (opp G A) = A}.ncard ≤
      ∑ j ∈ Finset.range (b + 1), (Fintype.card V).choose j := by
  classical
  have h1 : {A : Set V | opp G (opp G A) = A} ⊆
      (((Finset.range (b + 1)).biUnion fun j ↦ Finset.powersetCard j Finset.univ).image
        fun S : Finset V ↦ opp G (S : Set V) : Finset (Set V)) := by
    intro A hA
    obtain ⟨S, hS, x, y, hxy⟩ := exists_matching_generator (G := G) (opp G A)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨S, ?_, hS.trans hA⟩)
    exact Finset.mem_biUnion.2 ⟨S.card, Finset.mem_range.2 (Nat.lt_succ_of_le (hb _ x y hxy)),
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- The set which has to be ordered has at most `2 L ^ q` elements, where `L` is the bound for the
number of closed sets. -/
theorem ncard_coverPoset_le [Fintype V] {b : ℕ}
    (hb : ∀ (m : ℕ) (x y : Fin m → V), (∀ i j, G.Adj (x i) (y j) ↔ i = j) → m ≤ b) :
    (coverPoset G q).ncard ≤ 2 * (∑ j ∈ Finset.range (b + 1), (Fintype.card V).choose j) ^ q := by
  classical
  let C : Set (Set V) := {A | opp G (opp G A) = A}
  have h1 : (liveCovers G q).ncard ≤ C.ncard ^ q := by
    have h2 : Set.ncard {A : Fin q → Set V | ∀ i, A i ∈ C} = C.ncard ^ q := by
      let e : ↥{A : Fin q → Set V | ∀ i, A i ∈ C} ≃ (Fin q → C) :=
        ⟨fun A i ↦ ⟨A.1 i, A.2 i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩, fun _ ↦ rfl,
          fun _ ↦ rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fun,
        Nat.card_eq_fintype_card (α := Fin q),
        Fintype.card_fin, Nat.card_coe_set_eq]
    rw [← h2]
    exact Set.ncard_le_ncard (fun A hA ↦ hA.1.1.closed) (Set.toFinite _)
  have h2 : C.ncard ^ q ≤ (∑ j ∈ Finset.range (b + 1), (Fintype.card V).choose j) ^ q :=
    Nat.pow_le_pow_left (ncard_closed_le hb) q
  have h3 : (opps G '' liveCovers G q).ncard ≤ (liveCovers G q).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  have h4 := Set.ncard_union_le (liveCovers G q) (opps G '' liveCovers G q)
  change (liveCovers G q ∪ _).ncard ≤ _
  omega

end GraphCity.Persistence
