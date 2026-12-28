/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeCode
import GraphCity.Coloring.SelectorHub
import Mathlib.Data.Finset.Sort

/-!
# Iterated cones of graphs which are not `4`-colourable

Let `G` be a finite graph which is not `4`-colourable.

* `colorGraph_four_join_top_colorable`: if `K_4 ^ G` is `q`-colourable, then `K_{4 + j} ^ (G ∨ K_j)`
  is `(4 + j)`-colourable for all `j ≥ q + 5`.
* `colorGraph_four_join_top_colorable_of_colorable`: if `K_4 ^ G` is `4`-colourable, this holds for
  all `j ≥ 8`.

## Proof

We give codes to pairs `(f, S)`, where `S = {s₀ < s₁ < s₂ < s₃}` is a palette containing the image
`T` of `f`. Let `Ψ` be a selector for `G` at level three, and `c = Ψ f ∈ T`. The code is the colour
`c` itself, or one of the symbols `B₀, …, B₃`, or a symbol `A_x`, where `x = α(f, S)` is a name of
the colour of `f` in a colouring of `K_S ^ G`.
* `T = S`: the code is `A_x`.
* `|T| = 3` and `c` is the middle element of `T`: the code is `A_x`.
* `T = {s₀, s₁, s₂}` or `T = {s₁, s₂, s₃}`, and `c` is not the middle element: the code is `c`.
* `T = {s₀, s₂, s₃}` or `T = {s₀, s₃}`, and `c` is `s₀` or `s₃`: the code is `B₀` or `B₂`.
* `T = {s₀, s₁, s₃}`, and `c` is `s₀` or `s₃`: the code is `B₁` or `B₃`.
* `T = {s₂, s₃}` and `c = s₂`, or `T = {s₀, s₁}` and `c = s₁`: the code is `A_x`.
* In all other cases the code is `c`.

Let `(f, S)` and `(g, S')` have the same code, where `f`, `g` are co-proper with images
`T, T' ⊆ S ∩ S'`. Let `c = Ψ f`, `d = Ψ g`. If `|T ∪ T'| ≤ 3`, then `c ≠ d`. If `|T ∪ T'| = 4`, then
`S = S' = T ∪ T'`.
* The code is a colour: `c = d`, so `T ∪ T' = S = S'`. By the table two sets with the code `c` do
  not cover `S`.
* The code is `B₀` or `B₁`: then `c = min S` and `d = min S'`. As `c ∈ S'` and `d ∈ S`, we have
  `c = d`. So `T ∪ T' = S = S'`. But `T`, `T'` both miss `s₁`, or both miss `s₂`. The symbols `B₂`,
  `B₃` are similar, with the maxima.
* The code is `A_x` and `S = S'`: this is excluded by the choice of the names `α`.
* The code is `A_x` and `S ≠ S'`: then `|T ∪ T'| ≤ 3`, and `c ≠ d`. If `|T| = |T'| = 3`, then
  `T = T'`, and `c = d` is the middle element. If `T` consists of the two largest elements of `S`,
  and `T'` of those of `S'`, then `T = T'` since `T, T' ⊆ S ∩ S'`, and again `c = d`. If `T`
  consists of the two largest elements of `S`, and `|T'| = 3`, then `T'` contains `T` and an element
  of `S` below, so `c = d`. The same holds for the two smallest elements. It remains that `T`
  consists of the two largest elements of `S`, and `T'` of the two smallest ones of `S'`. This case
  is excluded by the choice of `α`.

*The names.* If `K_4 ^ G` is `4`-colourable, there is a colouring of `K_S ^ G` by `S` in which the
colour of a map is one of its values. Let `α(f, S)` be the position of this colour in `S`. In the
last case the positions are in `{2, 3}` and in `{0, 1}`. In general let `α(f, S)` be one of the `q`
colours, except if `T = {s₀, s₁}`, where it is one new symbol.
-/

namespace GraphCity.ConeCode

open SimpleGraph Categorical Exponential Join Selector

variable {V : Type*} {G : SimpleGraph V} {j q : ℕ}

/-- The table of codes. Here `T` is the set of positions of the values of `f` in the palette, and
`c` is the position of the selected value. The code is the value (`none`), or a name of the colour
of `f` in the palette (`some none`), or one of four symbols. -/
def kind (T : Finset (Fin 4)) (c : Fin 4) : Option (Option (Fin 4)) :=
  if T = Finset.univ then some none
  else if T = {0, 1, 2} then if c = 1 then some none else none
  else if T = {1, 2, 3} then if c = 2 then some none else none
  else if T = {0, 1, 3} then
    if c = 1 then some none else if c = 0 then some (some 1) else some (some 3)
  else if T = {0, 2, 3} then
    if c = 2 then some none else if c = 0 then some (some 0) else some (some 2)
  else if T = {0, 3} then if c = 0 then some (some 0) else some (some 2)
  else if T = {2, 3} then if c = 2 then some none else none
  else if T = {0, 1} then if c = 1 then some none else none
  else none

theorem kind_none : ∀ (T T' : Finset (Fin 4)) (c : Fin 4), c ∈ T → c ∈ T' → kind T c = none →
    kind T' c = none → T ∪ T' ≠ Finset.univ := by
  decide +kernel

theorem kind_symbol_position : ∀ (T : Finset (Fin 4)) (c i : Fin 4), c ∈ T →
    kind T c = some (some i) → c = if i < 2 then 0 else 3 := by
  decide +kernel

theorem kind_symbol_union : ∀ (T T' : Finset (Fin 4)) (c c' i : Fin 4),
    kind T c = some (some i) → kind T' c' = some (some i) → T ∪ T' ≠ Finset.univ := by
  decide +kernel

theorem kind_name_unique : ∀ T : Finset (Fin 4), T.card ≤ 2 → ∀ c ∈ T, ∀ c' ∈ T,
    kind T c = some none → kind T c' = some none → c = c' := by
  decide +kernel

theorem kind_name : ∀ (T : Finset (Fin 4)) (c : Fin 4), c ∈ T → kind T c = some none →
    T = Finset.univ ∨ ((∃ a ∈ T, a < c) ∧ ∃ b ∈ T, c < b) ∨ (T = {2, 3} ∧ c = 2) ∨
      (T = {0, 1} ∧ c = 1) := by
  decide +kernel

/-- **Iterated cones at level four**, for an abstract choice of names `α` for the maps with values
in a palette of size four. -/
theorem colorGraph_four_join_top_colorable_of_names [Fintype V] (hG : ¬ G.Colorable 4) {X : Type*}
    [Fintype X] (hj : Fintype.card X + 4 ≤ j)
    (α : (V → Fin (4 + j)) → Finset (Fin (4 + j)) → X)
    (hα : ∀ f g S, S.card = 4 → (∀ v, f v ∈ S) → (∀ v, g v ∈ S) →
      (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → α f S = α g S →
      Finset.univ.image f = Finset.univ.image g ∧ (Finset.univ.image f).card ≤ 2)
    (hα' : ∀ f g S S' a b c d, S.card = 4 → S'.card = 4 → (∀ v, f v ∈ S) → (∀ v, g v ∈ S') →
      Finset.univ.image f = {a, b} → a < b → (∀ x ∈ S, x ≤ a ∨ x = b) →
      Finset.univ.image g = {c, d} → c < d → (∀ x ∈ S', d ≤ x ∨ x = c) → α f S ≠ α g S') :
    (colorGraph (4 + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (4 + j) := by
  classical
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty 4)
  obtain ⟨Ψ₀, hΨ₁, hΨ₂⟩ := hasSelector_three (fun h ↦ hG (h.mono (by norm_num))) (4 + j)
  let Ψ : (V → Fin (4 + j)) → Fin (4 + j) := fun f ↦ (Ψ₀ f).elim id Empty.elim
  have hΨ : ∀ f, Ψ₀ f = .inl (Ψ f) := by
    intro f
    rcases h : Ψ₀ f with c | c
    · simp [Ψ, h]
    · exact c.elim
  let im : (V → Fin (4 + j)) → Finset (Fin (4 + j)) := fun f ↦ Finset.univ.image f
  have him : ∀ f v, f v ∈ im f := fun f v ↦ Finset.mem_image_of_mem f (Finset.mem_univ v)
  have hsub : ∀ {f} {S : Finset (Fin (4 + j))}, (∀ v, f v ∈ S) → im f ⊆ S := by
    intro f S hf c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf v
  have hΨim : ∀ f, ∃ v, f v = Ψ f := fun f ↦ hΨ₁ f _ (hΨ f)
  have hΨmem : ∀ f, Ψ f ∈ im f := fun f ↦ by
    obtain ⟨v, hv⟩ := hΨim f
    exact hv ▸ him f v
  have hΨne : ∀ f g, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → (im f ∪ im g).card ≤ 3 → Ψ f ≠ Ψ g := by
    intro f g hfg hc he
    refine hΨ₂ f g _ (fun v ↦ Finset.mem_union_left _ (him f v))
      (fun v ↦ Finset.mem_union_right _ (him g v)) hc hfg ?_
    rw [hΨ, hΨ, he]
  -- the positions in a palette
  have hpos : ∀ S : Finset (Fin (4 + j)), ∃ e : Fin 4 → Fin (4 + j), S.card = 4 →
      StrictMono e ∧ ∀ c, c ∈ S ↔ ∃ i, e i = c := by
    intro S
    by_cases hS : S.card = 4
    · refine ⟨S.orderEmbOfFin hS, fun _ ↦ ⟨(S.orderEmbOfFin hS).strictMono, fun c ↦ ?_⟩⟩
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hS, Set.mem_range]
    · exact ⟨fun _ ↦ Fin.castAdd j 0, fun h ↦ absurd h hS⟩
  choose e he using hpos
  have hidx : ∀ (S : Finset (Fin (4 + j))) (c : Fin (4 + j)), ∃ i, S.card = 4 → c ∈ S →
      e S i = c := by
    intro S c
    by_cases h : S.card = 4 ∧ c ∈ S
    · obtain ⟨i, hi⟩ := ((he S h.1).2 c).1 h.2
      exact ⟨i, fun _ _ ↦ hi⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose idx hidx using hidx
  let pos : Finset (Fin (4 + j)) → Finset (Fin (4 + j)) → Finset (Fin 4) := fun S A ↦
    Finset.univ.filter fun i ↦ e S i ∈ A
  have hmem : ∀ S A i, i ∈ pos S A ↔ e S i ∈ A := fun S A i ↦ by simp [pos]
  obtain ⟨E⟩ : Nonempty (X ⊕ Fin 4 ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  let K : (V → Fin (4 + j)) → Finset (Fin (4 + j)) → Option (Option (Fin 4)) := fun f S ↦
    kind (pos S (im f)) (idx S (Ψ f))
  let code : (V → Fin (4 + j)) → Finset (Fin (4 + j)) → Fin (4 + j) ⊕ Fin j := fun f S ↦
    (K f S).elim (.inl (Ψ f)) fun x ↦ .inr (E (x.elim (.inl (α f S)) .inr))
  refine colorGraph_join_top_colorable code (fun f S c hc ↦ ?_)
    fun f g S S' hS hS' hf hg hfg hcd ↦ ?_
  · rcases hK : K f S with - | x
    · simp only [code, hK, Option.elim_none] at hc
      exact (hΨim f).imp fun v hv ↦ hv.trans (Sum.inl_injective hc)
    · simp [code, hK] at hc
  have hfS := hsub fun v ↦ (hf v).1
  have hfS' := hsub fun v ↦ (hf v).2
  have hgS := hsub fun v ↦ (hg v).1
  have hgS' := hsub fun v ↦ (hg v).2
  -- images whose union has four elements determine the palette
  have hSS : ¬ (im f ∪ im g).card ≤ 3 → S = S' ∧ pos S (im f) ∪ pos S (im g) = Finset.univ := by
    intro h
    have h1 : im f ∪ im g = S :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hfS hgS) (by omega)
    have h2 : im f ∪ im g = S' :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hfS' hgS') (by omega)
    refine ⟨h1.symm.trans h2, Finset.eq_univ_of_forall fun i ↦ ?_⟩
    rw [Finset.mem_union, hmem, hmem, ← Finset.mem_union, h1]
    exact ((he S hS).2 _).2 ⟨i, rfl⟩
  have hc := hidx S (Ψ f) hS (hfS (hΨmem f))
  have hd := hidx S' (Ψ g) hS' (hgS' (hΨmem g))
  have hc' : idx S (Ψ f) ∈ pos S (im f) := (hmem _ _ _).2 (hc.symm ▸ hΨmem f)
  have hd' : idx S' (Ψ g) ∈ pos S' (im g) := (hmem _ _ _).2 (hd.symm ▸ hΨmem g)
  rcases hKf : K f S with - | - | i <;> rcases hKg : K g S' with - | - | i' <;>
    simp only [code, hKf, hKg, Option.elim_none, Option.elim_some, reduceCtorEq] at hcd
  · -- the codes are colours
    have hcd := Sum.inl_injective hcd
    obtain ⟨rfl, hun⟩ := hSS fun h ↦ hΨne f g hfg h hcd
    have h1 : idx S (Ψ g) = idx S (Ψ f) := by rw [hcd]
    refine kind_none _ _ _ hc' (h1 ▸ hd') hKf (h1 ▸ hKg) hun
  · -- the codes are names
    have hcd : α f S = α g S' := Sum.inl_injective (E.injective (Sum.inr_injective hcd))
    by_cases hSS' : S = S'
    · subst hSS'
      obtain ⟨h1, h2⟩ := hα f g S hS (fun v ↦ (hf v).1) (fun v ↦ (hg v).1) hfg hcd
      have h1 : im f = im g := h1
      have h2 : (im f).card ≤ 2 := h2
      refine hΨne f g hfg (by rw [← h1, Finset.union_self]; omega) ?_
      rw [← hc, ← hd]
      refine congrArg _ (kind_name_unique (pos S (im f)) ?_ _ hc' _ (h1 ▸ hd') hKf (h1 ▸ hKg))
      refine (Finset.card_le_card_of_injOn (e S) (fun i hi ↦ (hmem _ _ _).1 hi)
        (he S hS).1.injective.injOn).trans h2
    have h3 : (im f ∪ im g).card ≤ 3 := by
      by_contra h
      exact hSS' (hSS h).1
    have hne := hΨne f g hfg h3
    -- the shape of the image
    have shape : ∀ (f : V → Fin (4 + j)) (S : Finset (Fin (4 + j))), S.card = 4 → im f ⊆ S →
        (im f).card ≤ 3 → K f S = some none →
        (∃ a b, a < Ψ f ∧ Ψ f < b ∧ im f = {a, Ψ f, b}) ∨
        (∃ b, Ψ f < b ∧ im f = {Ψ f, b} ∧ ∀ x ∈ S, x ≤ Ψ f ∨ x = b) ∨
        (∃ a, a < Ψ f ∧ im f = {a, Ψ f} ∧ ∀ x ∈ S, Ψ f ≤ x ∨ x = a) := by
      intro f S hS hfS h3 hK
      obtain ⟨hmono, hran⟩ := he S hS
      have hc := hidx S (Ψ f) hS (hfS (hΨmem f))
      have htwo : ∀ i k, pos S (im f) = {i, k} → im f = {e S i, e S k} := by
        intro i k hik
        ext x
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          obtain ⟨l, rfl⟩ := (hran x).1 (hfS hx)
          have hl := (hmem S (im f) l).2 hx
          rw [hik, Finset.mem_insert, Finset.mem_singleton] at hl
          exact hl.imp (congrArg _) (congrArg _)
        · rintro (rfl | rfl) <;> exact (hmem S (im f) _).1 (by simp [hik])
      rcases kind_name _ _ ((hmem _ _ _).2 (hc.symm ▸ hΨmem f)) hK with
        h | ⟨⟨a, ha, hac⟩, b, hb, hcb⟩ | ⟨h, h2⟩ | ⟨h, h2⟩
      · have h4 := Finset.card_le_card_of_injOn (s := pos S (im f)) (t := im f) (e S)
          (fun i hi ↦ (hmem _ _ _).1 hi) hmono.injective.injOn
        rw [h, Finset.card_univ, Fintype.card_fin] at h4
        omega
      · have h4 := hmono hac
        have h5 := hmono hcb
        rw [hc] at h4 h5
        refine Or.inl ⟨e S a, e S b, h4, h5, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [(hmem _ _ _).1 ha, hΨmem f, (hmem _ _ _).1 hb]
        · rw [Finset.card_eq_three.2 ⟨_, _, _, h4.ne, (h4.trans h5).ne, h5.ne, rfl⟩]
          exact h3
      · rw [h2] at hc
        refine Or.inr (Or.inl ⟨e S 3, ?_, ?_, fun x hx ↦ ?_⟩)
        · rw [← hc]
          exact hmono (by decide)
        · rw [htwo _ _ h, hc]
        · obtain ⟨l, rfl⟩ := (hran x).1 hx
          rw [← hc]
          rcases (show l ≤ 2 ∨ l = 3 by omega) with h | rfl
          exacts [Or.inl (hmono.monotone h), Or.inr rfl]
      · rw [h2] at hc
        refine Or.inr (Or.inr ⟨e S 0, ?_, ?_, fun x hx ↦ ?_⟩)
        · rw [← hc]
          exact hmono (by decide)
        · rw [htwo _ _ h, hc]
        · obtain ⟨l, rfl⟩ := (hran x).1 hx
          rw [← hc]
          rcases (show 1 ≤ l ∨ l = 0 by omega) with h | rfl
          exacts [Or.inl (hmono.monotone h), Or.inr rfl]
    have hf3 := shape f S hS hfS ((Finset.card_le_card Finset.subset_union_left).trans h3) hKf
    have hg3 := shape g S' hS' hgS' ((Finset.card_le_card Finset.subset_union_right).trans h3) hKg
    -- three values of one map contain the values of the other one
    have hcover : ∀ {A B : Finset (Fin (4 + j))} {a b c : Fin (4 + j)}, (A ∪ B).card ≤ 3 → a < c →
        c < b → A = {a, c, b} → ∀ x ∈ B, x = a ∨ x = c ∨ x = b := by
      intro A B a b c h h1 h2 hA x hx
      have hA3 : A.card = 3 := by
        rw [hA]
        exact Finset.card_eq_three.2 ⟨_, _, _, h1.ne, (h1.trans h2).ne, h2.ne, rfl⟩
      have : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hx : x ∈ A := this ▸ Finset.mem_union_right _ hx
      simpa [hA] using hx
    have h3' : (im g ∪ im f).card ≤ 3 := by rwa [Finset.union_comm]
    generalize Ψ f = c at hf3 hne
    generalize Ψ g = d at hg3 hne
    rw [ne_eq, Fin.ext_iff] at hne
    rcases hf3 with ⟨a, b, h1, h2, h4⟩ | ⟨b, h1, h2, h4⟩ | ⟨a, h1, h2, h4⟩ <;>
      rcases hg3 with ⟨a', b', k1, k2, k4⟩ | ⟨b', k1, k2, k4⟩ | ⟨a', k1, k2, k4⟩
    · have hx := hcover h3 h1 h2 h4
      have x1 := hx a' (by simp [k4])
      have x2 := hx d (by simp [k4])
      have x3 := hx b' (by simp [k4])
      simp only [Fin.ext_iff, Fin.lt_def] at *
      omega
    · have hx := hcover h3 h1 h2 h4
      have x1 := hx d (by simp [k2])
      have x2 := hx b' (by simp [k2])
      have y1 := k4 a (hfS' (by simp [h4]))
      have y2 := k4 c (hfS' (by simp [h4]))
      have y3 := k4 b (hfS' (by simp [h4]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    · have hx := hcover h3 h1 h2 h4
      have x1 := hx d (by simp [k2])
      have x2 := hx a' (by simp [k2])
      have y1 := k4 a (hfS' (by simp [h4]))
      have y2 := k4 c (hfS' (by simp [h4]))
      have y3 := k4 b (hfS' (by simp [h4]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    · have hx := hcover h3' k1 k2 k4
      have x1 := hx c (by simp [h2])
      have x2 := hx b (by simp [h2])
      have y1 := h4 a' (hgS (by simp [k4]))
      have y2 := h4 d (hgS (by simp [k4]))
      have y3 := h4 b' (hgS (by simp [k4]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    · have x1 := h4 d (hgS (by simp [k2]))
      have x2 := h4 b' (hgS (by simp [k2]))
      have y1 := k4 c (hfS' (by simp [h2]))
      have y2 := k4 b (hfS' (by simp [h2]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    · exact hα' f g S S' _ _ _ _ hS hS' (fun v ↦ (hf v).1) (fun v ↦ (hg v).2) h2 h1 h4 k2 k1 k4 hcd
    · have hx := hcover h3' k1 k2 k4
      have x1 := hx c (by simp [h2])
      have x2 := hx a (by simp [h2])
      have y1 := h4 a' (hgS (by simp [k4]))
      have y2 := h4 d (hgS (by simp [k4]))
      have y3 := h4 b' (hgS (by simp [k4]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
    · exact hα' g f S' S _ _ _ _ hS' hS (fun v ↦ (hg v).2) (fun v ↦ (hf v).1) k2 k1 k4 h2 h1 h4
        hcd.symm
    · have x1 := h4 d (hgS (by simp [k2]))
      have x2 := h4 a' (hgS (by simp [k2]))
      have y1 := k4 c (hfS' (by simp [h2]))
      have y2 := k4 a (hfS' (by simp [h2]))
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
      omega
  · exact absurd (E.injective (Sum.inr_injective hcd)) (by simp)
  · exact absurd (E.injective (Sum.inr_injective hcd)) (by simp)
  · -- the codes are symbols, so both colours are smallest, or both are largest
    obtain rfl : i = i' := Sum.inr_injective (E.injective (Sum.inr_injective hcd))
    have h1 := kind_symbol_position _ _ _ hc' hKf
    have h2 := kind_symbol_position _ _ _ hd' hKg
    obtain ⟨k, hk⟩ := ((he S hS).2 _).1 (hgS (hΨmem g))
    obtain ⟨k', hk'⟩ := ((he S' hS').2 _).1 (hfS' (hΨmem f))
    have hcd : Ψ f = Ψ g := by
      rw [h1] at hc
      rw [h2] at hd
      split_ifs at hc hd with hi
      · refine le_antisymm ?_ ?_
        · rw [← hc, ← hk]
          exact (he S hS).1.monotone (Fin.zero_le k)
        · rw [← hd, ← hk']
          exact (he S' hS').1.monotone (Fin.zero_le k')
      · refine le_antisymm ?_ ?_
        · rw [← hd, ← hk']
          exact (he S' hS').1.monotone (Fin.le_last k')
        · rw [← hc, ← hk]
          exact (he S hS).1.monotone (Fin.le_last k)
    obtain ⟨rfl, hun⟩ := hSS fun h ↦ hΨne f g hfg h hcd
    exact kind_symbol_union _ _ _ _ _ hKf hKg hun

/-- **Iterated cones at level four.** If `G` is not `4`-colourable and `K_4 ^ G` is `q`-colourable,
then `K_{4 + j} ^ (G ∨ K_j)` is `(4 + j)`-colourable for all `j ≥ q + 5`. -/
theorem colorGraph_four_join_top_colorable [Finite V] (hG : ¬ G.Colorable 4)
    (hq : (colorGraph 4 G).Colorable q) (hj : q + 5 ≤ j) :
    (colorGraph (4 + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (4 + j) := by
  classical
  have := Fintype.ofFinite V
  have := isEmpty_hom_iff.2 hG
  obtain ⟨ψ⟩ := hq
  have hname : ∀ S : Finset (Fin (4 + j)), ∃ ν : Fin (4 + j) → Fin 4,
      S.card = 4 → Set.InjOn ν S := by
    intro S
    by_cases hS : S.card = 4
    · obtain ⟨e⟩ : Nonempty (S ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simp [hS])
      refine ⟨fun c ↦ if hc : c ∈ S then e ⟨c, hc⟩ else 0, fun _ c hc d hd hcd ↦ ?_⟩
      have hc' : c ∈ S := hc
      have hd' : d ∈ S := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (e.injective hcd)
    · exact ⟨0, fun h ↦ absurd h hS⟩
  choose ν hν using hname
  -- the image consists of the two smallest colours
  let Low : (V → Fin (4 + j)) → Finset (Fin (4 + j)) → Prop := fun f S ↦
    ∃ a b, Finset.univ.image f = {a, b} ∧ a < b ∧ ∀ x ∈ S, b ≤ x ∨ x = a
  have hmem : ∀ {f : V → Fin (4 + j)} {S : Finset (Fin (4 + j))} {a b}, (∀ v, f v ∈ S) →
      Finset.univ.image f = {a, b} → a ∈ S ∧ b ∈ S := by
    intro f S a b hf h
    have key : ∀ c ∈ Finset.univ.image f, c ∈ S := by
      intro c hc
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
      exact hf v
    exact ⟨key a (by simp [h]), key b (by simp [h])⟩
  refine colorGraph_four_join_top_colorable_of_names (X := Fin q ⊕ Unit) hG (by simpa using hj)
    (fun f S ↦ if Low f S then .inr () else .inl (ψ (ν S ∘ f))) ?_ ?_
  · intro f g S hS hf hg hfg he
    by_cases h1 : Low f S <;> by_cases h2 : Low g S <;>
      simp only [h1, h2, if_true, if_false, reduceCtorEq] at he
    · obtain ⟨a, b, h3, h4, h5⟩ := h1
      obtain ⟨c, d, k3, k4, k5⟩ := h2
      have x1 := h5 c (hmem hg k3).1
      have x2 := h5 d (hmem hg k3).2
      have y1 := k5 a (hmem hf h3).1
      have y2 := k5 b (hmem hf h3).2
      have h6 : a = c ∧ b = d := by
        simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
        omega
      exact ⟨by rw [h3, k3, h6.1, h6.2], h3 ▸ Finset.card_le_two⟩
    · refine absurd (Sum.inl_injective he) (ψ.valid (adj_iff_coproper.2 fun u v huv he' ↦ ?_))
      exact hfg huv (hν S hS (hf u) (hg v) he')
  · intro f g S S' a b c d hS hS' hf hg h1 h2 h3 k1 k2 k3 he
    have hlow : Low g S' := ⟨c, d, k1, k2, k3⟩
    have hnot : ¬ Low f S := by
      rintro ⟨a', b', l1, l2, l3⟩
      have hsub : S ⊆ {a, b} := by
        intro x hx
        have x1 := l3 a (hmem hf h1).1
        have x2 := l3 b (hmem hf h1).2
        have y1 := h3 a' (hmem hf l1).1
        have y2 := h3 b' (hmem hf l1).2
        have z1 := h3 x hx
        have z2 := l3 x hx
        rw [Finset.mem_insert, Finset.mem_singleton]
        have h7 : a = a' ∨ a = b' := by
          have : a ∈ ({a', b'} : Finset (Fin (4 + j))) := by rw [← l1, h1]; simp
          simpa using this
        have h8 : b = a' ∨ b = b' := by
          have : b ∈ ({a', b'} : Finset (Fin (4 + j))) := by rw [← l1, h1]; simp
          simpa using this
        simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
        omega
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    simp only [hlow, hnot, if_true, if_false, reduceCtorEq] at he

/-- **Iterated cones at level four, if `K_4 ^ G` is `4`-colourable.** Then `K_{4 + j} ^ (G ∨ K_j)`
is `(4 + j)`-colourable for all `j ≥ 8`. -/
theorem colorGraph_four_join_top_colorable_of_colorable [Finite V] (hG : ¬ G.Colorable 4)
    (hq : (colorGraph 4 G).Colorable 4) (hj : 8 ≤ j) :
    (colorGraph (4 + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (4 + j) := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty 4)
  choose Ξ hΞ hΞ' using fun (S : Finset (Fin (4 + j))) (hS : S.card = 4) ↦
    exists_normalised_palette (j := 0) hG hq hS
  have hval : ∀ f S (hS : S.card = 4), (∀ v, f v ∈ S) → ∃ c, Ξ S hS f = .inl c ∧
      c ∈ Finset.univ.image f := by
    intro f S hS hf
    rcases h : Ξ S hS f with c | i
    · obtain ⟨v, hv⟩ := hΞ S hS f c hf h
      exact ⟨c, rfl, Finset.mem_image.2 ⟨v, Finset.mem_univ v, hv⟩⟩
    · exact i.elim0
  -- the number of smaller colours in the palette
  let rk : Finset (Fin (4 + j)) → Fin (4 + j) → ℕ := fun S c ↦ (S.filter (· < c)).card
  have hrk : ∀ S : Finset (Fin (4 + j)), S.card = 4 → ∀ c ∈ S, rk S c < 4 := by
    intro S hS c hc
    rw [← hS]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦
      absurd (Finset.mem_filter.1 (h hc)).2 (lt_irrefl c)⟩
  have hrk' : ∀ S : Finset (Fin (4 + j)), ∀ c ∈ S, ∀ d, c < d → rk S c < rk S d := by
    intro S c hc d hcd
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hcd⟩
    · exact absurd (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hc, hcd⟩))).2 (lt_irrefl c)
  have hsub : ∀ {f : V → Fin (4 + j)} {S : Finset (Fin (4 + j))}, (∀ v, f v ∈ S) →
      ∀ c ∈ Finset.univ.image f, c ∈ S := by
    intro f S hf c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf v
  let α : (V → Fin (4 + j)) → Finset (Fin (4 + j)) → Fin 4 := fun f S ↦
    if h : ∃ c, (∃ hS, Ξ S hS f = .inl c) ∧ rk S c < 4 then ⟨rk S h.choose, h.choose_spec.2⟩ else 0
  have hαv : ∀ f S (hS : S.card = 4), (∀ v, f v ∈ S) → ∃ c, Ξ S hS f = .inl c ∧
      c ∈ Finset.univ.image f ∧ (α f S : ℕ) = rk S c := by
    intro f S hS hf
    obtain ⟨c, hc, hc'⟩ := hval f S hS hf
    have h : ∃ c, (∃ hS, Ξ S hS f = .inl c) ∧ rk S c < 4 :=
      ⟨c, ⟨hS, hc⟩, hrk S hS c (hsub hf c hc')⟩
    refine ⟨c, hc, hc', ?_⟩
    obtain ⟨_, h1⟩ := h.choose_spec.1
    have h2 : h.choose = c := Sum.inl_injective (h1.symm.trans hc)
    simp only [α, h, dite_true, h2]
  refine colorGraph_four_join_top_colorable_of_names hG (X := Fin 4) (by simpa using hj) α ?_ ?_
  · intro f g S hS hf hg hfg he
    obtain ⟨c, h1, h2, h3⟩ := hαv f S hS hf
    obtain ⟨d, k1, k2, k3⟩ := hαv g S hS hg
    have h4 : rk S c = rk S d := by rw [← h3, ← k3, he]
    refine absurd ?_ (hΞ' S hS f g hf hg hfg)
    rcases lt_trichotomy c d with h | h | h
    · exact absurd h4 (hrk' S c (hsub hf c h2) d h).ne
    · rw [h1, k1, h]
    · exact absurd h4 (hrk' S d (hsub hg d k2) c h).ne'
  · intro f g S S' a b a' b' hS hS' hf hg h1 h2 h3 k1 k2 k3 he
    obtain ⟨c, -, h5, h6⟩ := hαv f S hS hf
    obtain ⟨d, -, k5, k6⟩ := hαv g S' hS' hg
    have h7 : 2 ≤ rk S c := by
      have h8 : S \ {a, b} ⊆ S.filter (· < c) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        refine Finset.mem_filter.2 ⟨hx.1, ?_⟩
        have h9 := h3 x hx.1
        rw [h1, Finset.mem_insert, Finset.mem_singleton] at h5
        obtain ⟨-, hx1, hx2⟩ := hx
        simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
        omega
      have h9 := Finset.card_le_card h8
      have h10 := Finset.le_card_sdiff {a, b} S
      have h11 : ({a, b} : Finset (Fin (4 + j))).card ≤ 2 := Finset.card_le_two
      exact le_trans (by omega) h9
    have k7 : rk S' d ≤ 1 := by
      have h8 : S'.filter (· < d) ⊆ {a'} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_singleton]
        have h9 := k3 x hx.1
        have h10 := hx.2
        rw [k1, Finset.mem_insert, Finset.mem_singleton] at k5
        simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
        omega
      exact (Finset.card_le_card h8).trans (by simp)
    have h8 : (α f S : ℕ) = α g S' := congrArg Fin.val he
    omega

end GraphCity.ConeCode
