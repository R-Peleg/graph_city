/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.GallaiTree
import GraphCity.Products.CliqueRigidity

/-!
# List colourings of products and degree-sized lists

Let `S` be a connected vertex set of `G` with lists `|L x| ≥ deg_S x`, and let `H` be connected and
not `N`-colourable, where `|L x| ≤ N`. If `S × H` can be coloured from the lists (using `L x` on
`{x} × H`), then `S` can be coloured from the lists.

The proof uses the structure of the exceptional cases, `GallaiTree`: if a vertex `x` is removed from
a Gallai tree and the rest is coloured in the product with `H`, then the neighbours of `x` use all
colours of `L x`, in every layer.

## Main results

* `GallaiTree.exists_adj`
* `exists_listColoring_of_product`
-/

namespace GraphCity.ListColoring

open SimpleGraph Finset Categorical

set_option linter.style.openClassical false

open scoped Classical

variable {V W C : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V}
  {L : V → Finset C} {f : V → W → C} {N : ℕ} {x : V}

/-- A proper colouring of `S × H` where `(x, w)` gets a colour from `L x`. -/
def IsProductListColoring (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V)
    (L : V → Finset C) (f : V → W → C) : Prop :=
  (∀ x ∈ S, ∀ w, f x w ∈ L x) ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ w w', H.Adj w w' → f x w ≠ f y w'

theorem exists_adj_of_not_colorable (hH : H.Preconnected) (hN : ¬ H.Colorable N) (h0 : 0 < N)
    (w : W) : ∃ w', H.Adj w w' := by
  by_contra hne
  push Not at hne
  have hall : ∀ w', w' = w := by
    intro w'
    obtain ⟨p⟩ := hH w w'
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hne _)
  exact hN ⟨Coloring.mk (fun _ ↦ ⟨0, h0⟩) fun {a b} h ↦ by
    rw [hall a, hall b] at h
    exact absurd h H.irrefl⟩

/-- On a clique with as many vertices as colours, every colour occurs in every layer. -/
theorem exists_eq_of_isClique {R : Finset C} (hS : G.IsClique S) (hR : S.card = R.card)
    (hH : H.Preconnected) (hN : ¬ H.Colorable R.card)
    (hf : IsProductListColoring G H S (fun _ ↦ R) f) (w : W) {c : C} (hc : c ∈ R) :
    ∃ y ∈ S, f y w = c := by
  let e : R ≃ Fin R.card := R.equivFin
  let φ : S → W → Fin R.card := fun u w ↦ e ⟨f u w, hf.1 u u.2 w⟩
  have hφ : IsProper (G.induce (S : Set V)) H φ := fun u v huv w w' hw he ↦
    hf.2 u u.2 v v.2 huv w w' hw (congrArg Subtype.val (e.injective he))
  have hQ : (G.induce (S : Set V)).IsNClique R.card (Finset.univ : Finset S) := by
    refine ⟨fun u _ v _ huv ↦ hS u.2 v.2 fun h ↦ huv (Subtype.ext h), ?_⟩
    simp [hR]
  have hinj : Function.Injective (φ · w) := by
    by_contra hne
    refine hN (CliqueRigidity.colorable_of_not_injOn hφ hH hQ (w := w) fun h ↦ hne ?_)
    exact fun a b hab ↦ h (by simp) (by simp) hab
  have hbij : Function.Bijective (φ · w) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hR]⟩
  obtain ⟨y, hy⟩ := hbij.2 (e ⟨c, hc⟩)
  exact ⟨y, y.2, congrArg Subtype.val (e.injective hy)⟩

/-- With two colours, every layer is a proper colouring. -/
theorem ne_of_card_eq_two {R : Finset C} (hR : R.card = 2) (hH : H.Preconnected)
    (hN : ¬ H.Colorable 2) (hf : IsProductListColoring G H S (fun _ ↦ R) f) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) (w : W) : f u w ≠ f v w := by
  intro he
  have two : ∀ a ∈ R, ∀ b ∈ R, ∀ d ∈ R, a ≠ d → b ≠ d → a = b := by
    intro a ha b hb d hd had hbd
    by_contra hab
    have := Finset.card_le_card (show ({a, b, d} : Finset C) ⊆ R by
      simp [Finset.insert_subset_iff, ha, hb, hd])
    rw [Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩] at this
    omega
  have hstep : ∀ {w w'}, H.Adj w w' → f u w = f v w → f u w' = f v w' := by
    intro w w' hw h
    refine two _ (hf.1 u hu w') _ (hf.1 v hv w') (f u w) (hf.1 u hu w) ?_ ?_
    · rw [h]
      exact hf.2 u hu v hv huv w' w hw.symm
    · exact (hf.2 u hu v hv huv w w' hw).symm
  have hall : ∀ w', f u w' = f v w' := by
    intro w'
    obtain ⟨p⟩ := hH w w'
    induction p with
    | nil => exact he
    | cons h _ ih => exact ih (hstep h he)
  have c : H.Coloring R := Coloring.mk (fun w ↦ ⟨f u w, hf.1 u hu w⟩) fun {w w'} hw h ↦ by
    have h' : f u w = f u w' := congrArg Subtype.val h
    rw [hall w'] at h'
    exact hf.2 u hu v hv huv w w' hw h'
  have := c.colorable
  rw [Fintype.card_coe, hR] at this
  exact hN this

/-- Remove a vertex `x` from a Gallai tree and colour the rest in the product with `H`. Then in
every layer the neighbours of `x` use all colours of `L x`. -/
theorem GallaiTree.exists_adj (h : GallaiTree G S L) (hH : H.Preconnected)
    (hN : ¬ H.Colorable N) (hL : ∀ x ∈ S, (L x).card ≤ N) (hx : x ∈ S)
    (hf : IsProductListColoring G H (S.erase x) L f) (w : W) {c : C} (hc : c ∈ L x) :
    ∃ y ∈ S.erase x, G.Adj x y ∧ f y w = c := by
  induction h generalizing x c w with
  | @clique S L R hS hR hLR =>
    have hf' : IsProductListColoring G H (S.erase x) (fun _ ↦ R) f :=
      ⟨fun y hy w ↦ hLR y (Finset.mem_of_mem_erase hy) ▸ hf.1 y hy w, hf.2⟩
    have hRN : R.card ≤ N := hLR x hx ▸ hL x hx
    obtain ⟨y, hy, hyc⟩ := exists_eq_of_isClique (hS.subset (by simp)) (by
      rw [Finset.card_erase_of_mem hx]; omega) hH (fun h ↦ hN (h.mono hRN)) hf' w
      (hLR x hx ▸ hc)
    exact ⟨y, hy, hS hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm, hyc⟩
  | @cycle S L R hR hLR _ hcol =>
    have hf' : IsProductListColoring G H (S.erase x) (fun _ ↦ R) f :=
      ⟨fun y hy w ↦ hLR y (Finset.mem_of_mem_erase hy) ▸ hf.1 y hy w, hf.2⟩
    have hRN : 2 ≤ N := by rw [← hR, ← hLR x hx]; exact hL x hx
    have hH2 : ¬ H.Colorable 2 := fun h ↦ hN (h.mono hRN)
    by_contra hne
    push Not at hne
    refine hcol ⟨fun y ↦ if y = x then c else f y w, fun y hy ↦ ?_, fun y hy z hz hyz ↦ ?_⟩
    · by_cases hyx : y = x
      · simpa only [hyx, if_true] using hLR x hx ▸ hc
      · simpa only [hyx, if_false] using hf'.1 y (Finset.mem_erase.2 ⟨hyx, hy⟩) w
    · by_cases hyx : y = x
      · have hzx : z ≠ x := hyx ▸ hyz.ne'
        simp only [hyx, hzx, if_true, if_false]
        exact (hne z (Finset.mem_erase.2 ⟨hzx, hz⟩) (hyx ▸ hyz)).symm
      by_cases hzx : z = x
      · simp only [hyx, hzx, if_true, if_false]
        exact hne y (Finset.mem_erase.2 ⟨hyx, hy⟩) (hzx ▸ hyz.symm)
      · simp only [hyx, hzx, if_false]
        exact ne_of_card_eq_two hR hH hH2 hf' (Finset.mem_erase.2 ⟨hyx, hy⟩)
          (Finset.mem_erase.2 ⟨hzx, hz⟩) hyz w
  | @glue S₁ S₂ L₁ L₂ L z h₁ h₂ hz₁ hz₂ hS _ hL₁ hL₂ hLz hdisj ih₁ ih₂ =>
    -- one half of the argument, for either side
    have key : ∀ (T₁ T₂ : Finset V) (M₁ M₂ : V → Finset C),
        (∀ {x : V} (w : W) {c : C}, (∀ x ∈ T₁, (M₁ x).card ≤ N) → x ∈ T₁ →
          IsProductListColoring G H (T₁.erase x) M₁ f → c ∈ M₁ x →
          ∃ y ∈ T₁.erase x, G.Adj x y ∧ f y w = c) →
        (∀ {x : V} (w : W) {c : C}, (∀ x ∈ T₂, (M₂ x).card ≤ N) → x ∈ T₂ →
          IsProductListColoring G H (T₂.erase x) M₂ f → c ∈ M₂ x →
          ∃ y ∈ T₂.erase x, G.Adj x y ∧ f y w = c) →
        z ∈ T₁ → z ∈ T₂ → (∀ x ∈ T₁, x ∈ T₂ → x = z) → T₁ ⊆ S₁ ∪ S₂ → T₂ ⊆ S₁ ∪ S₂ →
        (∀ x ∈ T₁, x ≠ z → L x = M₁ x) → (∀ x ∈ T₂, x ≠ z → L x = M₂ x) →
        L z = M₁ z ∪ M₂ z → x ∈ T₁ → x ≠ z → ∃ y ∈ (S₁ ∪ S₂).erase x, G.Adj x y ∧ f y w = c := by
      intro T₁ T₂ M₁ M₂ i₁ i₂ hz₁ hz₂ hT hT₁ hT₂ hM₁ hM₂ hMz hx₁ hxz
      have hsub₂ : T₂.erase z ⊆ (S₁ ∪ S₂).erase x := fun y hy ↦ by
        obtain ⟨hyz, hy⟩ := Finset.mem_erase.1 hy
        exact Finset.mem_erase.2 ⟨fun h ↦ hyz (hT y (h ▸ hx₁) hy), hT₂ hy⟩
      have hzx : z ∈ (S₁ ∪ S₂).erase x := Finset.mem_erase.2 ⟨hxz.symm, hT₁ hz₁⟩
      have hcardz : (M₁ z ∪ M₂ z).card ≤ N := hMz ▸ hL z (hT₁ hz₁)
      have hc₁ : ∀ x ∈ T₁, (M₁ x).card ≤ N := by
        intro y hy
        by_cases hyz : y = z
        · subst hyz
          exact (Finset.card_le_card Finset.subset_union_left).trans hcardz
        · exact hM₁ y hy hyz ▸ hL y (hT₁ hy)
      have hc₂ : ∀ x ∈ T₂, (M₂ x).card ≤ N := by
        intro y hy
        by_cases hyz : y = z
        · subst hyz
          exact (Finset.card_le_card Finset.subset_union_right).trans hcardz
        · exact hM₂ y hy hyz ▸ hL y (hT₂ hy)
      have hN0 : 0 < N :=
        (Finset.card_pos.2 ⟨_, hf.1 z hzx w⟩).trans_le (hL z (hT₁ hz₁))
      have hcov : ∀ w, ∀ c ∈ M₂ z, ∃ y ∈ T₂.erase z, G.Adj z y ∧ f y w = c := fun w c hc ↦
        i₂ w hc₂ hz₂ ⟨fun y hy w ↦ by
          rw [← hM₂ y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
          exact hf.1 y (hsub₂ hy) w, fun y hy y' hy' ↦ hf.2 y (hsub₂ hy) y' (hsub₂ hy')⟩ hc
      -- hence the colours at `z` lie in `M₁ z`
      have hfz : ∀ w, f z w ∈ M₁ z := by
        intro w
        have h1 := hf.1 z hzx w
        rw [hMz] at h1
        refine (Finset.mem_union.1 h1).resolve_right fun h2 ↦ ?_
        obtain ⟨w', hw'⟩ := exists_adj_of_not_colorable hH hN hN0 w
        obtain ⟨y, hy, hzy, hyc⟩ := hcov w' _ h2
        exact hf.2 z hzx y (hsub₂ hy) hzy w w' hw' hyc.symm
      have hsub₁ : T₁.erase x ⊆ (S₁ ∪ S₂).erase x := Finset.erase_subset_erase _ hT₁
      obtain ⟨y, hy, hxy, hyc⟩ := i₁ w hc₁ hx₁ ⟨fun y hy w ↦ by
          by_cases hyz : y = z
          · exact hyz ▸ hfz w
          · rw [← hM₁ y (Finset.mem_of_mem_erase hy) hyz]
            exact hf.1 y (hsub₁ hy) w,
        fun y hy y' hy' ↦ hf.2 y (hsub₁ hy) y' (hsub₁ hy')⟩ (hM₁ x hx₁ hxz ▸ hc)
      exact ⟨y, hsub₁ hy, hxy, hyc⟩
    by_cases hxz : x = z
    · subst hxz
      rw [hLz] at hc
      have hcard : (L₁ x ∪ L₂ x).card ≤ N := hLz ▸ hL x hx
      have aux : ∀ (T : Finset V) (M : V → Finset C), T ⊆ S₁ ∪ S₂ →
          (∀ y ∈ T, y ≠ x → L y = M y) → (M x).card ≤ N →
          (∀ y ∈ T, (M y).card ≤ N) ∧ IsProductListColoring G H (T.erase x) M f := by
        intro T M hT hM hMx
        refine ⟨fun y hy ↦ ?_, fun y hy w ↦ ?_, fun y hy y' hy' ↦
          hf.2 y (Finset.erase_subset_erase _ hT hy) y' (Finset.erase_subset_erase _ hT hy')⟩
        · by_cases hyx : y = x
          · exact hyx ▸ hMx
          · exact hM y hy hyx ▸ hL y (hT hy)
        · rw [← hM y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
          exact hf.1 y (Finset.erase_subset_erase _ hT hy) w
      rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨a1, a2⟩ := aux S₁ L₁ Finset.subset_union_left hL₁
          ((Finset.card_le_card Finset.subset_union_left).trans hcard)
        obtain ⟨y, hy, h⟩ := ih₁ a1 hz₁ a2 w hc
        exact ⟨y, Finset.erase_subset_erase _ Finset.subset_union_left hy, h⟩
      · obtain ⟨a1, a2⟩ := aux S₂ L₂ Finset.subset_union_right hL₂
          ((Finset.card_le_card Finset.subset_union_right).trans hcard)
        obtain ⟨y, hy, h⟩ := ih₂ a1 hz₂ a2 w hc
        exact ⟨y, Finset.erase_subset_erase _ Finset.subset_union_right hy, h⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact key S₁ S₂ L₁ L₂ (fun w _ a b d e ↦ ih₁ a b d w e) (fun w _ a b d e ↦ ih₂ a b d w e)
        hz₁ hz₂ hS Finset.subset_union_left Finset.subset_union_right hL₁ hL₂ hLz hx hxz
    · exact key S₂ S₁ L₂ L₁ (fun w _ a b d e ↦ ih₂ a b d w e) (fun w _ a b d e ↦ ih₁ a b d w e)
        hz₂ hz₁ (fun y h h' ↦ hS y h' h) Finset.subset_union_right Finset.subset_union_left
        hL₂ hL₁ (hLz.trans (Finset.union_comm _ _)) hx hxz

/-- **List colourings from products.** If `S` is connected with lists at least as large as the
degrees, and `S × H` is coloured from the lists, where `H` is connected and not colourable with the
size of any list, then `S` can be coloured from the lists. -/
theorem exists_listColoring_of_product (hS : Conn G S)
    (hdeg : ∀ x ∈ S, (nb G S x).card ≤ (L x).card) (hL : ∀ x ∈ S, (L x).card ≤ N)
    (hH : H.Preconnected) (hN : ¬ H.Colorable N) (hf : IsProductListColoring G H S L f) :
    ∃ c, IsListColoring G S L c := by
  by_contra hne
  have hT := gallaiTree_of_not_colorable hS hdeg hne
  obtain ⟨x, hx⟩ := hS.1
  obtain ⟨w⟩ : Nonempty W := by
    by_contra hW
    rw [not_nonempty_iff] at hW
    exact hN (.of_isEmpty N)
  have hN0 : 0 < N := (Finset.card_pos.2 ⟨_, hf.1 x hx w⟩).trans_le (hL x hx)
  obtain ⟨w', hw⟩ := exists_adj_of_not_colorable hH hN hN0 w
  obtain ⟨y, hy, hxy, hyc⟩ := hT.exists_adj hH hN hL hx (f := f)
    ⟨fun y hy ↦ hf.1 y (Finset.mem_of_mem_erase hy), fun y hy z hz ↦
      hf.2 y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)⟩ w' (hf.1 x hx w)
  exact hf.2 x hx y (Finset.mem_of_mem_erase hy) hxy w w' hw hyc.symm

end GraphCity.ListColoring
