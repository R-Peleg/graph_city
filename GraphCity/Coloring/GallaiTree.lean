/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Brooks

/-!
# Colouring from lists as large as the degrees

Let `S` be a connected finite set of vertices of `G`, where each `x ∈ S` has a list `L x` of at
least `deg_S x` colours. We prove the theorem of Borodin and of Erdős, Rubin and Taylor: if `S` has
no proper colouring from the lists, then `(S, L)` is a `GallaiTree`. That is, it is built by gluing
at single vertices, with disjoint unions of lists, from the following two kinds of blocks, in which
all lists are equal:

* cliques of size `r + 1` with `r` colours;
* `2`-regular sets with `2` colours which are not `2`-colourable, i.e. odd cycles.

## Main result

* `gallaiTree_of_not_colorable`

## References

* O. V. Borodin, *Criterion of chromaticity of a degree prescription*, IV All-Union Conf. on
  Theoretical Cybernetics (1977) 127–128.
* P. Erdős, A. L. Rubin, H. Taylor, *Choosability in graphs*, Congr. Numer. 26 (1980) 125–157.
-/

namespace GraphCity.ListColoring

open SimpleGraph Finset

set_option linter.style.openClassical false

open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} {S T A B : Finset V} {L : V → Finset C} {x y z : V}

/-- Sets with list assignments obtained from cliques and odd cycles by gluing at vertices. -/
inductive GallaiTree (G : SimpleGraph V) : Finset V → (V → Finset C) → Prop
  /-- A clique of size `|R| + 1`, all lists being `R`. -/
  | clique {S : Finset V} {L : V → Finset C} (R : Finset C) (hS : G.IsClique S)
      (hR : R.card + 1 = S.card) (hL : ∀ x ∈ S, L x = R) : GallaiTree G S L
  /-- A `2`-regular set which cannot be coloured with the two colours in `R`. -/
  | cycle {S : Finset V} {L : V → Finset C} (R : Finset C) (hR : R.card = 2)
      (hL : ∀ x ∈ S, L x = R) (hdeg : ∀ x ∈ S, (nb G S x).card = 2)
      (hcol : ¬ ∃ c, IsListColoring G S (fun _ ↦ R) c) : GallaiTree G S L
  /-- Two such sets with a common vertex `z`, where the lists at `z` are disjoint. -/
  | glue {S₁ S₂ : Finset V} {L₁ L₂ L : V → Finset C} (z : V) (h₁ : GallaiTree G S₁ L₁)
      (h₂ : GallaiTree G S₂ L₂) (hz₁ : z ∈ S₁) (hz₂ : z ∈ S₂)
      (hS : ∀ x ∈ S₁, x ∈ S₂ → x = z)
      (hadj : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = z ∨ y = z)
      (hL₁ : ∀ x ∈ S₁, x ≠ z → L x = L₁ x) (hL₂ : ∀ x ∈ S₂, x ≠ z → L x = L₂ x)
      (hL : L z = L₁ z ∪ L₂ z) (hdisj : Disjoint (L₁ z) (L₂ z)) : GallaiTree G (S₁ ∪ S₂) L

/-- If a connected set cannot be coloured from lists at least as large as the degrees, the lists are
exactly as large as the degrees. -/
theorem card_list_eq (hS : Conn G S) (hL : ∀ x ∈ S, (nb G S x).card ≤ (L x).card)
    (h : ¬ ∃ c, IsListColoring G S L c) (hx : x ∈ S) : (nb G S x).card = (L x).card :=
  (hL x hx).antisymm (not_lt.1 fun hlt ↦ h (exists_coloring_of_lt hS hL hx hlt))

/-- If `x` is not a cut vertex, its list is contained in the lists of its neighbours. -/
theorem list_subset_of_adj (hL : ∀ x ∈ S, (nb G S x).card ≤ (L x).card)
    (h : ¬ ∃ c, IsListColoring G S L c) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y)
    (hSx : Conn G (S.erase x)) : L x ⊆ L y := by
  intro d hd
  by_contra hdy
  let L' : V → Finset C := fun w ↦ if G.Adj x w then (L w).erase d else L w
  have hyS : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.ne', hy⟩
  have hdeg : ∀ w ∈ S.erase x, G.Adj x w → (nb G (S.erase x) w).card < (nb G S w).card := by
    intro w hw hxw
    refine Finset.card_lt_card ⟨nb_mono (Finset.erase_subset _ _), fun hsub ↦ ?_⟩
    exact (Finset.mem_erase.1 (mem_nb.1 (hsub (mem_nb.2 ⟨hx, hxw.symm⟩))).1).1 rfl
  obtain ⟨c, hc1, hc2⟩ : ∃ c, IsListColoring G (S.erase x) L' c := by
    refine exists_coloring_of_lt hSx (fun w hw ↦ ?_) hyS ?_
    · have h1 := hL w (Finset.mem_of_mem_erase hw)
      by_cases hxw : G.Adj x w
      · have h2 := hdeg w hw hxw
        have h3 := Finset.pred_card_le_card_erase (s := L w) (a := d)
        simp only [L', hxw, if_true]
        omega
      · simp only [L', hxw, if_false]
        exact (Finset.card_le_card (nb_mono (Finset.erase_subset _ _))).trans h1
    · simp only [L', hxy, if_true, Finset.erase_eq_of_notMem hdy]
      exact (hdeg y hyS hxy).trans_le (hL y hy)
  refine h ⟨Function.update c x d, fun w hw ↦ ?_, fun u hu w hw huw ↦ ?_⟩
  · by_cases hwx : w = x
    · subst hwx; simpa using hd
    · have := hc1 w (Finset.mem_erase.2 ⟨hwx, hw⟩)
      rw [Function.update_of_ne hwx]
      simp only [L'] at this
      split_ifs at this
      · exact Finset.mem_of_mem_erase this
      · exact this
  · have key : ∀ w ∈ S, w ≠ x → G.Adj x w → c w ≠ d := by
      intro w hw hwx hxw
      have := hc1 w (Finset.mem_erase.2 ⟨hwx, hw⟩)
      simp only [L', hxw, if_true] at this
      exact Finset.ne_of_mem_erase this
    by_cases hux : u = x
    · subst hux
      rw [Function.update_self, Function.update_of_ne huw.ne']
      exact (key w hw huw.ne' huw).symm
    by_cases hwx : w = x
    · subst hwx
      rw [Function.update_self, Function.update_of_ne hux]
      exact key u hu hux huw.symm
    · rw [Function.update_of_ne hux, Function.update_of_ne hwx]
      exact hc2 u (Finset.mem_erase.2 ⟨hux, hu⟩) w (Finset.mem_erase.2 ⟨hwx, hw⟩) huw

/-- The case without cut vertices: all lists are equal, and Brooks' theorem applies. -/
theorem gallaiTree_of_no_cut (hS : Conn G S) (hL : ∀ x ∈ S, (nb G S x).card ≤ (L x).card)
    (h : ¬ ∃ c, IsListColoring G S L c) (hcut : ∀ x ∈ S, S.erase x = ∅ ∨ Conn G (S.erase x)) :
    GallaiTree G S L := by
  obtain ⟨x₀, hx₀⟩ := hS.1
  have hsub : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → L x ⊆ L y := fun x hx y hy hxy ↦
    list_subset_of_adj hL h hx hy hxy ((hcut x hx).resolve_left fun he ↦ by
      have : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.ne', hy⟩
      simp [he] at this)
  have hall : ∀ x ∈ S, L x = L x₀ := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx, hxne⟩ := hne
    obtain ⟨a, ha, b, hb, hbA, hab⟩ := hS.2 (S.filter fun x ↦ L x = L x₀)
      (Finset.filter_subset _ _) ⟨x₀, by simp [hx₀]⟩ fun he ↦ by
        rw [← he] at hx
        exact hxne (Finset.mem_filter.1 hx).2
    obtain ⟨haS, ha⟩ := Finset.mem_filter.1 ha
    refine hbA (Finset.mem_filter.2 ⟨hb, ?_⟩)
    rw [← ha]
    exact (hsub b hb a haS hab.symm).antisymm (hsub a haS b hb hab)
  have hdeg : ∀ x ∈ S, (nb G S x).card = (L x₀).card := fun x hx ↦ by
    rw [card_list_eq hS hL h hx, hall x hx]
  have hcol : ¬ ∃ c, IsListColoring G S (fun _ ↦ L x₀) c := by
    rintro ⟨c, hc1, hc2⟩
    exact h ⟨c, fun x hx ↦ by rw [hall x hx]; exact hc1 x hx, hc2⟩
  by_cases hcl : G.IsClique S
  · refine .clique (L x₀) hcl ?_ hall
    have : nb G S x₀ = S.erase x₀ := by
      ext y
      rw [mem_nb, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.2.ne', h.1⟩, fun h ↦ ⟨h.2, hcl hx₀ h.2 h.1.symm⟩⟩
    rw [← hdeg x₀ hx₀, this, Finset.card_erase_add_one hx₀]
  · have h2 : 2 ≤ (L x₀).card := by
      obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had, -⟩ := hS.exists_path hcl
      rw [← hdeg b hb, ← Finset.card_pair had]
      refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact mem_nb.2 ⟨ha, hab.symm⟩
      · rw [Finset.mem_singleton.1 hy]
        exact mem_nb.2 ⟨hd, hbd⟩
    have h3 : (L x₀).card = 2 := by
      by_contra hne
      exact hcol (exists_coloring_of_regular hS (by omega) hdeg hcl)
    exact .cycle (L x₀) h3 hall (fun x hx ↦ (hdeg x hx).trans h3) hcol

/-- One side of a cut vertex is connected. -/
theorem Conn.side (hS : Conn G S) (hAS : A ⊆ S) (hz : z ∈ S) (hzA : z ∉ A)
    (h : ∀ a ∈ A, ∀ b ∈ S, b ∉ A → G.Adj a b → b = z) : Conn G (insert z A) := by
  refine ⟨Finset.insert_nonempty _ _, fun X hX hne hXne ↦ ?_⟩
  by_cases hzX : z ∈ X
  · -- use the complement of `X`
    have hYA : insert z A \ X ⊆ A := by
      intro y hy
      obtain ⟨hy, hyX⟩ := Finset.mem_sdiff.1 hy
      exact (Finset.mem_insert.1 hy).resolve_left fun he ↦ hyX (he ▸ hzX)
    have hYne : (insert z A \ X).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun h ↦ hXne (hX.antisymm h)
    obtain ⟨a, ha, b, hb, hbY, hab⟩ := hS.2 _ (hYA.trans hAS) hYne fun he ↦
      hzA (hYA (he ▸ hz))
    have hbX : b ∈ X := by
      by_contra hbX
      by_cases hbA : b ∈ A
      · exact hbY (Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hbA, hbX⟩)
      · exact hbX (h a (hYA ha) b hb hbA hab ▸ hzX)
    obtain ⟨ha, haX⟩ := Finset.mem_sdiff.1 ha
    exact ⟨b, hbX, a, ha, haX, hab.symm⟩
  · have hXA : X ⊆ A := fun y hy ↦
      (Finset.mem_insert.1 (hX hy)).resolve_left fun he ↦ hzX (he ▸ hy)
    obtain ⟨a, ha, b, hb, hbX, hab⟩ := hS.2 X (hXA.trans hAS) hne fun he ↦ hzX (he ▸ hz)
    refine ⟨a, ha, b, ?_, hbX, hab⟩
    by_cases hbA : b ∈ A
    · exact Finset.mem_insert_of_mem hbA
    · exact Finset.mem_insert.2 (Or.inl (h a (hXA ha) b hb hbA hab))

/-- **Borodin; Erdős–Rubin–Taylor.** If a connected set `S` cannot be coloured from lists with
`|L x| ≥ deg_S x`, then `(S, L)` is a Gallai tree. -/
theorem gallaiTree_of_not_colorable (hS : Conn G S)
    (hL : ∀ x ∈ S, (nb G S x).card ≤ (L x).card) (h : ¬ ∃ c, IsListColoring G S L c) :
    GallaiTree G S L := by
  induction hn : S.card using Nat.strong_induction_on generalizing S L with
  | _ n ih =>
  by_cases hcut : ∀ x ∈ S, S.erase x = ∅ ∨ Conn G (S.erase x)
  · exact gallaiTree_of_no_cut hS hL h hcut
  push Not at hcut
  obtain ⟨z, hz, hne, hcon⟩ := hcut
  -- split `S \ {z}` into `A` and `B`
  obtain ⟨A, hA, hAne, hAne', hAB⟩ : ∃ A ⊆ S.erase z, A.Nonempty ∧ A ≠ S.erase z ∧
      ∀ a ∈ A, ∀ b ∈ S.erase z, b ∉ A → ¬ G.Adj a b := by
    by_contra hno
    push Not at hno
    exact hcon ⟨Finset.nonempty_iff_ne_empty.2 (by first | exact hne | exact hne.ne_empty),
      fun A h1 h2 h3 ↦ by
        obtain ⟨a, ha, b, hb, hbA, hab⟩ := hno A h1 h2 h3
        exact ⟨a, ha, b, hb, hbA, hab⟩⟩
  let B := S.erase z \ A
  have hzA : z ∉ A := fun h ↦ (Finset.mem_erase.1 (hA h)).1 rfl
  have hzB : z ∉ B := fun h ↦ (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
  have hAS : A ⊆ S := hA.trans (Finset.erase_subset _ _)
  have hBS : B ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have hBne : B.Nonempty := Finset.sdiff_nonempty.2 fun h ↦ hAne' (hA.antisymm h)
  have hABd : ∀ a ∈ A, a ∉ B := fun a ha h ↦ (Finset.mem_sdiff.1 h).2 ha
  have hABadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ↦
    hAB a ha b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2
  have hmem : ∀ x ∈ S, x = z ∨ x ∈ A ∨ x ∈ B := by
    intro x hx
    by_cases h1 : x = z
    · exact Or.inl h1
    by_cases h2 : x ∈ A
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨h1, hx⟩, h2⟩))
  have hSun : insert z A ∪ insert z B = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | h) | (rfl | h))
      exacts [hz, hAS h, hz, hBS h]
    · intro hx
      rcases hmem x hx with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]
  have hconnA : Conn G (insert z A) := hS.side hAS hz hzA fun a ha b hb hbA hab ↦ by
    rcases hmem b hb with h | h | h
    exacts [h, absurd h hbA, absurd hab (hABadj a ha b h)]
  have hconnB : Conn G (insert z B) := hS.side hBS hz hzB fun b hb a ha haB hab ↦ by
    rcases hmem a ha with h | h | h
    exacts [h, absurd hab.symm (hABadj a h b hb), absurd h haB]
  -- the colours at `z` which do not extend to `X`
  let bad : Finset V → Finset C := fun X ↦
    (L z).filter fun d ↦ ¬ ∃ c, IsListColoring G (insert z X) L c ∧ c z = d
  let LX : Finset V → V → Finset C := fun X ↦ Function.update L z (bad X)
  have hLXz : ∀ X, LX X z = bad X := fun X ↦ by simp [LX]
  have hLX : ∀ X x, x ≠ z → LX X x = L x := fun X x hx ↦ by simp [LX, hx]
  have huncol : ∀ X, ¬ ∃ c, IsListColoring G (insert z X) (LX X) c := by
    rintro X ⟨c, hc1, hc2⟩
    have h1 := hc1 z (Finset.mem_insert_self _ _)
    rw [hLXz] at h1
    refine (Finset.mem_filter.1 h1).2 ⟨c, ⟨fun x hx ↦ ?_, hc2⟩, rfl⟩
    by_cases hxz : x = z
    · subst hxz
      exact (Finset.mem_filter.1 h1).1
    · rw [← hLX X x hxz]
      exact hc1 x hx
  have hdegle : ∀ X, X ⊆ S → z ∉ X → ∀ x ∈ insert z X, x ≠ z →
      (nb G (insert z X) x).card ≤ (LX X x).card := by
    intro X hX _ x hx hxz
    rw [hLX X x hxz]
    exact (Finset.card_le_card (nb_mono (Finset.insert_subset hz hX))).trans
      (hL x (Finset.insert_subset hz hX hx))
  have hbadle : ∀ X, X ⊆ S → z ∉ X → Conn G (insert z X) →
      (bad X).card ≤ (nb G (insert z X) z).card := by
    intro X hX hzX hconn
    by_contra hlt
    rw [not_le] at hlt
    refine huncol X (exists_coloring_of_lt hconn (fun x hx ↦ ?_) (Finset.mem_insert_self _ _)
      (by rw [hLXz]; exact hlt))
    by_cases hxz : x = z
    · subst hxz
      rw [hLXz]
      exact hlt.le
    · exact hdegle X hX hzX x hx hxz
  have hcover : L z ⊆ bad A ∪ bad B := by
    intro d hd
    by_contra hne
    simp only [Finset.mem_union, bad, Finset.mem_filter, hd, true_and, not_or, not_not] at hne
    obtain ⟨⟨c, ⟨hc1, hc2⟩, hcz⟩, c', ⟨hc1', hc2'⟩, hcz'⟩ := hne
    have hB' : ∀ x ∈ S, x ∉ insert z A → x ∈ insert z B := by
      intro x hx hxA
      rw [← hSun] at hx
      exact (Finset.mem_union.1 hx).resolve_left hxA
    have e : ∀ x ∈ insert z B, (if x ∈ insert z A then c x else c' x) = c' x := by
      intro x hx
      split_ifs with hxA
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [hcz, hcz']
        · rcases Finset.mem_insert.1 hxA with rfl | hxA
          · exact absurd hx hzB
          · exact absurd hx (hABd x hxA)
      · rfl
    refine h ⟨fun x ↦ if x ∈ insert z A then c x else c' x, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · by_cases hxA : x ∈ insert z A
      · simpa only [hxA, if_true] using hc1 x hxA
      · simpa only [hxA, if_false] using hc1' x (hB' x hx hxA)
    · by_cases hxA : x ∈ insert z A
      · by_cases hyA : y ∈ insert z A
        · simpa only [hxA, hyA, if_true] using hc2 x hxA y hyA hxy
        · have hyB := hB' y hy hyA
          have hxB : x ∈ insert z B := by
            rcases Finset.mem_insert.1 hxA with rfl | hxA'
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.1 hyB with rfl | hyB
              · exact absurd (Finset.mem_insert_self _ _) hyA
              · exact absurd hxy (hABadj x hxA' y hyB)
          simp only [e x hxB, e y hyB]
          exact hc2' x hxB y hyB hxy
      · have hxB := hB' x hx hxA
        have hyB : y ∈ insert z B := by
          by_cases hyA : y ∈ insert z A
          · rcases Finset.mem_insert.1 hyA with rfl | hyA'
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.1 hxB with rfl | hxB
              · exact absurd (Finset.mem_insert_self _ _) hxA
              · exact absurd hxy.symm (hABadj y hyA' x hxB)
          · exact hB' y hy hyA
        simp only [e x hxB, e y hyB]
        exact hc2' x hxB y hyB hxy
  have hnbz : (nb G S z).card = (nb G (insert z A) z).card + (nb G (insert z B) z).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, mem_nb, ← hSun]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_nb, Finset.mem_insert] at hx hx'
      have hxz : x ≠ z := hx.2.ne'
      exact hABd x (hx.1.resolve_left hxz) (hx'.1.resolve_left hxz)
  have hzL := card_list_eq hS hL h hz
  have hcardA := hbadle A hAS hzA hconnA
  have hcardB := hbadle B hBS hzB hconnB
  have hc1 := Finset.card_le_card hcover
  have hc2 := Finset.card_union_add_card_inter (bad A) (bad B)
  have hdisj : Disjoint (bad A) (bad B) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  have hdeg' : ∀ X, X ⊆ S → z ∉ X → (nb G (insert z X) z).card ≤ (bad X).card →
      ∀ x ∈ insert z X, (nb G (insert z X) x).card ≤ (LX X x).card := by
    intro X hX hzX hle x hx
    by_cases hxz : x = z
    · subst hxz
      rwa [hLXz]
    · exact hdegle X hX hzX x hx hxz
  have hlt : ∀ X Y : Finset V, X ⊆ S → Y ⊆ S → z ∉ Y → Y.Nonempty → (∀ y ∈ Y, y ∉ X) →
      (insert z X).card < n := by
    rintro X Y hX hY hzY ⟨y, hy⟩ hXY
    rw [← hn]
    refine Finset.card_lt_card ⟨Finset.insert_subset hz hX, fun hsub ↦ ?_⟩
    rcases Finset.mem_insert.1 (hsub (hY hy)) with rfl | h
    · exact hzY hy
    · exact hXY y hy h
  have hTA := ih _ (hlt A B hAS hBS hzB hBne fun y hy hy' ↦ hABd y hy' hy) hconnA
    (hdeg' A hAS hzA (by omega)) (huncol A) rfl
  have hTB := ih _ (hlt B A hBS hAS hzA hAne fun y hy hy' ↦ hABd y hy hy') hconnB
    (hdeg' B hBS hzB (by omega)) (huncol B) rfl
  rw [← hSun]
  refine .glue z hTA hTB (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) ?_ ?_
    (fun x _ hx ↦ (hLX A x hx).symm) (fun x _ hx ↦ (hLX B x hx).symm) ?_ ?_
  · intro x hx hx'
    by_contra hxz
    exact hABd x ((Finset.mem_insert.1 hx).resolve_left hxz)
      ((Finset.mem_insert.1 hx').resolve_left hxz)
  · intro x hx y hy hxy
    by_contra hne
    rw [not_or] at hne
    exact hABadj x ((Finset.mem_insert.1 hx).resolve_left hne.1) y
      ((Finset.mem_insert.1 hy).resolve_left hne.2) hxy
  · rw [hLXz, hLXz]
    exact hcover.antisymm (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rwa [hLXz, hLXz]

end GraphCity.ListColoring
