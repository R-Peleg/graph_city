/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Topology.OctahedralTucker
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Kneser graphs

The vertices of `kneser m k` are the `k`-subsets of `Fin m`; disjoint sets are adjacent.

## Main results

* `chromaticNumber_kneser` (Lovász): `χ(kneser m k) = m - 2 k + 2` for `k ≥ 1` and `m ≥ 2 k`.

The lower bound follows J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica
24 (2004) 163–170. It uses the octahedral Tucker lemma.

## Reference

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978) 319–324.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph Tucker

variable {m k c : ℕ}

/-- The Kneser graph: `k`-subsets of `Fin m`, adjacent if disjoint. -/
def kneser (m k : ℕ) : SimpleGraph {A : Finset (Fin m) // A.card = k} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem kneser_adj_of_disjoint (hk : 0 < k) {A B : {A : Finset (Fin m) // A.card = k}}
    (h : Disjoint A.1 B.1) : (kneser m k).Adj A B := by
  refine ⟨?_, h⟩
  rintro rfl
  rw [disjoint_self, Finset.bot_eq_empty] at h
  have := A.2
  rw [h, card_empty] at this
  omega

/-- The upper bound: colour a set by its least element, except for sets inside the last `2 k - 1`
elements. -/
theorem kneser_colorable (hk : 0 < k) (hm : 2 * k ≤ m) :
    (kneser m k).Colorable (m - 2 * k + 2) := by
  have hne : ∀ A : {A : Finset (Fin m) // A.card = k}, A.1.Nonempty := fun A ↦
    Finset.card_pos.1 (by rw [A.2]; exact hk)
  refine ⟨Coloring.mk (fun A ↦ ⟨min (A.1.min' (hne A)).1 (m - 2 * k + 1), by omega⟩)
    fun {A B} hAB he ↦ ?_⟩
  have he : min (A.1.min' (hne A)).1 (m - 2 * k + 1) =
      min (B.1.min' (hne B)).1 (m - 2 * k + 1) := congrArg Fin.val he
  by_cases h : (A.1.min' (hne A)).1 < m - 2 * k + 1
  · have h1 : A.1.min' (hne A) = B.1.min' (hne B) := Fin.ext (by omega)
    have h2 := min'_mem B.1 (hne B)
    rw [← h1] at h2
    exact Finset.disjoint_left.1 hAB.2 (min'_mem _ _) h2
  · -- both sets lie in a set of `2 k - 1` elements
    let S : Finset (Fin m) := univ.filter fun i ↦ m - 2 * k + 1 ≤ i.1
    have hS : S.card ≤ 2 * k - 1 := by
      rw [← card_image_of_injective S Fin.val_injective]
      refine (card_le_card (t := Finset.Ico (m - 2 * k + 1) m) fun i hi ↦ ?_).trans ?_
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        exact Finset.mem_Ico.2 ⟨(mem_filter.1 hj).2, j.2⟩
      · rw [Nat.card_Ico]
        omega
    have hsub : A.1 ∪ B.1 ⊆ S := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hi with hi | hi
      · have := Fin.le_def.1 (min'_le _ _ hi)
        omega
      · have := Fin.le_def.1 (min'_le _ _ hi)
        omega
    have h2 := card_le_card hsub
    rw [card_union_of_disjoint hAB.2, A.2, B.2] at h2
    omega

section lower

/-- The coordinates where `x` is `1`. -/
def pos (x : Fin m → SignType) : Finset (Fin m) := univ.filter fun i ↦ x i = 1

/-- The coordinates where `x` is not zero. -/
def supp (x : Fin m → SignType) : Finset (Fin m) := univ.filter fun i ↦ x i ≠ 0

theorem mem_pos {x : Fin m → SignType} {i : Fin m} : i ∈ pos x ↔ x i = 1 := by simp [pos]

theorem mem_supp {x : Fin m → SignType} {i : Fin m} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

theorem supp_neg (x : Fin m → SignType) : supp (-x) = supp x := by
  ext i
  simp [mem_supp]

theorem supp_eq (x : Fin m → SignType) : supp x = pos x ∪ pos (-x) := by
  ext i
  rw [mem_union, mem_pos, mem_pos, mem_supp, Pi.neg_apply]
  generalize x i = a
  revert a
  decide

theorem disjoint_pos_neg (x : Fin m → SignType) : Disjoint (pos x) (pos (-x)) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_pos] at hi hi'
  rw [Pi.neg_apply, hi] at hi'
  exact absurd hi' (by decide)

theorem pos_mono {x y : Fin m → SignType} (h : Below x y) : pos x ⊆ pos y := by
  intro i hi
  rw [mem_pos] at hi ⊢
  rw [h i (by rw [hi]; decide), hi]

theorem below_neg {x y : Fin m → SignType} (h : Below x y) : Below (-x) (-y) := by
  intro i hi
  have : x i ≠ 0 := by simpa using hi
  rw [Pi.neg_apply, Pi.neg_apply, h i this]

variable (κ : {A : Finset (Fin m) // A.card = k} → ℕ)

/-- The least colour of a `k`-set on which `x` is constant and not zero. -/
noncomputable def leastColor (x : Fin m → SignType) : ℕ :=
  sInf {γ | ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = γ}

theorem leastColor_neg (x : Fin m → SignType) : leastColor κ (-x) = leastColor κ x := by
  simp only [leastColor, neg_neg, or_comm]

variable {κ}

theorem exists_leastColor {x : Fin m → SignType} (hk : 0 < k) (hx : 2 * k - 1 ≤ (supp x).card) :
    ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = leastColor κ x := by
  refine Nat.sInf_mem (s := {γ | ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = γ}) ?_
  rw [supp_eq, card_union_of_disjoint (disjoint_pos_neg x)] at hx
  have : k ≤ (pos x).card ∨ k ≤ (pos (-x)).card := by omega
  rcases this with h | h
  · obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h
    exact ⟨_, ⟨A, hAk⟩, Or.inl hA, rfl⟩
  · obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h
    exact ⟨_, ⟨A, hAk⟩, Or.inr hA, rfl⟩

open Classical in
/-- Matoušek's labelling. -/
noncomputable def label (κ : {A : Finset (Fin m) // A.card = k} → ℕ) (x : Fin m → SignType) :
    Label :=
  if (supp x).card < 2 * k - 1 then
    toLex ((supp x).card - 1, decide (∃ i, x i = 1 ∧ ∀ j < i, x j = 0))
  else toLex (2 * k - 2 + leastColor κ x, decide (∃ A, A.1 ⊆ pos x ∧ κ A = leastColor κ x))

theorem supp_nonempty {x : Fin m → SignType} (hx : x ≠ 0) : (supp x).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  refine hx (funext fun i ↦ ?_)
  by_contra hi
  have := mem_supp.2 hi
  rw [h] at this
  simp at this

theorem first_sign {x : Fin m → SignType} (hx : x ≠ 0) :
    (∃ i, (-x) i = 1 ∧ ∀ j < i, (-x) j = 0) ↔ ¬ ∃ i, x i = 1 ∧ ∀ j < i, x j = 0 := by
  let i₀ := (supp x).min' (supp_nonempty hx)
  have h0 : x i₀ ≠ 0 := mem_supp.1 (min'_mem _ _)
  have h1 : ∀ j < i₀, x j = 0 := fun j hj ↦ by
    by_contra hne
    exact absurd (min'_le _ _ (mem_supp.2 hne)) (not_le.2 hj)
  have h2 : ∀ i, x i ≠ 0 → (∀ j < i, x j = 0) → i = i₀ := fun i hi h ↦
    le_antisymm (not_lt.1 fun hlt ↦ h0 (h _ hlt)) (not_lt.1 fun hlt ↦ hi (h1 _ hlt))
  have h3 : ∀ a : SignType, a ≠ 0 → (-a = 1 ↔ ¬ a = 1) := by decide
  have e1 : (∃ i, x i = 1 ∧ ∀ j < i, x j = 0) ↔ x i₀ = 1 :=
    ⟨fun ⟨i, hi, h⟩ ↦ h2 i (by rw [hi]; decide) h ▸ hi, fun h ↦ ⟨i₀, h, h1⟩⟩
  have e2 : (∃ i, (-x) i = 1 ∧ ∀ j < i, (-x) j = 0) ↔ -x i₀ = 1 := by
    constructor
    · rintro ⟨i, hi, h⟩
      have hi' : x i ≠ 0 := by
        intro h0
        rw [Pi.neg_apply, h0] at hi
        exact absurd hi (by decide)
      exact h2 i hi' (fun j hj ↦ by simpa using h j hj) ▸ hi
    · exact fun h ↦ ⟨i₀, h, fun j hj ↦ by rw [Pi.neg_apply, h1 j hj]; rfl⟩
  rw [e1, e2, h3 _ h0]

theorem isLabelling_label (hk : 0 < k)
    (hκ : ∀ A B, (kneser m k).Adj A B → κ A ≠ κ B) : IsLabelling (label κ) := by
  classical
  have hdis : ∀ {x : Fin m → SignType} {A B : {A : Finset (Fin m) // A.card = k}},
      A.1 ⊆ pos x → B.1 ⊆ pos (-x) → κ A ≠ κ B := fun hA hB ↦
    hκ _ _ (kneser_adj_of_disjoint hk ((disjoint_pos_neg _).mono hA hB))
  constructor
  · intro x hx
    simp only [label, supp_neg, leastColor_neg]
    split_ifs with h
    · simp only [opp, ofLex_toLex, first_sign hx, decide_not]
    · simp only [opp, ofLex_toLex, ← decide_not]
      congr 2
      rw [decide_eq_decide]
      obtain ⟨A, hA, hAκ⟩ := exists_leastColor (κ := κ) hk (not_lt.1 h)
      constructor
      · rintro ⟨B, hB, hBκ⟩ ⟨B', hB', hBκ'⟩
        exact hdis hB' hB (hBκ'.trans hBκ.symm)
      · exact fun hne ↦ ⟨A, hA.resolve_left fun h ↦ hne ⟨A, h, hAκ⟩, hAκ⟩
  · intro x y hx hxy he
    have hsub : supp x ⊆ supp y := by
      intro i hi
      rw [mem_supp] at hi ⊢
      rwa [hxy i hi]
    have hcard := card_le_card hsub
    have hpos := card_pos.2 (supp_nonempty hx)
    by_cases h1 : (supp x).card < 2 * k - 1 <;> by_cases h2 : (supp y).card < 2 * k - 1
    · -- `x = y`
      have hs : supp x = supp y := by
        refine eq_of_subset_of_card_le hsub ?_
        simp only [label, h1, h2, if_true, ofLex_toLex] at he
        omega
      have : x = y := by
        funext i
        by_cases hi : x i = 0
        · have : i ∉ supp y := hs ▸ fun h ↦ mem_supp.1 h hi
          rw [hi]
          by_contra hne
          exact this (mem_supp.2 (Ne.symm hne))
        · exact (hxy i hi).symm
      rw [this]
    · simp only [label, h1, h2, if_true, if_false, ofLex_toLex] at he
      omega
    · omega
    · simp only [label, h1, h2, if_false, ofLex_toLex] at he ⊢
      have hγ : leastColor κ x = leastColor κ y := by omega
      rw [hγ]
      congr 2
      rw [decide_eq_decide]
      constructor
      · rintro ⟨A, hA, hAκ⟩
        exact ⟨A, hA.trans (pos_mono hxy), hAκ⟩
      · rintro ⟨B, hB, hBκ⟩
        obtain ⟨A, hA, hAκ⟩ := exists_leastColor (κ := κ) hk (not_lt.1 h1)
        rcases hA with hA | hA
        · exact ⟨A, hA, hAκ.trans hγ⟩
        · exact absurd (hBκ.trans (hγ.symm.trans hAκ.symm))
            (hdis hB (hA.trans (pos_mono (below_neg hxy))))

/-- **Lovász's theorem**, lower bound. -/
theorem not_colorable_kneser (hk : 0 < k) (h : c + 2 * k < m + 2) :
    ¬ (kneser m k).Colorable c := by
  classical
  rintro ⟨κ⟩
  let κ' : {A : Finset (Fin m) // A.card = k} → ℕ := fun A ↦ (κ A).1
  have hlab := isLabelling_label (κ := κ') hk fun A B hAB he ↦ κ.valid hAB (Fin.ext he)
  have hle : m ≤ 2 * k - 2 + c := by
    refine octahedral_tucker hlab fun x hx ↦ ?_
    have hpos := card_pos.2 (supp_nonempty hx)
    by_cases h1 : (supp x).card < 2 * k - 1
    · simp only [label, h1, if_true, ofLex_toLex]
      omega
    · simp only [label, h1, if_false, ofLex_toLex]
      obtain ⟨A, -, hA⟩ := exists_leastColor (κ := κ') hk (not_lt.1 h1)
      have := (κ A).2
      rw [← hA]
      change 2 * k - 2 + (κ A).1 < _
      omega
  omega

end lower

/-- **Lovász's theorem.** -/
theorem chromaticNumber_kneser (hk : 0 < k) (hm : 2 * k ≤ m) :
    (kneser m k).chromaticNumber = (m - 2 * k + 2 : ℕ) := by
  refine le_antisymm (kneser_colorable hk hm).chromaticNumber_le ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  rw [← hc] at hlt
  have h1 : c < m - 2 * k + 2 := by exact_mod_cast hlt
  exact not_colorable_kneser hk (by omega) (chromaticNumber_le_iff_colorable.1 hc.symm.le)

end GraphCity.Kneser
