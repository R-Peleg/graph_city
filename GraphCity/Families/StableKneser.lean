/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Families.KneserWide
import Mathlib.Data.Finset.Fin

/-!
# Stable Kneser graphs and their wide colourings

`stableKneser m k` is the subgraph of the Kneser graph `kneser m k` on the `k`-subsets of
`{0, …, m - 1}` without two consecutive elements. (Schrijver also excludes the pair `0`, `m - 1`.)

* `not_colorable_stableKneser`: its chromatic number is at least `m - 2 k + 2`.
* `exists_isWide_not_colorable`: for all `t ≥ 2` and odd `ℓ` there is a finite graph which is not
  `(t - 1)`-colourable, and has a colouring with `t` colours which is wide at `ℓ`: no walk of length
  `ℓ` joins two vertices of the same colour.

## References

The first result is due to A. Schrijver, *Vertex-critical subgraphs of Kneser graphs*, Nieuw Arch.
Wisk. 26 (1978) 454–461. The proof follows Matoušek's proof for Kneser graphs. The second is due to
G. Simonyi and G. Tardos, *Local chromatic number, Ky Fan's theorem, and circular colorings*,
Combinatorica 26 (2006) 587–626, and in another form to A. Gyárfás, T. Jensen, M. Stiebitz, *On
graphs with strongly independent color-classes*, J. Graph Theory 46 (2004) 1–14.

## Proofs

*Lower bound.* For a sign vector `x` let `alt(x)` be the maximal length of an alternating
subsequence. If `alt(x) ≥ 2 k - 1`, then some sign has a stable `k`-set of coordinates in it. In
this case the label of `x` is `2 k - 1` plus the least colour of such a set, with the sign of the
set. In the other case the label is `alt(x)`, with the last sign of a longest alternating
subsequence. If `x ≼ y` and `alt(x) = alt(y)`, then these signs agree. So Tucker's lemma applies.

*Wide colourings.* Let `m = t (2 a + 1)` and `k = t a + 1`. Divide `{0, …, m - 1}` into `t`
intervals with `2 a + 1` elements. A stable `k`-set has at least `a + 1` elements in some interval,
and then it contains exactly the elements at the even places of the interval. Let the number of this
interval be the colour. Two sets of the same colour have at least `a + 1` common elements. But the
ends of a walk of odd length `ℓ` have at most `ℓ (m - 2 k) = ℓ (t - 2)` common elements.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph Tucker Wide

variable {m k c : ℕ}

/-- A set of numbers without two consecutive elements. -/
def IsStable (A : Finset (Fin m)) : Prop := ∀ i ∈ A, ∀ j ∈ A, j.1 ≠ i.1 + 1

/-- The stable `k`-subsets of `Fin m`, adjacent if disjoint. -/
def stableKneser (m k : ℕ) : SimpleGraph {A : Finset (Fin m) // A.card = k ∧ IsStable A} :=
  (kneser m k).comap fun A ↦ ⟨A.1, A.2.1⟩

/-- The inclusion into the Kneser graph. -/
def toKneser (m k : ℕ) : stableKneser m k →g kneser m k := ⟨fun A ↦ ⟨A.1, A.2.1⟩, fun h ↦ h⟩

section alternation

/-- The sign of a truth value. -/
def sign (b : Bool) : SignType := if b then 1 else -1

/-- The maximal length of an alternating subsequence of `x 0, …, x (n - 1)` with last sign `b`. -/
def run (x : ℕ → SignType) : Bool → ℕ → ℕ
  | _, 0 => 0
  | b, n + 1 => if x n = sign b then run x (!b) n + 1 else run x b n

variable {x y : ℕ → SignType} {b : Bool} {n : ℕ}

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

theorem sign_ne_not (b : Bool) : sign b ≠ sign (!b) := by cases b <;> decide

theorem eq_sign_of_ne_zero (a : SignType) (h : a ≠ 0) (b : Bool) : a = sign b ∨ a = sign (!b) := by
  revert a b
  decide

theorem run_le (x : ℕ → SignType) : ∀ n b, run x b n ≤ run x (!b) n + 1
  | 0, _ => by simp [run]
  | n + 1, b => by
    have h1 := run_le x n b
    have h2 := run_le x n (!b)
    rw [Bool.not_not] at h2
    have h3 := sign_ne_not b
    simp only [run, Bool.not_not]
    split_ifs with h4 h5
    · exact absurd (h4.symm.trans h5) h3
    all_goals omega

theorem run_mono (h : ∀ i, x i ≠ 0 → y i = x i) : ∀ n b, run x b n ≤ run y b n
  | 0, _ => le_rfl
  | n + 1, b => by
    have h1 := run_mono h n b
    have h2 := run_mono h n (!b)
    have h3 := run_le x n b
    have h4 : x n = sign b → y n = sign b := fun hx ↦ by
      rw [h n (by rw [hx]; cases b <;> decide), hx]
    simp only [run]
    split_ifs with h5 h6
    · omega
    · exact absurd (h4 h5) h6
    · omega
    · exact h1

theorem run_neg (x : ℕ → SignType) : ∀ n b, run (-x) b n = run x (!b) n
  | 0, _ => rfl
  | n + 1, b => by
    have h : (-x) n = sign b ↔ x n = sign (!b) := by
      rw [Pi.neg_apply, sign_not, neg_eq_iff_eq_neg]
    simp only [run, h, run_neg x n]

theorem run_ne (x : ℕ → SignType) : ∀ n, (∃ i < n, x i ≠ 0) → run x true n ≠ run x false n
  | 0, h => by simp at h
  | n + 1, h => by
    have h1 := run_le x n true
    have h2 := run_le x n false
    have h3 := sign_ne_not true
    simp only [Bool.not_true, Bool.not_false] at h1 h2 h3
    by_cases h0 : x n = 0
    · have h4 : ∃ i < n, x i ≠ 0 := by
        obtain ⟨i, hi, hx⟩ := h
        refine ⟨i, lt_of_le_of_ne (by omega) fun he ↦ hx (he ▸ h0), hx⟩
      have h5 := run_ne x n h4
      have h6 : ∀ b, x n ≠ sign b := fun b ↦ by rw [h0]; cases b <;> decide
      simpa [run, h6] using h5
    · rcases eq_sign_of_ne_zero _ h0 true with h4 | h4
      · simp only [run, h4, h3, if_true, if_false, Bool.not_true]
        omega
      · simp only [Bool.not_true] at h4
        simp only [run, h4, h3.symm, if_true, if_false, Bool.not_false]
        omega

/-- An alternating sequence contains stable sets of both signs. -/
theorem exists_stable (x : ℕ → SignType) : ∀ n b, ∃ A B : Finset ℕ,
    (∀ i ∈ A, i < n ∧ x i = sign b ∧ i + 1 ∉ A) ∧
    (∀ i ∈ B, i + 1 < n ∧ x i = sign (!b) ∧ i + 1 ∉ B) ∧
    A.card = (run x b n + 1) / 2 ∧ B.card = run x b n / 2
  | 0, b => ⟨∅, ∅, by simp [run]⟩
  | n + 1, b => by
    by_cases h : x n = sign b
    · obtain ⟨A, B, hA, hB, h1, h2⟩ := exists_stable x n (!b)
      rw [Bool.not_not] at hB
      refine ⟨insert n B, A, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · refine ⟨by omega, h, fun h' ↦ ?_⟩
          rcases mem_insert.1 h' with h' | h'
          · omega
          · have := (hB _ h').1
            omega
        · obtain ⟨h3, h4, h5⟩ := hB i hi
          refine ⟨by omega, h4, fun h' ↦ ?_⟩
          rcases mem_insert.1 h' with h' | h'
          · omega
          · exact h5 h'
      · intro i hi
        obtain ⟨h3, h4, h5⟩ := hA i hi
        exact ⟨by omega, h4, h5⟩
      · rw [card_insert_of_notMem fun h' ↦ by have := (hB _ h').1; omega, h2]
        simp only [run, h, if_true]
        omega
      · rw [h1]
        simp only [run, h, if_true]
    · obtain ⟨A, B, hA, hB, h1, h2⟩ := exists_stable x n b
      refine ⟨A, B, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · obtain ⟨h3, h4⟩ := hA i hi
        exact ⟨by omega, h4⟩
      · obtain ⟨h3, h4⟩ := hB i hi
        exact ⟨by omega, h4⟩
      · simpa only [run, h, if_false] using h1
      · simpa only [run, h, if_false] using h2

end alternation

section lower

/-- Extension by zero. -/
def ext (x : Fin m → SignType) (i : ℕ) : SignType := if h : i < m then x ⟨i, h⟩ else 0

theorem ext_neg (x : Fin m → SignType) : ext (-x) = -ext x := by
  funext i
  simp only [ext, Pi.neg_apply]
  split_ifs <;> simp

theorem ext_below {x y : Fin m → SignType} (h : Below x y) (i : ℕ) (hi : ext x i ≠ 0) :
    ext y i = ext x i := by
  simp only [ext] at hi ⊢
  split_ifs with him
  · simp only [him, dite_true] at hi
    exact h _ hi
  · rfl

/-- The maximal length of an alternating subsequence. -/
def altNumber (x : Fin m → SignType) : ℕ := max (run (ext x) true m) (run (ext x) false m)

theorem altNumber_neg (x : Fin m → SignType) : altNumber (-x) = altNumber x := by
  simp only [altNumber, ext_neg, run_neg, Bool.not_true, Bool.not_false, max_comm]

theorem run_ext_ne {x : Fin m → SignType} (hx : x ≠ 0) :
    run (ext x) true m ≠ run (ext x) false m := by
  refine run_ne _ _ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact ⟨i, i.2, by simpa [ext] using hi⟩

variable (κ : {A : Finset (Fin m) // A.card = k ∧ IsStable A} → ℕ)

/-- The least colour of a stable `k`-set on which `x` is constant and not zero. -/
noncomputable def leastStable (x : Fin m → SignType) : ℕ :=
  sInf {γ | ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = γ}

theorem leastStable_neg (x : Fin m → SignType) : leastStable κ (-x) = leastStable κ x := by
  simp only [leastStable, neg_neg, or_comm]

variable {κ}

theorem exists_leastStable {x : Fin m → SignType} (hx : 2 * k - 1 ≤ altNumber x) :
    ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = leastStable κ x := by
  refine Nat.sInf_mem (s := {γ | ∃ A, (A.1 ⊆ pos x ∨ A.1 ⊆ pos (-x)) ∧ κ A = γ}) ?_
  obtain ⟨b, hb⟩ : ∃ b, 2 * k - 1 ≤ run (ext x) b m := by
    rcases le_max_iff.1 hx with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨A, -, hA, -, hcard, -⟩ := exists_stable (ext x) m b
  obtain ⟨A', hA', hcard'⟩ := exists_subset_card_eq (by omega : k ≤ A.card)
  have hlt : ∀ i ∈ A', i < m := fun i hi ↦ (hA i (hA' hi)).1
  have hsign : ∀ i ∈ A'.attachFin hlt, x i = sign b := fun i hi ↦ by
    have := (hA i (hA' ((mem_attachFin _).1 hi))).2.1
    simpa [ext] using this
  refine ⟨_, ⟨A'.attachFin hlt, by rw [card_attachFin, hcard'], fun i hi j hj hij ↦ ?_⟩, ?_, rfl⟩
  · rw [mem_attachFin] at hi hj
    exact (hA i (hA' hi)).2.2 (hij ▸ hA' hj)
  · cases b with
    | true => exact Or.inl fun i hi ↦ mem_pos.2 (hsign i hi)
    | false =>
      refine Or.inr fun i hi ↦ mem_pos.2 ?_
      rw [Pi.neg_apply, hsign i hi]
      decide

open Classical in
/-- The labelling for stable sets. -/
noncomputable def stableLabel (κ : {A : Finset (Fin m) // A.card = k ∧ IsStable A} → ℕ)
    (x : Fin m → SignType) : Label :=
  if altNumber x < 2 * k - 1 then
    toLex (altNumber x - 1, decide (run (ext x) false m < run (ext x) true m))
  else toLex (2 * k - 2 + leastStable κ x, decide (∃ A, A.1 ⊆ pos x ∧ κ A = leastStable κ x))

theorem isLabelling_stableLabel (hk : 0 < k)
    (hκ : ∀ A B, (stableKneser m k).Adj A B → κ A ≠ κ B) : IsLabelling (stableLabel κ) := by
  classical
  have hdis : ∀ {x : Fin m → SignType} {A B : {A : Finset (Fin m) // A.card = k ∧ IsStable A}},
      A.1 ⊆ pos x → B.1 ⊆ pos (-x) → κ A ≠ κ B := fun hA hB ↦
    hκ _ _ (kneser_adj_of_disjoint hk ((disjoint_pos_neg _).mono hA hB))
  constructor
  · intro x hx
    have hne := run_ext_ne hx
    simp only [stableLabel, altNumber_neg, leastStable_neg, ext_neg, run_neg, Bool.not_true,
      Bool.not_false]
    split_ifs with h
    · simp only [opp, ofLex_toLex, ← decide_not]
      congr 2
      rw [decide_eq_decide]
      omega
    · simp only [opp, ofLex_toLex, ← decide_not]
      congr 2
      rw [decide_eq_decide]
      obtain ⟨A, hA, hAκ⟩ := exists_leastStable (κ := κ) (not_lt.1 h)
      constructor
      · rintro ⟨B, hB, hBκ⟩ ⟨B', hB', hBκ'⟩
        exact hdis hB' hB (hBκ'.trans hBκ.symm)
      · exact fun hne ↦ ⟨A, hA.resolve_left fun h ↦ hne ⟨A, h, hAκ⟩, hAκ⟩
  · intro x y hx hxy he
    have hy : y ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact hi (hxy i hi).symm
    have a1 := run_ext_ne hx
    have a2 := run_ext_ne hy
    have a3 := run_mono (ext_below hxy) m true
    have a4 := run_mono (ext_below hxy) m false
    have a5 := run_le (ext x) m true
    have a6 := run_le (ext x) m false
    have a7 := run_le (ext y) m true
    have a8 := run_le (ext y) m false
    simp only [Bool.not_true, Bool.not_false] at a5 a6 a7 a8
    have hle : altNumber x ≤ altNumber y := max_le_max a3 a4
    have hpos : 0 < altNumber x := by
      simp only [altNumber]
      omega
    by_cases h1 : altNumber x < 2 * k - 1 <;> by_cases h2 : altNumber y < 2 * k - 1
    · simp only [stableLabel, h1, h2, if_true, ofLex_toLex] at he ⊢
      have he' : altNumber x = altNumber y := by omega
      rw [he']
      congr 2
      rw [decide_eq_decide]
      simp only [altNumber] at he'
      omega
    · simp only [stableLabel, h1, h2, if_true, if_false, ofLex_toLex] at he
      omega
    · omega
    · simp only [stableLabel, h1, h2, if_false, ofLex_toLex] at he ⊢
      have hγ : leastStable κ x = leastStable κ y := by omega
      rw [hγ]
      congr 2
      rw [decide_eq_decide]
      constructor
      · rintro ⟨A, hA, hAκ⟩
        exact ⟨A, hA.trans (pos_mono hxy), hAκ⟩
      · rintro ⟨B, hB, hBκ⟩
        obtain ⟨A, hA, hAκ⟩ := exists_leastStable (κ := κ) (not_lt.1 h1)
        rcases hA with hA | hA
        · exact ⟨A, hA, hAκ.trans hγ⟩
        · exact absurd (hBκ.trans (hγ.symm.trans hAκ.symm))
            (hdis hB (hA.trans (pos_mono (below_neg hxy))))

/-- **Schrijver's theorem**, lower bound. -/
theorem not_colorable_stableKneser (hk : 0 < k) (h : c + 2 * k < m + 2) :
    ¬ (stableKneser m k).Colorable c := by
  classical
  rintro ⟨κ⟩
  let κ' : {A : Finset (Fin m) // A.card = k ∧ IsStable A} → ℕ := fun A ↦ (κ A).1
  have hlab := isLabelling_stableLabel (κ := κ') hk fun A B hAB he ↦ κ.valid hAB (Fin.ext he)
  have hle : m ≤ 2 * k - 2 + c := by
    refine octahedral_tucker hlab fun x hx ↦ ?_
    have hpos : 0 < altNumber x := by
      have := run_ext_ne hx
      simp only [altNumber]
      omega
    by_cases h1 : altNumber x < 2 * k - 1
    · simp only [stableLabel, h1, if_true, ofLex_toLex]
      omega
    · simp only [stableLabel, h1, if_false, ofLex_toLex]
      obtain ⟨A, -, hA⟩ := exists_leastStable (κ := κ') (not_lt.1 h1)
      have := (κ A).2
      rw [← hA]
      change 2 * k - 2 + (κ A).1 < _
      omega
  omega

end lower

section wide

variable {t a : ℕ}

/-- A stable set with `t a + 1` elements contains all even places of one of `t` intervals. -/
theorem exists_interval {A : Finset (Fin (t * (2 * a + 1)))} (hA : IsStable A)
    (hcard : A.card = t * a + 1) : ∃ i < t, ∀ s ≤ a, ∃ z ∈ A, z.1 = (2 * a + 1) * i + 2 * s := by
  by_contra hne
  push Not at hne
  have : ∀ i, ∃ s ≤ a, i < t → ∀ z ∈ A, z.1 ≠ (2 * a + 1) * i + 2 * s := by
    intro i
    by_cases hi : i < t
    · obtain ⟨s, hs, h⟩ := hne i hi
      exact ⟨s, hs, fun _ ↦ h⟩
    · exact ⟨0, Nat.zero_le _, fun h ↦ absurd h hi⟩
  choose s hs hs' using this
  let r : Fin (t * (2 * a + 1)) → ℕ := fun z ↦ z.1 % (2 * a + 1)
  let q : Fin (t * (2 * a + 1)) → ℕ := fun z ↦ z.1 / (2 * a + 1)
  have hz : ∀ z, z.1 = (2 * a + 1) * q z + r z := fun z ↦ (Nat.div_add_mod _ _).symm
  have hr : ∀ z, r z < 2 * a + 1 := fun z ↦ Nat.mod_lt _ (by omega)
  have hq : ∀ z, q z < t := fun z ↦ Nat.div_lt_of_lt_mul (z.2.trans_eq (mul_comm _ _))
  have hrs : ∀ z ∈ A, r z ≠ 2 * s (q z) := fun z hzA h ↦
    hs' (q z) (hq z) z hzA (by rw [← h]; exact hz z)
  obtain ⟨z, hzA, z', hzA', hzz, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := range t ×ˢ range a)
    (f := fun z ↦ (q z, if r z < 2 * s (q z) then r z / 2 else (r z - 1) / 2))
    (by rw [card_product, card_range, card_range, hcard]; omega) (by
      intro z hzA
      have h1 := hr z
      have h2 := hs (q z)
      have h3 := hrs z hzA
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨hq z, ?_⟩
      split_ifs <;> omega)
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  have h1 := hz z
  have h2 := hz z'
  have h3 := hrs z hzA
  have h4 := hrs z' hzA'
  have h5 : z.1 ≠ z'.1 := fun h ↦ hzz (Fin.ext h)
  have h6 := hA z hzA z' hzA'
  have h7 := hA z' hzA' z hzA
  rw [he1] at h1 h3 he2
  split_ifs at he2 <;> omega

/-- **Wide colourings.** For odd `ℓ` some finite graph is not `(t - 1)`-colourable, and has a
colouring with `t` colours such that no walk of length `ℓ` joins vertices of the same colour. -/
theorem exists_isWide_not_colorable (t ℓ : ℕ) (ht : 0 < t) (hℓ : ℓ % 2 = 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ G.Colorable (t - 1) ∧
      ∃ c : V → Fin t, IsWide G ℓ c := by
  classical
  let a := ℓ * t
  have hm : t * (2 * a + 1) = 2 * (t * a) + t := by ring
  refine ⟨{A : Finset (Fin (t * (2 * a + 1))) // A.card = t * a + 1 ∧ IsStable A}, inferInstance,
    stableKneser _ _, not_colorable_stableKneser (by omega) (by omega), ?_⟩
  choose i hi hi' using fun A : {A : Finset (Fin (t * (2 * a + 1))) //
    A.card = t * a + 1 ∧ IsStable A} ↦ exists_interval A.2.2 A.2.1
  refine ⟨fun A ↦ ⟨i A, hi A⟩, fun A B p hp he ↦ ?_⟩
  have he : i A = i B := congrArg Fin.val he
  have h1 := card_defect_le (p.map (toKneser _ _))
  rw [Walk.length_map, hp, hℓ] at h1
  have h2 : (range (a + 1)).card ≤ (defect (decide (1 = 1)) A.1 B.1).card := by
    refine card_le_card_of_injOn (fun s ↦ if h : (2 * a + 1) * i A + 2 * s < t * (2 * a + 1) then
      ⟨_, h⟩ else ⟨0, by positivity⟩) ?_ ?_
    · intro s hs
      have hs : s ≤ a := by simpa [Nat.lt_succ_iff] using hs
      obtain ⟨z, hz, hz'⟩ := hi' A s hs
      obtain ⟨y, hy, hy'⟩ := hi' B s hs
      have hzy : z = y := Fin.ext (by rw [hz', hy', he])
      have h3 : (2 * a + 1) * i A + 2 * s < t * (2 * a + 1) := hz' ▸ z.2
      have h4 : (⟨_, h3⟩ : Fin (t * (2 * a + 1))) = z := Fin.ext hz'.symm
      simp only [h3, dite_true, h4, defect, mem_coe, mem_filter, mem_univ, true_and]
      simp [hz, hzy ▸ hy]
    · intro s hs s' hs' h
      have hs : s ≤ a := by simpa [Nat.lt_succ_iff] using hs
      have hs' : s' ≤ a := by simpa [Nat.lt_succ_iff] using hs'
      obtain ⟨z, hz, hz'⟩ := hi' A s hs
      obtain ⟨y, hy, hy'⟩ := hi' A s' hs'
      have h3 : (2 * a + 1) * i A + 2 * s < t * (2 * a + 1) := hz' ▸ z.2
      have h4 : (2 * a + 1) * i A + 2 * s' < t * (2 * a + 1) := hy' ▸ y.2
      simp only [h3, h4, dite_true, Fin.mk.injEq] at h
      omega
  rw [card_range] at h2
  have h3 : ℓ * (t * (2 * a + 1) - 2 * (t * a + 1)) ≤ ℓ * t := Nat.mul_le_mul_left _ (by omega)
  have h4 : a = ℓ * t := rfl
  have h5 := h2.trans h1
  omega

end wide

end GraphCity.Kneser
