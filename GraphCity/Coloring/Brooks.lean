/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Greedy list colourings and Brooks' theorem

We colour a finite vertex set `S` of `G` from lists `L x`. Connectedness of `S` is expressed by
`Conn G S`: every proper nonempty part of `S` has an edge to the rest.

The proof of Brooks' theorem uses a longest path which starts with an induced path on three
vertices. It is close to M. Zając, *A short proof of Brooks' theorem*, arXiv:1805.11176. It is
stated for the regular case, which is the essential one: `exists_coloring_of_lt` covers the other.

## Main results

* `exists_coloring_of_lt`: greedy colouring of a connected set with a list larger than the degree.
* `exists_coloring_of_regular`: Brooks' theorem for connected sets.

## Reference

* R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. 37 (1941)
  194–197.
-/

namespace GraphCity.ListColoring

open SimpleGraph Finset

set_option linter.style.openClassical false

open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} {S T A B : Finset V} {L : V → Finset C} {x y z : V}

/-- The neighbours of `x` in `S`. -/
noncomputable def nb (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

theorem mem_nb : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := by simp [nb]

theorem nb_mono (h : S ⊆ T) : nb G S x ⊆ nb G T x := Finset.filter_subset_filter _ h

/-- `c` is a proper colouring of `S` from the lists `L`. -/
def IsListColoring (G : SimpleGraph V) (S : Finset V) (L : V → Finset C) (c : V → C) : Prop :=
  (∀ x ∈ S, c x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

/-- `S` is nonempty and connected: every proper nonempty part has an edge to the rest. -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ G.Adj a b

/-! ### Greedy colourings -/

/-- If every nonempty part of `S` has a vertex with more colours than neighbours in that part, then
`S` can be coloured from the lists. -/
theorem exists_coloring_of_degenerate (L : V → Finset C)
    (h : ∀ A ⊆ S, A.Nonempty → ∃ a ∈ A, (nb G A a).card < (L a).card) (hC : S = ∅ → Nonempty C) :
    ∃ c, IsListColoring G S L c := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · obtain ⟨c⟩ := hC rfl
      exact ⟨fun _ ↦ c, by simp, by simp⟩
    obtain ⟨a, ha, hlt⟩ := h S subset_rfl hS
    have hCn : Nonempty C := by
      obtain ⟨c, -⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hlt)
      exact ⟨c⟩
    obtain ⟨c, hc1, hc2⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      (fun A hA ↦ h A (hA.trans (Finset.erase_subset _ _))) fun _ ↦ hCn
    obtain ⟨d, hd, hd'⟩ : ∃ d ∈ L a, d ∉ (nb G S a).image c := by
      by_contra hne
      push Not at hne
      have h1 := Finset.card_le_card hne
      have h2 := Finset.card_image_le (s := nb G S a) (f := c)
      omega
    have hd2 : ∀ y ∈ S, G.Adj a y → c y ≠ d := fun y hy hay he ↦
      hd' (Finset.mem_image.2 ⟨y, mem_nb.2 ⟨hy, hay⟩, he⟩)
    refine ⟨Function.update c a d, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · by_cases hxa : x = a
      · subst hxa; simpa using hd
      · simpa [hxa] using hc1 x (Finset.mem_erase.2 ⟨hxa, hx⟩)
    · by_cases hxa : x = a
      · subst hxa
        have hyx : y ≠ x := hxy.ne'
        simpa [hyx] using (hd2 y hy hxy).symm
      by_cases hya : y = a
      · subst hya
        simpa [hxa] using hd2 x hx hxy.symm
      · simpa [hxa, hya] using hc2 x (Finset.mem_erase.2 ⟨hxa, hx⟩) y
          (Finset.mem_erase.2 ⟨hya, hy⟩) hxy

/-- **Greedy colouring.** A connected set whose lists are at least as large as the degrees, one of
them strictly larger, can be coloured from the lists. -/
theorem exists_coloring_of_lt (hS : Conn G S) (hL : ∀ x ∈ S, (nb G S x).card ≤ (L x).card)
    (hx : x ∈ S) (hlt : (nb G S x).card < (L x).card) : ∃ c, IsListColoring G S L c := by
  refine exists_coloring_of_degenerate L (fun A hA hne ↦ ?_) fun h ↦ by simp [h] at hx
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, (Finset.card_le_card (nb_mono hA)).trans_lt hlt⟩
  · obtain ⟨a, ha, b, hb, hbA, hab⟩ := hS.2 A hA hne fun h ↦ hxA (h ▸ hx)
    refine ⟨a, ha, lt_of_lt_of_le (Finset.card_lt_card ⟨nb_mono hA, fun hsub ↦ hbA ?_⟩)
      (hL a (hA ha))⟩
    exact (mem_nb.1 (hsub (mem_nb.2 ⟨hb, hab⟩))).1

/-! ### Connected sets -/

theorem conn_singleton : Conn G {x} :=
  ⟨Finset.singleton_nonempty x, fun _ hA hne hA' ↦
    absurd ((Finset.subset_singleton_iff.1 hA).resolve_left hne.ne_empty) hA'⟩

theorem Conn.union (hA : Conn G A) (hB : Conn G B) (hx : x ∈ A) (hy : y ∈ B)
    (h : x = y ∨ G.Adj x y) : Conn G (A ∪ B) := by
  refine ⟨hA.1.mono Finset.subset_union_left, fun X hX hne hXne ↦ ?_⟩
  by_cases h1 : (X ∩ A).Nonempty ∧ X ∩ A ≠ A
  · obtain ⟨a, ha, b, hb, hb', hab⟩ := hA.2 _ Finset.inter_subset_right h1.1 h1.2
    exact ⟨a, (Finset.mem_inter.1 ha).1, b, Finset.mem_union_left _ hb,
      fun h ↦ hb' (Finset.mem_inter.2 ⟨h, hb⟩), hab⟩
  by_cases h2 : (X ∩ B).Nonempty ∧ X ∩ B ≠ B
  · obtain ⟨a, ha, b, hb, hb', hab⟩ := hB.2 _ Finset.inter_subset_right h2.1 h2.2
    exact ⟨a, (Finset.mem_inter.1 ha).1, b, Finset.mem_union_right _ hb,
      fun h ↦ hb' (Finset.mem_inter.2 ⟨h, hb⟩), hab⟩
  -- otherwise `X` is `A` or `B`
  have h1' : ∀ a ∈ X, a ∈ A → A ⊆ X := by
    intro a ha ha'
    by_contra hne
    exact h1 ⟨⟨a, Finset.mem_inter.2 ⟨ha, ha'⟩⟩, fun he ↦ hne (Finset.inter_eq_right.1 he)⟩
  have h2' : ∀ b ∈ X, b ∈ B → B ⊆ X := by
    intro a ha ha'
    by_contra hne
    exact h2 ⟨⟨a, Finset.mem_inter.2 ⟨ha, ha'⟩⟩, fun he ↦ hne (Finset.inter_eq_right.1 he)⟩
  obtain ⟨a, ha⟩ := hne
  rcases Finset.mem_union.1 (hX ha) with haA | haB
  · have hAX := h1' a ha haA
    have hBX : ¬ B ⊆ X := fun h ↦ hXne (Finset.Subset.antisymm hX (Finset.union_subset hAX h))
    have hyX : y ∉ X := fun h ↦ hBX (h2' y h hy)
    rcases h with rfl | h
    · exact absurd (hAX hx) hyX
    · exact ⟨x, hAX hx, y, Finset.mem_union_right _ hy, hyX, h⟩
  · have hBX := h2' a ha haB
    have hAX : ¬ A ⊆ X := fun h ↦ hXne (Finset.Subset.antisymm hX (Finset.union_subset h hBX))
    have hxX : x ∉ X := fun h ↦ hAX (h1' x h hx)
    rcases h with rfl | h
    · exact absurd (hBX hy) hxX
    · exact ⟨y, hBX hy, x, Finset.mem_union_left _ hx, hxX, h.symm⟩

/-- The vertices of a walk form a connected set. -/
theorem conn_image_Ico {v : ℕ → V} {i j : ℕ} (hij : i < j)
    (h : ∀ k, i ≤ k → k + 1 < j → G.Adj (v k) (v (k + 1))) :
    Conn G ((Finset.Ico i j).image v) := by
  induction j, hij using Nat.le_induction with
  | base => simpa using conn_singleton
  | succ j hij ih =>
    have hij' : i < j := hij
    rw [show Finset.Ico i (j + 1) = Finset.Ico i j ∪ {j} by ext; simp; omega,
      Finset.image_union, Finset.image_singleton]
    refine (ih fun k hk hk' ↦ h k hk (by omega)).union conn_singleton (x := v (j - 1)) (y := v j)
      (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) (by simp) (Or.inr ?_)
    have := h (j - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- A connected set which is not a clique contains an induced path with three vertices. -/
theorem Conn.exists_path (hS : Conn G S) (hcl : ¬ G.IsClique S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
  by_contra hne
  push Not at hne
  refine hcl fun x hx y hy hxy ↦ ?_
  by_contra hxy'
  obtain ⟨a, ha, b, hb, hbA, hab⟩ := hS.2 (insert x (nb G S x))
    (Finset.insert_subset hx (Finset.filter_subset _ _)) ⟨x, by simp⟩ fun he ↦ by
      have : y ∈ insert x (nb G S x) := by rw [he]; exact hy
      rcases Finset.mem_insert.1 this with h | h
      · exact hxy h.symm
      · exact hxy' (mem_nb.1 h).2
  simp only [Finset.mem_insert, mem_nb, not_or, not_and] at ha hbA
  rcases ha with rfl | ⟨ha, hxa⟩
  · exact hbA.2 hb hab
  · exact hbA.2 hb (hne x hx a ha b hb hxa hab (Ne.symm hbA.1))

/-! ### Brooks' theorem -/

/-- Extending a colouring of `S \ T` to a connected set `T` containing a vertex with two equally
coloured neighbours in `S \ T`. -/
theorem exists_coloring_of_extend {R : Finset C} {P : Finset V} (hT : Conn G T)
    (hdeg : ∀ x ∈ T, (nb G (P ∪ T) x).card ≤ R.card) (hPT : Disjoint P T) {c : V → C}
    (hc : IsListColoring G P (fun _ ↦ R) c) (hx : x ∈ T) (hy : y ∈ P) (hz : z ∈ P) (hyz : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (h : c y = c z) :
    ∃ c, IsListColoring G (P ∪ T) (fun _ ↦ R) c := by
  have hcard : ∀ u, (nb G (P ∪ T) u).card = (nb G P u).card + (nb G T u).card := by
    intro u
    rw [nb, Finset.filter_union, Finset.card_union_of_disjoint]
    · rfl
    · exact Finset.disjoint_filter_filter hPT
  have hle : ∀ u, ((nb G P u).image c).card ≤ (nb G P u).card := fun u ↦ Finset.card_image_le
  have hsd : ∀ u, R.card - ((nb G P u).image c).card ≤ (R \ (nb G P u).image c).card :=
    fun u ↦ Finset.le_card_sdiff _ _
  have hlt : ((nb G P x).image c).card < (nb G P x).card := by
    refine lt_of_le_of_ne (hle x) fun he ↦ hyz ?_
    exact Finset.card_image_iff.1 he (mem_nb.2 ⟨hy, hxy⟩) (mem_nb.2 ⟨hz, hxz⟩) h
  obtain ⟨c', hc1, hc2⟩ := exists_coloring_of_lt (L := fun u ↦ R \ (nb G P u).image c) hT
    (fun u hu ↦ by have := hdeg u hu; have := hcard u; have := hle u; have := hsd u; omega) hx
    (by have := hdeg x hx; have := hcard x; have := hsd x; omega)
  have hcross : ∀ u ∈ P, ∀ w ∈ T, G.Adj u w → c u ≠ c' w := by
    intro u hu w hw huw he
    refine (Finset.mem_sdiff.1 (hc1 w hw)).2 (Finset.mem_image.2 ⟨u, mem_nb.2 ⟨hu, huw.symm⟩, he⟩)
  refine ⟨fun u ↦ if u ∈ T then c' u else c u, fun u hu ↦ ?_, fun u hu w hw huw ↦ ?_⟩
  · by_cases huT : u ∈ T
    · simpa [huT] using (Finset.mem_sdiff.1 (hc1 u huT)).1
    · simpa [huT] using hc.1 u ((Finset.mem_union.1 hu).resolve_right huT)
  · by_cases huT : u ∈ T <;> by_cases hwT : w ∈ T <;> simp only [huT, hwT, if_true, if_false]
    · exact hc2 u huT w hwT huw
    · exact (hcross w ((Finset.mem_union.1 hw).resolve_right hwT) u huT huw.symm).symm
    · exact hcross u ((Finset.mem_union.1 hu).resolve_right huT) w hwT huw
    · exact hc.2 u ((Finset.mem_union.1 hu).resolve_right huT) w
        ((Finset.mem_union.1 hw).resolve_right hwT) huw

/-- **Brooks' theorem.** A connected set which is not a clique and has all degrees equal to `r ≥ 3`
is `r`-colourable. -/
theorem exists_coloring_of_regular {R : Finset C} (hS : Conn G S) (hR : 3 ≤ R.card)
    (hdeg : ∀ x ∈ S, (nb G S x).card = R.card) (hcl : ¬ G.IsClique S) :
    ∃ c, IsListColoring G S (fun _ ↦ R) c := by
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had, had'⟩ := hS.exists_path hcl
  -- a longest path starting with `a, b, d`
  let IsP : ℕ → Prop := fun k ↦ ∃ v : ℕ → V, v 0 = a ∧ v 1 = b ∧ v 2 = d ∧ 3 ≤ k ∧
    Set.InjOn v (Set.Iio k) ∧ (∀ i < k, v i ∈ S) ∧ ∀ i, i + 1 < k → G.Adj (v i) (v (i + 1))
  have hP3 : IsP 3 := by
    refine ⟨fun i ↦ if i = 0 then a else if i = 1 then b else d, by simp, by simp, by simp,
      le_rfl, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      have := hab.ne
      have := hbd.ne
      interval_cases i <;> interval_cases j <;> simp_all
    · intro i hi
      interval_cases i <;> simp_all
    · intro i hi
      have : i < 2 := by omega
      interval_cases i <;> simp_all
  have hbound : ∀ k, IsP k → k ≤ S.card := by
    rintro k ⟨v, -, -, -, -, hinj, hvS, -⟩
    have := Finset.card_le_card_of_injOn (s := Finset.range k) (t := S) v
      (fun i hi ↦ hvS i (Finset.mem_range.1 hi))
      (fun i hi j hj hij ↦ hinj (by simpa using hi) (by simpa using hj) hij)
    simpa using this
  let k := Nat.findGreatest IsP S.card
  have hk : IsP k := Nat.findGreatest_spec (hbound 3 hP3) hP3
  have hmax : ¬ IsP (k + 1) := fun h ↦
    absurd (Nat.le_findGreatest (hbound _ h) h) (by change ¬ k + 1 ≤ k; omega)
  obtain ⟨v, hv0, hv1, hv2, hk3, hinj, hvS, hadj⟩ := hk
  have hinj' : ∀ {i j}, i < k → j < k → v i = v j → i = j := fun hi hj h ↦ hinj hi hj h
  -- all neighbours of the last vertex are on the path
  have hlast : ∀ y ∈ S, G.Adj (v (k - 1)) y → ∃ i < k, v i = y := by
    intro y hy hy'
    by_contra hne
    push Not at hne
    refine hmax ⟨fun i ↦ if i < k then v i else y, by simp [hv0, show 0 < k by omega],
      by simp [hv1, show 1 < k by omega], by simp [hv2, show 2 < k by omega], by omega, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      by_cases hi' : i < k <;> by_cases hj' : j < k <;>
        simp only [hi', hj', if_true, if_false] at hij
      · exact hinj' hi' hj' hij
      · exact absurd hij (hne i hi')
      · exact absurd hij.symm (hne j hj')
      · omega
    · intro i hi
      by_cases hi' : i < k <;> simp only [hi', if_true, if_false]
      · exact hvS i hi'
      · exact hy
    · intro i hi
      by_cases hi' : i + 1 < k
      · simpa [hi', show i < k by omega] using hadj i hi'
      · obtain rfl : i = k - 1 := by omega
        simpa [show k - 1 < k by omega, show ¬ (k - 1 + 1 < k) by omega] using hy'
  -- the smallest index of a neighbour of the last vertex
  have hex : ∃ j, j < k ∧ G.Adj (v (k - 1)) (v j) :=
    ⟨k - 2, by omega, by
      have := hadj (k - 2) (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at this
      exact this.symm⟩
  let j := Nat.find hex
  obtain ⟨hjk, hjadj⟩ : j < k ∧ G.Adj (v (k - 1)) (v j) := Nat.find_spec hex
  have hjmin : ∀ i < k, G.Adj (v (k - 1)) (v i) → j ≤ i := fun i hi h ↦ Nat.find_min' hex ⟨hi, h⟩
  let Z := (Finset.Ico j k).image v
  have hZS : Z ⊆ S := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    exact hvS i (Finset.mem_Ico.1 hi).2
  have hZ : ∀ {i}, i < k → (v i ∈ Z ↔ j ≤ i) := by
    intro i hi
    constructor
    · intro h
      obtain ⟨i', hi', he⟩ := Finset.mem_image.1 h
      rw [Finset.mem_Ico] at hi'
      rw [← hinj' hi'.2 hi he]
      exact hi'.1
    · exact fun h ↦ Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨h, hi⟩)
  by_cases hZe : Z = S
  · -- the path is spanning
    have hall : ∀ y ∈ S, ∃ i < k, v i = y := by
      intro y hy
      rw [← hZe] at hy
      obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hy
      exact ⟨i, (Finset.mem_Ico.1 hi).2, he⟩
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ nb G S b, y ∉ ({a, d} : Finset V) := by
      by_contra hne
      push Not at hne
      have := Finset.card_le_card hne
      have := Finset.card_le_two (a := a) (b := d)
      have := hdeg b hb
      omega
    obtain ⟨hyS, hby⟩ := mem_nb.1 hy
    obtain ⟨i, hi, rfl⟩ := hall y hyS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    have hi3 : 3 ≤ i := by
      by_contra hlt
      have : i < 3 := by omega
      interval_cases i
      · exact hy'.1 hv0
      · exact hby.ne hv1.symm
      · exact hy'.2 hv2
    have hT : Conn G ({b} ∪ (Finset.Ico 3 k).image v) :=
      conn_singleton.union (conn_image_Ico (by omega) fun i _ hi ↦ hadj i hi) (x := b) (y := v i)
        (by simp) (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨hi3, hi⟩)) (Or.inr hby)
    have hun : ({a, d} : Finset V) ∪ ({b} ∪ (Finset.Ico 3 k).image v) = S := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico]
      constructor
      · rintro ((rfl | rfl) | rfl | ⟨i, hi, rfl⟩)
        exacts [ha, hd, hb, hvS i hi.2]
      · intro hy
        obtain ⟨i, hi, rfl⟩ := hall y hy
        by_cases h3 : 3 ≤ i
        · exact Or.inr (Or.inr ⟨i, ⟨h3, hi⟩, rfl⟩)
        · have : i < 3 := by omega
          interval_cases i <;> simp [hv0, hv1, hv2]
    obtain ⟨r, hr⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
    rw [← hun]
    refine exists_coloring_of_extend (c := fun _ ↦ r) hT ?_ ?_ ⟨fun _ _ ↦ hr, ?_⟩ (x := b) (y := a)
      (z := d) (by simp) (by simp) (by simp) had hab.symm hbd rfl
    · intro x hx
      rw [hun]
      exact (hdeg x (hun ▸ Finset.mem_union_right _ hx)).le
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico] at hx1 hx2
      rcases hx2 with rfl | ⟨i, hi, rfl⟩
      · rcases hx1 with h | h
        · exact hab.ne h.symm
        · exact hbd.ne h
      · rcases hx1 with h | h
        · exact absurd (hinj' (i := i) (j := 0) hi.2 (by omega) (h.trans hv0.symm)) (by omega)
        · exact absurd (hinj' (i := i) (j := 2) hi.2 (by omega) (h.trans hv2.symm)) (by omega)
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (G.irrefl)
      · exact absurd hxy had'
      · exact absurd hxy.symm had'
      · exact absurd hxy (G.irrefl)
  · -- some vertex of the cycle `Z` has a neighbour outside
    have hZne : Z.Nonempty := ⟨v j, (hZ hjk).2 le_rfl⟩
    have hlastZ : ∀ y ∈ S, y ∉ Z → ¬ G.Adj (v (k - 1)) y := by
      intro y hy hyZ h
      obtain ⟨i, hi, rfl⟩ := hlast y hy h
      exact hyZ ((hZ hi).2 (hjmin i hi h))
    let Out : ℕ → Prop := fun i ↦ j ≤ i ∧ i < k ∧ ∃ y ∈ S, y ∉ Z ∧ G.Adj (v i) y
    have hOut : ∃ i, Out i := by
      obtain ⟨x, hx, y, hy, hyZ, hxy⟩ := hS.2 Z hZS hZne hZe
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_Ico] at hi
      exact ⟨i, hi.1, hi.2, y, hy, hyZ, hxy⟩
    let i := Nat.findGreatest Out k
    obtain ⟨hji, hik, w, hw, hwZ, hiw⟩ : Out i := by
      obtain ⟨i₀, hi₀⟩ := hOut
      exact Nat.findGreatest_spec hi₀.2.1.le hi₀
    have hi1 : i + 1 < k := by
      by_contra hge
      refine hlastZ w hw hwZ ?_
      rwa [show k - 1 = i by omega]
    have hi1Out : ∀ y ∈ S, y ∉ Z → ¬ G.Adj (v (i + 1)) y := by
      intro y hy hyZ h
      have : i + 1 ≤ i := Nat.le_findGreatest (P := Out) hi1.le ⟨by omega, hi1, y, hy, hyZ, h⟩
      omega
    -- colour the outside, and `v (i + 1)` like `w`
    obtain ⟨c, hc1, hc2⟩ : ∃ c, IsListColoring G (S \ Z) (fun _ ↦ R) c := by
      refine exists_coloring_of_degenerate _ (fun A hA hne ↦ ?_) fun _ ↦ ?_
      · obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hS.2 A (hA.trans Finset.sdiff_subset) hne fun h ↦ by
          obtain ⟨z, hz⟩ := hZne
          exact (Finset.mem_sdiff.1 (hA (h ▸ hZS hz))).2 hz
        have hxS := (Finset.mem_sdiff.1 (hA hx)).1
        refine ⟨x, hx, ?_⟩
        rw [← hdeg x hxS]
        exact Finset.card_lt_card ⟨nb_mono (hA.trans Finset.sdiff_subset), fun hsub ↦
          hyA (mem_nb.1 (hsub (mem_nb.2 ⟨hy, hxy⟩))).1⟩
      · obtain ⟨r, -⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
        exact ⟨r⟩
    let p := v (i + 1)
    have hpZ : p ∈ Z := (hZ hi1).2 (by omega)
    have hwp : w ≠ p := fun h ↦ hwZ (h ▸ hpZ)
    have hT : Conn G (Z.erase p) := by
      have hA : Conn G ((Finset.Ico j (i + 1)).image v) :=
        conn_image_Ico (by omega) fun i _ hi ↦ hadj i (by omega)
      have hmem : ∀ y, y ∈ Z.erase p ↔ y ∈ (Finset.Ico j (i + 1)).image v ∨
          y ∈ (Finset.Ico (i + 2) k).image v := by
        intro y
        simp only [Finset.mem_erase, Z, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨hne, l, hl, rfl⟩
          have : l ≠ i + 1 := fun h ↦ hne (by rw [h])
          rcases Nat.lt_or_ge l (i + 1) with h | h
          · exact Or.inl ⟨l, ⟨hl.1, h⟩, rfl⟩
          · exact Or.inr ⟨l, ⟨by omega, hl.2⟩, rfl⟩
        · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
          · exact ⟨fun h ↦ absurd (hinj' (i := l) (by omega) hi1 h) (by omega),
              l, ⟨hl.1, by omega⟩, rfl⟩
          · exact ⟨fun h ↦ absurd (hinj' (i := l) (by omega) hi1 h) (by omega),
              l, ⟨by omega, hl.2⟩, rfl⟩
      by_cases h2 : i + 2 < k
      · have hB : Conn G ((Finset.Ico (i + 2) k).image v) :=
          conn_image_Ico h2 fun i _ hi ↦ hadj i (by omega)
        have := hA.union hB (x := v j) (y := v (k - 1))
          (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
          (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) (Or.inr hjadj.symm)
        convert this using 1
        ext y
        rw [hmem, Finset.mem_union]
      · convert hA using 1
        ext y
        rw [hmem, Finset.Ico_eq_empty h2]
        simp
    have hun : insert p (S \ Z) ∪ Z.erase p = S := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ((rfl | h) | h)
        exacts [hZS hpZ, h.1, hZS h.2]
      · intro hy
        by_cases h1 : y = p
        · exact Or.inl (Or.inl h1)
        by_cases h2 : y ∈ Z
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Or.inr ⟨hy, h2⟩)
    have hwS : w ∈ S \ Z := Finset.mem_sdiff.2 ⟨hw, hwZ⟩
    have hupd : ∀ y ∈ S \ Z, Function.update c p (c w) y = c y := by
      intro y hy
      rw [Function.update_of_ne]
      rintro rfl
      exact (Finset.mem_sdiff.1 hy).2 hpZ
    have hiZ : v i ∈ Z.erase p :=
      Finset.mem_erase.2 ⟨fun h ↦ absurd (hinj' hik hi1 h) (by omega), (hZ hik).2 hji⟩
    rw [← hun]
    refine exists_coloring_of_extend (c := Function.update c p (c w)) hT ?_ ?_ ⟨?_, ?_⟩ (x := v i)
      (y := w) (z := p) hiZ (Finset.mem_insert_of_mem hwS) (Finset.mem_insert_self _ _) hwp hiw
      (hadj i hi1) ?_
    · intro x hx
      rw [hun]
      exact (hdeg x (hZS (Finset.mem_of_mem_erase hx))).le
    · rw [Finset.disjoint_left]
      intro y hy hy2
      rcases Finset.mem_insert.1 hy with rfl | h
      · exact (Finset.mem_erase.1 hy2).1 rfl
      · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_of_mem_erase hy2)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · simpa using hc1 w hwS
      · rw [hupd x h]
        exact hc1 x h
    · intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | h <;> rcases Finset.mem_insert.1 hy with rfl | h'
      · exact absurd hxy G.irrefl
      · exact absurd hxy (hi1Out y (Finset.mem_sdiff.1 h').1 (Finset.mem_sdiff.1 h').2)
      · exact absurd hxy.symm (hi1Out x (Finset.mem_sdiff.1 h).1 (Finset.mem_sdiff.1 h).2)
      · rw [hupd x h, hupd y h']
        exact hc2 x h y h' hxy
    · rw [hupd w hwS, Function.update_self]

end GraphCity.ListColoring
