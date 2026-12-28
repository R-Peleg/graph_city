/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.BigFamily
import GraphCity.Coloring.Selector

/-!
# Selectors at level four with extra colours

Let `G` be a connected graph which is not `4`-colourable. Then `K_4 ^ G` need not be `4`-colourable:
this is the failure of Hedetniemi's conjecture for four colours. We show that nevertheless `G`
has a selector at level `4` with finitely many *extra* colours, provided that no independent set
separates two odd cycles of `G` (`hasSelector_four`).

By `HasSelector.join_top`, extra colours can be traded for cone vertices. So for large `j` the join
`G ∨ K_j` has a selector at level `4 + j`, and `K_{4+j} ^ (G ∨ K_j)` is `(4 + j)`-colourable.

## Proof

Take a big family `D` which contains every vertex set or its complement, and the complements of all
small sets (`BigFamily.lean`). Give `f` the value it takes on a member of `D`, if it is constant on
one. Two such values never conflict, as members of `D` are joined by an edge. Otherwise give `f` an
extra colour which records the partition of `V` into the level sets of `f`, and the order of the
values.

If co-proper maps `f`, `g` with at most four values in total get the same extra colour, they have
the same level sets, taken with the same order. There are at least three level sets. If there are
four, then `f = g`, so `f` is a proper `4`-colouring. If there are three, then `f` and `g` share at
least two values. Hence either two level sets are independent, or one is independent and there is
no edge between the other two, or one has no edge to the others. In each case one of the level sets
is in `D`, or `G` is not connected.
-/

namespace GraphCity.Selector

open SimpleGraph BigFamily

variable {V : Type*} {G : SimpleGraph V}

/-- No independent set separates two odd cycles: if `V = I ∪ A ∪ B`, where `I` is independent and
there are no edges between the disjoint sets `A` and `B`, then `A` or `B` induces a bipartite
graph. -/
def Unseparated (G : SimpleGraph V) : Prop :=
  ∀ I A B : Set V, (∀ v, v ∈ I ∨ v ∈ A ∨ v ∈ B) → Disjoint A B →
    (∀ ⦃x y⦄, x ∈ I → y ∈ I → ¬ G.Adj x y) → (∀ ⦃x y⦄, x ∈ A → y ∈ B → ¬ G.Adj x y) →
      Bip G A ∨ Bip G B

section rank

variable {N : ℕ}

/-- The number of elements of `S` below `c`, cut off at `3`. -/
def rk (S : Finset (Fin N)) (c : Fin N) : Fin 4 := ⟨min (S.filter (· < c)).card 3, by omega⟩

theorem rk_lt_rk {S : Finset (Fin N)} (hS : S.card ≤ 4) {c d : Fin N} (hc : c ∈ S) (hd : d ∈ S)
    (hcd : c < d) : rk S c < rk S d := by
  have h1 : (S.filter (· < c)).card < (S.filter (· < d)).card := by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, by simp [hc, hcd], by simp⟩)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hcd⟩
  have h2 : (S.filter (· < d)).card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
      ⟨d, hd, by simp⟩)
  change min (S.filter (· < c)).card 3 < min (S.filter (· < d)).card 3
  omega

theorem rk_lt_rk_iff {S : Finset (Fin N)} (hS : S.card ≤ 4) {c d : Fin N} (hc : c ∈ S)
    (hd : d ∈ S) : rk S c < rk S d ↔ c < d := by
  refine ⟨fun h ↦ ?_, rk_lt_rk hS hc hd⟩
  rcases lt_trichotomy c d with h1 | h1 | h1
  · exact h1
  · exact absurd h (h1 ▸ lt_irrefl _)
  · exact absurd h (rk_lt_rk hS hd hc h1).asymm

end rank

/-- Without a level set in `D`, two co-proper maps to four colours do not have the same ordered
level sets. -/
theorem false_of_same_order {D : Set (Set V)} (hD : IsBigFamily G D)
    (hult : ∀ X, X ∈ D ∨ Xᶜ ∈ D) (hsmall : ∀ X, IsSmall G X → Xᶜ ∈ D) (hG : G.Connected)
    (h4 : ¬ G.Colorable 4) (hsep : Unseparated G) {f g : V → Fin 4}
    (hfg : ∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) (hord : ∀ u v, f u < f v ↔ g u < g v)
    (hf : ∀ c, {v | f v = c} ∉ D) : False := by
  have heq : ∀ u v, f u = f v ↔ g u = g v := by
    intro u v
    have h1 := hord u v
    have h2 := hord v u
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, h1, h2]
  have htwo : ∀ a b, ∃ v, f v ≠ a ∧ f v ≠ b := by
    intro a b
    by_contra hne
    push Not at hne
    exact hf b (hD.mono ((hult _).resolve_left (hf a)) fun v hv ↦ hne v hv)
  -- three vertices with increasing values
  obtain ⟨x, y, z, hxy, hyz⟩ : ∃ x y z, f x < f y ∧ f y < f z := by
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨v₁, h1, -⟩ := htwo (f v₀) (f v₀)
    obtain ⟨v₂, h2, h3⟩ := htwo (f v₀) (f v₁)
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h3 with h3 | h3
    · exact ⟨v₂, v₁, v₀, h3, h1⟩
    · exact ⟨v₁, v₂, v₀, h3, h2⟩
    · exact absurd (h3.trans h1) h2.asymm
    · exact ⟨v₁, v₀, v₂, h1, h2⟩
    · exact ⟨v₂, v₀, v₁, h2, h1⟩
    · exact absurd (h1.trans h3) h2.asymm
    · exact ⟨v₀, v₂, v₁, h2, h3⟩
    · exact ⟨v₀, v₁, v₂, h1, h3⟩
  have hxy' := (hord x y).1 hxy
  have hyz' := (hord y z).1 hyz
  by_cases hw : ∃ w, f w ≠ f x ∧ f w ≠ f y ∧ f w ≠ f z
  · -- all four values occur, so `f = g`
    obtain ⟨w, hwx, hwy, hwz⟩ := hw
    have hsurj : ∀ c, ∃ v, f v = c := by
      intro c
      have : c = f x ∨ c = f y ∨ c = f z ∨ c = f w := by
        rw [Fin.lt_def] at hxy hyz
        simp only [ne_eq, Fin.ext_iff] at hwx hwy hwz ⊢
        omega
      rcases this with h | h | h | h
      exacts [⟨x, h.symm⟩, ⟨y, h.symm⟩, ⟨z, h.symm⟩, ⟨w, h.symm⟩]
    choose s hs using hsurj
    have hmono : ∀ c d, c < d → g (s c) < g (s d) := fun c d hcd ↦
      (hord _ _).1 (by rw [hs, hs]; exact hcd)
    have hid : ∀ c, g (s c) = c := by
      have h01 := hmono 0 1 (by decide)
      have h12 := hmono 1 2 (by decide)
      have h23 := hmono 2 3 (by decide)
      rw [Fin.lt_def] at h01 h12 h23
      have h3 := (g (s 3)).2
      have hc : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
      intro c
      rcases hc c with rfl | rfl | rfl | rfl
      · exact Fin.ext (by change (g (s 0)).val = 0; omega)
      · exact Fin.ext (by change (g (s 1)).val = 1; omega)
      · exact Fin.ext (by change (g (s 2)).val = 2; omega)
      · exact Fin.ext (by change (g (s 3)).val = 3; omega)
    have hgf : ∀ v, g v = f v := fun v ↦ by
      rw [← hid (f v), heq v (s (f v)) |>.1 (hs _).symm]
    exact h4 ⟨Coloring.mk f fun {u v} huv he ↦ hfg huv (he.trans (hgf v).symm)⟩
  · -- exactly three values occur
    have hall : ∀ v, f v = f x ∨ f v = f y ∨ f v = f z := by
      intro v
      by_contra hne
      push Not at hne
      exact hw ⟨v, hne⟩
    -- a common value of `f` on one level set and `g` on another excludes edges between them
    have hnt : ∀ {p q : V}, f p = g q → ∀ ⦃u v⦄, u ∈ {v | f v = f p} → v ∈ {v | f v = f q} →
        ¬ G.Adj u v := by
      intro p q hpq u v hu hv huv
      exact hfg huv ((hu : f u = f p).trans (hpq.trans ((heq v q).1 hv).symm))
    -- two independent level sets
    have two : ∀ {p q r : V}, (∀ v, f v = f p ∨ f v = f q ∨ f v = f r) → f p ≠ f q →
        f p = g p → f q = g q → False := by
      intro p q r hcov hpq hp hq
      refine hf (f r) (hD.mono (hsmall ({v | f v = f p} ∪ {v | f v = f q}) (Or.inl ?_)) ?_)
      · refine ⟨fun v ↦ decide (f v = f p), ?_⟩
        rintro u v (hu | hu) (hv | hv) huv
        · exact absurd huv (hnt hp hu hv)
        · have h1 : f u = f p := hu
          have h2 : f v ≠ f p := fun h ↦ hpq (h.symm.trans hv)
          simp [h1, h2]
        · have h1 : f v = f p := hv
          have h2 : f u ≠ f p := fun h ↦ hpq (h.symm.trans hu)
          simp [h1, h2]
        · exact absurd huv (hnt hq hu hv)
      · intro v hv
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hv
        exact ((hcov v).resolve_left hv.1).resolve_left hv.2
    -- an independent level set separating the other two
    have one : ∀ {p q r : V}, (∀ v, f v = f p ∨ f v = f q ∨ f v = f r) → f q ≠ f r →
        f p = g p → (∀ ⦃u v⦄, u ∈ {v | f v = f q} → v ∈ {v | f v = f r} → ¬ G.Adj u v) →
          False := by
      intro p q r hcov hqr hp hqr'
      have hdis : Disjoint {v | f v = f q} {v | f v = f r} := by
        rw [Set.disjoint_left]
        exact fun v h1 h2 ↦ hqr ((h1 : f v = f q).symm.trans h2)
      have side : ∀ {q r : V}, (∀ v, f v = f p ∨ f v = f q ∨ f v = f r) →
          (∀ ⦃u v⦄, u ∈ {v | f v = f q} → v ∈ {v | f v = f r} → ¬ G.Adj u v) →
            Bip G {v | f v = f r} → False := by
        intro q r hcov hqr hr
        refine hf (f q) (hD.mono (hsmall ({v | f v = f p} ∪ {v | f v = f r})
          (Or.inr ⟨_, _, subset_rfl, hnt hp, hr, ?_⟩)) ?_)
        · rintro v ⟨u, hu, huv⟩
          rcases hcov v with h | h | h
          · exact Or.inl h
          · exact absurd huv.symm (hqr h hu)
          · exact Or.inr h
        · intro v hv
          rw [Set.mem_compl_iff, Set.mem_union, not_or] at hv
          exact ((hcov v).resolve_left hv.1).resolve_right hv.2
      rcases hsep {v | f v = f p} _ _ hcov hdis (hnt hp) hqr' with h | h
      · exact side (fun v ↦ (hcov v).imp id Or.symm) (fun u v hu hv huv ↦ hqr' hv hu huv.symm) h
      · exact side hcov hqr' h
    -- a level set without edges to the other two
    have iso : ∀ {p q r : V}, (∀ v, f v = f p ∨ f v = f q ∨ f v = f r) → f p ≠ f q →
        (∀ ⦃u v⦄, u ∈ {v | f v = f p} → v ∈ {v | f v = f q} → ¬ G.Adj u v) →
        (∀ ⦃u v⦄, u ∈ {v | f v = f p} → v ∈ {v | f v = f r} → ¬ G.Adj u v) → False := by
      intro p q r hcov hpq h1 h2
      obtain ⟨w⟩ := hG.preconnected p q
      have : ∀ {a b : V} (_ : G.Walk a b), f a = f p → f b = f p := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha
          refine ih ?_
          rcases hcov c with h | h | h
          · exact h
          · exact absurd hac (h1 ha h)
          · exact absurd hac (h2 ha h)
      exact hpq (this w rfl).symm
    have hxz := hxy.trans hyz
    have hcases : (f x = g x ∧ f y = g y) ∨ (f x = g x ∧ f z = g z) ∨ (f y = g y ∧ f z = g z) ∨
        (f x = g x ∧ (f y = g z ∨ f z = g y)) ∨ (f z = g z ∧ (f x = g y ∨ f y = g x)) ∨
        (f x = g y ∧ f y = g z) ∨ (f y = g x ∧ f z = g y) := by
      rw [Fin.lt_def] at hxy hyz hxy' hyz'
      simp only [Fin.ext_iff]
      omega
    have sym : ∀ {p q : V}, (∀ ⦃u v⦄, u ∈ {v | f v = f p} → v ∈ {v | f v = f q} →
        ¬ G.Adj u v) → ∀ ⦃u v⦄, u ∈ {v | f v = f q} → v ∈ {v | f v = f p} → ¬ G.Adj u v :=
      fun h u v hu hv huv ↦ h hv hu huv.symm
    have c2 : ∀ v, f v = f x ∨ f v = f z ∨ f v = f y := fun v ↦ (hall v).imp id Or.symm
    have c3 : ∀ v, f v = f y ∨ f v = f z ∨ f v = f x := fun v ↦ by
      rcases hall v with h | h | h <;> simp [h]
    have c4 : ∀ v, f v = f z ∨ f v = f x ∨ f v = f y := fun v ↦ by
      rcases hall v with h | h | h <;> simp [h]
    have c5 : ∀ v, f v = f y ∨ f v = f x ∨ f v = f z := fun v ↦ by
      rcases hall v with h | h | h <;> simp [h]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact two hall hxy.ne h1 h2
    · exact two c2 hxz.ne h1 h2
    · exact two c3 hyz.ne h1 h2
    · exact one hall hyz.ne h1 (hnt h2)
    · exact one hall hyz.ne h1 (sym (hnt h2))
    · exact one c4 hxy.ne h1 (hnt h2)
    · exact one c4 hxy.ne h1 (sym (hnt h2))
    · exact iso c5 hxy.ne' (sym (hnt h1)) (hnt h2)
    · exact iso c5 hxy.ne' (hnt h1) (sym (hnt h2))

/-- **Selectors at level four.** Let `G` be connected and not `4`-colourable, and suppose that no
independent set separates two odd cycles of `G`. Then `G` has a selector at level `4`, with extra
colours in the finite set `V → Fin 4`. -/
theorem hasSelector_four (hG : G.Connected) (h4 : ¬ G.Colorable 4) (hsep : Unseparated G) :
    HasSelector G 4 (V → Fin 4) := fun N ↦ by
  classical
  obtain ⟨D, hD, hult, hsmall⟩ := exists_ultra_of_not_colorable_four h4
  let im : (V → Fin N) → Finset (Fin N) := fun f ↦ Finset.univ.filter fun c ↦ ∃ v, f v = c
  have him : ∀ f v, f v ∈ im f := fun f v ↦ by simp [im]
  let Ψ : (V → Fin N) → Fin N ⊕ (V → Fin 4) := fun f ↦
    if hf : ∃ c, {v | f v = c} ∈ D then .inl hf.choose else .inr fun v ↦ rk (im f) (f v)
  have hΨ : ∀ f, (∃ c, {v | f v = c} ∈ D) → ∃ c, Ψ f = .inl c ∧ {v | f v = c} ∈ D := by
    intro f hf
    exact ⟨_, by simp only [Ψ, hf, dite_true], hf.choose_spec⟩
  have hΨ' : ∀ f, (¬ ∃ c, {v | f v = c} ∈ D) → Ψ f = .inr fun v ↦ rk (im f) (f v) := by
    intro f hf
    simp only [Ψ, hf, dite_false]
  refine ⟨Ψ, fun f c hc ↦ ?_, fun f g S hf hg hS hfg he ↦ ?_⟩
  · by_cases h : ∃ c, {v | f v = c} ∈ D
    · obtain ⟨d, hd, hd'⟩ := hΨ f h
      obtain rfl : d = c := Sum.inl_injective (hd.symm.trans hc)
      obtain ⟨v, hv, -⟩ := hD.inter hd' hd'
      exact ⟨v, hv⟩
    · rw [hΨ' f h] at hc
      exact absurd hc (by simp)
  by_cases h : ∃ c, {v | f v = c} ∈ D <;> by_cases h' : ∃ c, {v | g v = c} ∈ D
  · obtain ⟨c, hc, hc'⟩ := hΨ f h
    obtain ⟨d, hd, hd'⟩ := hΨ g h'
    obtain rfl : c = d := Sum.inl_injective (hc.symm.trans (he.trans hd))
    obtain ⟨u, hu, v, hv, huv⟩ := hD.exists_adj hc' hd'
    exact hfg huv ((hu : f u = c).trans (hv : g v = c).symm)
  · obtain ⟨c, hc, -⟩ := hΨ f h
    rw [hc, hΨ' g h'] at he
    exact absurd he (by simp)
  · obtain ⟨c, hc, -⟩ := hΨ g h'
    rw [hc, hΨ' f h] at he
    exact absurd he (by simp)
  · -- transport to the palette `Fin 4`
    rw [hΨ' f h, hΨ' g h'] at he
    have he : ∀ v, rk (im f) (f v) = rk (im g) (g v) := congrFun (Sum.inr_injective he)
    have hcard : ∀ f : V → Fin N, (∀ v, f v ∈ S) → (im f).card ≤ 4 := by
      intro f hf
      refine (Finset.card_le_card fun c hc ↦ ?_).trans hS
      obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 hc).2
      exact hf v
    have hinj : ∀ c ∈ S, ∀ d ∈ S, rk S c = rk S d → c = d := by
      intro c hc d hd hcd
      rcases lt_trichotomy c d with h | h | h
      · exact absurd hcd (rk_lt_rk hS hc hd h).ne
      · exact h
      · exact absurd hcd (rk_lt_rk hS hd hc h).ne'
    refine false_of_same_order hD hult hsmall hG h4 hsep (f := fun v ↦ rk S (f v))
      (g := fun v ↦ rk S (g v)) (fun u v huv he ↦ hfg huv (hinj _ (hf u) _ (hg v) he))
      (fun u v ↦ ?_) fun c hc ↦ ?_
    · rw [rk_lt_rk_iff hS (hf u) (hf v), rk_lt_rk_iff hS (hg u) (hg v),
        ← rk_lt_rk_iff (hcard f hf) (him f u) (him f v), he, he,
        rk_lt_rk_iff (hcard g hg) (him g u) (him g v)]
    · obtain ⟨v, hv, -⟩ := hD.inter hc hc
      refine h ⟨f v, hD.mono hc fun u hu ↦ ?_⟩
      exact hinj _ (hf u) _ (hf v) ((hu : rk S (f u) = c).trans (hv : rk S (f v) = c).symm)

end GraphCity.Selector
