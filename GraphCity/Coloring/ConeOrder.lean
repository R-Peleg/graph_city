/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeCode
import GraphCity.Combinatorics.RandomOrder
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Codes from random orders

Let `G` have `w` vertices and `χ(G) > n`. We show that `K_{n + j} ^ (G ∨ K_j)` is
`(n + j)`-colourable if `w (w + n) L ≤ j`, where `n + j < 2 ^ L`
(`colorGraph_join_top_colorable_of_order`). So about `w ^ 2 log w` cone vertices are enough.

## Proof

Let `f : V → S`, where `S` is a set of `n` colours. For a vertex `u` let `B(u)` be the set of the
colours in `S` which are not used by `f` on the neighbours of `u`. We say that `u` and a linear
order `σ` of all colours *serve* `(f, S)` if `f(u)` is larger than all elements of `B(u)`.

*(a) If `f`, `g` are co-proper with values in `S ∩ T`, then no `(u, σ)` serves both `(f, S)` and
`(g, T)`.* The colour `g(u)` is in `S`, and it is not used by `f` on the neighbours of `u`. So
`g(u) ∈ B(u)` and `g(u) < f(u)`. By symmetry `f(u) < g(u)`.

*(b) There is a nonempty set `D` of vertices such that every `u ∈ D` has a neighbour of the same
colour, and `|B(u)| < |D|`.* Otherwise the sets `B(u)`, for the vertices `u` which have a neighbour
of the same colour, satisfy Hall's condition. Change the colours of these vertices `u` to distinct
elements of `B(u)`. This gives a proper colouring with colours in `S`, a contradiction.

*(c) A random pair `(u, σ)` serves `(f, S)` with probability at least `1 / w`.* If `u ∈ D`, then
`f(u) ∉ B(u)`, and `f(u)` is the maximum of `B(u) ∪ {f(u)}` with probability at least `1 / |D|`. The
vertex `u` is in `D` with probability `|D| / w`.

There are less than `2 ^ ((w + n) L)` pairs `(f, S)`. By the greedy bound, `w (w + n) L` pairs
`(u, σ)` serve all of them. These are the codes. The use of maxima in random orders is similar to
the bound of Z. Füredi and J. Kahn for the dimension of partial orders (Order 3 (1986) 15–20).
-/

namespace GraphCity.ConeCode

open SimpleGraph Exponential Join Finset

variable {V : Type*} {G : SimpleGraph V} {n j N : ℕ}

open Classical in
/-- The colours in `S` which are not used on the neighbours of `u`. -/
noncomputable def missing (G : SimpleGraph V) (f : V → Fin N) (S : Finset (Fin N)) (u : V) :
    Finset (Fin N) := S.filter fun c ↦ ∀ v, G.Adj u v → f v ≠ c

theorem mem_missing {f : V → Fin N} {S : Finset (Fin N)} {u : V} {c : Fin N} :
    c ∈ missing G f S u ↔ c ∈ S ∧ ∀ v, G.Adj u v → f v ≠ c := by simp [missing]

/-- `(u, σ)` serves `(f, S)`. -/
def Serves (G : SimpleGraph V) (f : V → Fin N) (S : Finset (Fin N))
    (p : V × Equiv.Perm (Fin N)) : Prop :=
  ∀ c ∈ missing G f S p.1, p.2 c < p.2 (f p.1)

theorem Serves.not_serves {f g : V → Fin N} {S T : Finset (Fin N)} {p : V × Equiv.Perm (Fin N)}
    (hf : ∀ v, f v ∈ T) (hg : ∀ v, g v ∈ S) (h : ∀ ⦃u v⦄, G.Adj u v → f u ≠ g v)
    (h1 : Serves G f S p) : ¬ Serves G g T p := fun h2 ↦
  lt_asymm (h1 _ (mem_missing.2 ⟨hg _, fun _ huv ↦ h huv.symm⟩))
    (h2 _ (mem_missing.2 ⟨hf _, fun _ huv ↦ (h huv).symm⟩))

/-- Many vertices with a neighbour of the same colour miss only few colours. -/
theorem exists_card_missing_lt {f : V → Fin N} {S : Finset (Fin N)}
    (hG : ¬ G.Colorable S.card) (hf : ∀ v, f v ∈ S) : ∃ D : Finset V, D.Nonempty ∧
      ∀ u ∈ D, f u ∉ missing G f S u ∧ (missing G f S u).card < D.card := by
  classical
  by_contra hne
  push Not at hne
  let M := {u // f u ∉ missing G f S u}
  obtain ⟨g, hg, hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun u : M ↦ missing G f S u.1).1 fun Y ↦ by
      rcases Y.eq_empty_or_nonempty with rfl | hY
      · simp
      obtain ⟨u, hu, h⟩ := hne (Y.map (Function.Embedding.subtype _)) (hY.map)
      obtain ⟨u, huY, rfl⟩ := mem_map.1 hu
      rw [card_map] at h
      exact (h u.2).trans (card_le_card (subset_biUnion_of_mem (fun u : M ↦ missing G f S u.1) huY))
  let c : V → S := fun v ↦ if hv : f v ∉ missing G f S v then
    ⟨g ⟨v, hv⟩, (mem_missing.1 (hg' ⟨v, hv⟩)).1⟩ else ⟨f v, hf v⟩
  refine hG ?_
  rw [← Fintype.card_coe S]
  refine (Coloring.mk c fun {u v} huv he ↦ ?_).colorable
  have he := congrArg Subtype.val he
  by_cases hu : f u ∉ missing G f S u <;> by_cases hv : f v ∉ missing G f S v <;>
    simp only [c, hu, hv, not_false_eq_true, dite_true, dite_false] at he
  · exact huv.ne (congrArg Subtype.val (hg he) :)
  · exact (mem_missing.1 (hg' ⟨u, hu⟩)).2 v huv he.symm
  · exact (mem_missing.1 (hg' ⟨v, hv⟩)).2 u huv.symm he
  · exact (mem_missing.1 (not_not.1 hu)).2 v huv he.symm

open Classical in
/-- A random pair serves `(f, S)` with probability at least `1 / |V|`. -/
theorem card_perm_le_card_serves [Fintype V] {f : V → Fin N} {S : Finset (Fin N)}
    (hG : ¬ G.Colorable S.card) (hf : ∀ v, f v ∈ S) :
    Fintype.card (Equiv.Perm (Fin N)) ≤ (univ.filter (Serves G f S)).card := by
  obtain ⟨D, hD, h⟩ := exists_card_missing_lt hG hf
  let good : V → Finset (Equiv.Perm (Fin N)) := fun u ↦
    univ.filter fun σ ↦ ∀ c ∈ missing G f S u, σ c < σ (f u)
  have h1 : ∀ u ∈ D, Fintype.card (Equiv.Perm (Fin N)) ≤ D.card * (good u).card := fun u hu ↦
    (RandomOrder.factorial_le_mul_card_max (h u hu).1).trans
      (Nat.mul_le_mul_right _ (h u hu).2)
  have h2 := card_nsmul_le_sum D (fun u ↦ D.card * (good u).card) _ h1
  rw [smul_eq_mul, ← mul_sum] at h2
  refine (Nat.le_of_mul_le_mul_left h2 (card_pos.2 hD)).trans ?_
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p ↦ (p.1, p.2)) ?_ ?_
  · rintro ⟨u, σ⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, good, mem_filter, mem_univ, true_and] at hp
    simpa [Serves] using hp.2
  · rintro ⟨u, σ⟩ _ ⟨u', σ'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl

/-- **Quadratically many cone vertices.** If `G` is not `n`-colourable and
`|V(G)| (|V(G)| + n) L ≤ j`, where `n + j < 2 ^ L`, then `K_{n + j} ^ (G ∨ K_j)` is
`(n + j)`-colourable. -/
theorem colorGraph_join_top_colorable_of_order [Fintype V] (hG : ¬ G.Colorable n) {L : ℕ}
    (hL : n + j < 2 ^ L) (hj : Fintype.card V * ((Fintype.card V + n) * L) ≤ j) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  obtain ⟨v₀⟩ := id hV
  have hw : 0 < Fintype.card V := Fintype.card_pos
  let X := {p : (V → Fin (n + j)) × Finset (Fin (n + j)) // p.2.card = n ∧ ∀ v, p.1 v ∈ p.2}
  have hX : Fintype.card X < 2 ^ ((Fintype.card V + n) * L) := by
    let P := (V → Fin (n + j)) × {S : Finset (Fin (n + j)) // S.card = n}
    have h1 : Fintype.card X ≤ Fintype.card P := Fintype.card_le_of_injective
      (fun p ↦ (p.1.1, ⟨p.1.2, p.2.1⟩)) fun p q h ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Subtype.ext (Prod.ext h1 (congrArg Subtype.val h2))
    have h2 : Fintype.card P ≤ (n + j) ^ Fintype.card V * (n + j) ^ n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset_len,
        Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    calc Fintype.card X ≤ (n + j) ^ Fintype.card V * (n + j) ^ n := h1.trans h2
      _ = (n + j) ^ (Fintype.card V + n) := (pow_add _ _ _).symm
      _ < (2 ^ L) ^ (Fintype.card V + n) := Nat.pow_lt_pow_left hL (by omega)
      _ = 2 ^ ((Fintype.card V + n) * L) := by rw [← pow_mul, mul_comm]
  obtain ⟨F, hF⟩ := RandomOrder.exists_cover (X := X) (Ω := V × Equiv.Perm (Fin (n + j)))
    (R := fun p ω ↦ Serves G p.1.1 p.1.2 ω) hw (fun p ↦ by
      rw [Fintype.card_prod]
      refine Nat.mul_le_mul_left _ ((card_perm_le_card_serves (f := p.1.1) (S := p.1.2)
        (by rw [p.2.1]; exact hG) p.2.2).trans_eq ?_)
      congr!) hX
  let code : (V → Fin (n + j)) → Finset (Fin (n + j)) → Fin (n + j) ⊕ Fin j := fun f S ↦
    if h : S.card = n ∧ ∀ v, f v ∈ S then .inr (Fin.castLE hj (hF ⟨(f, S), h⟩).choose)
    else .inl (f v₀)
  refine colorGraph_join_top_colorable code (fun f S c h ↦ ?_) fun f g S T hS hT hf hg hfg he ↦ ?_
  · by_cases hfS : S.card = n ∧ ∀ v, f v ∈ S
    · simp [code, hfS] at h
    · simp only [code, hfS, dite_false, Sum.inl.injEq] at h
      exact ⟨v₀, h⟩
  · have hfS : S.card = n ∧ ∀ v, f v ∈ S := ⟨hS, fun v ↦ (hf v).1⟩
    have hgT : T.card = n ∧ ∀ v, g v ∈ T := ⟨hT, fun v ↦ (hg v).2⟩
    simp only [code, hfS, hgT, implies_true, and_self, dite_true, Sum.inr.injEq,
      Fin.castLE_inj] at he
    have h1 := (hF ⟨(f, S), hfS⟩).choose_spec
    have h2 := (hF ⟨(g, T), hgT⟩).choose_spec
    rw [← he] at h2
    exact h1.not_serves (fun v ↦ (hf v).2) (fun v ↦ (hg v).1) hfg h2

end GraphCity.ConeCode
