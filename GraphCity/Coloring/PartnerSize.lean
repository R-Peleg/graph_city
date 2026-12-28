/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.CoverOrder
import GraphCity.Coloring.LocalBlocks
import GraphCity.Constructions.HajosSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The size of a partner in a counterexample to Hedetniemi's conjecture

Let `G` have `n` vertices and `χ(G) > q ≥ 2`, and assume that some product `G × H` with `χ(H) > q`
is `q`-colourable. Then we can take `H = K_q ^ G`, which has `q ^ n` vertices. We show that for
fixed `q` there is an exponentially smaller choice (`exists_small_partner`): there is a graph `H`
with `χ(H) = q + 1`, at most `c ^ n` vertices, and `q`-colourable `G × H`, where

  `c = q (1 - (q - 1) / q ^ (q - 1)) ^ (1 / (q (2 q - 1))) < q`.

## Proof

*Reduction.* We can replace `G` by an induced subgraph `G'` with a homomorphism `G → G'`. If `G'` is
as small as possible, then no homomorphism `G' → G'` misses a vertex. Hence every vertex of `G'` has
at least two neighbours: a vertex without neighbours can be mapped anywhere, a vertex `v` with a
single neighbour `y` can be mapped to another neighbour of `y`, and an edge which is a component can
be mapped to another edge, since `G'` is not `2`-colourable.

*Fewer colourings.* By `exists_packing` there are `s ≥ n / (q (2 q - 1))` disjoint blocks in `G'`.
The number of maps `f : V → Fin q` which are not bad for any block is at most
`q ^ n (1 - (q - 1) / q ^ (q - 1)) ^ s`. We claim that the subgraph of `K_q ^ G` induced on these
`f` is not `q`-colourable. If `f` is bad for a star block, then `f` has no neighbour in `K_q ^ G`:
such a neighbour `g` would need a colour for the common neighbour of the block. For any other `f`,
change `f v` for all fold blocks `(v, Z)` for which `f` is constant on `Z`, to this constant.
Neighbours of `f` are also neighbours of the new map, because each neighbour of `v` has a neighbour
in `Z`. So this is a homomorphism from `K_q ^ G`, without its isolated vertices, to the subgraph.

*Covers.* The same `s` blocks give the same bound for the number of live minimal covers of
`GraphCity/Coloring/CoverOrder.lean` (`ncard_liveCovers_le`): each of them consists of the closures
of the colour classes of one of these maps `f`.

## References

* https://github.com/elazarg/fresh, `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`,
  Section 3. These notes were written by a language model. The proof there uses trees and has the
  constant `(q - 1) / (2 q ^ (q - 1))` and the exponent `1 / ((q + 1) (2 q - 1))`.
-/

namespace GraphCity.Persistence

open Finset SimpleGraph Categorical Exponential LocalPatterns

variable {V : Type*} {G : SimpleGraph V} {q : ℕ} {B : Finset (Block V)}

/-! ### Fewer colourings -/

theorem IsPacking.eq_of_mem (hB : IsPacking G q B) {b c : Block V} (hb : b ∈ B) (hc : c ∈ B) {v : V}
    (hvb : v ∈ b.supp) (hvc : v ∈ c.supp) : b = c := by
  by_contra hne
  exact Finset.disjoint_left.1 (hB.2 hb hc hne) hvb hvc

open Classical in
/-- Change the colour of `v` for all fold blocks `(v, Z)` for which `f` is constant on `Z`. -/
noncomputable def normalize (B : Finset (Block V)) (f : V → Fin q) : V → Fin q := fun v ↦
  if h : ∃ i Z, (some v, Z) ∈ B ∧ ∀ z ∈ Z, f z = i then h.choose else f v

theorem normalize_eq (hB : IsPacking G q B) {f : V → Fin q} {v : V} {Z : Finset V}
    (hb : (some v, Z) ∈ B) {i : Fin q} (hi : ∀ z ∈ Z, f z = i) : normalize B f v = i := by
  classical
  have h : ∃ i Z, (some v, Z) ∈ B ∧ ∀ z ∈ Z, f z = i := ⟨i, Z, hb, hi⟩
  rw [normalize, dif_pos h]
  obtain ⟨Z', hZ', hi'⟩ := h.choose_spec
  have h1 : ((some v, Z') : Block V) = (some v, Z) :=
    hB.eq_of_mem hZ' hb (mem_insert_self _ _) (mem_insert_self _ _)
  obtain ⟨z, hz⟩ := (hB.1 _ hb).2.1
  have h2 : Z' = Z := (Prod.ext_iff.1 h1).2
  exact (hi' z (h2.symm ▸ hz)).symm.trans (hi z hz)

theorem normalize_cases (B : Finset (Block V)) (f : V → Fin q) (v : V) : normalize B f v = f v ∨
    ∃ Z, (some v, Z) ∈ B ∧ ∀ z ∈ Z, f z = normalize B f v := by
  classical
  by_cases h : ∃ i Z, (some v, Z) ∈ B ∧ ∀ z ∈ Z, f z = i
  · refine .inr ?_
    rw [normalize, dif_pos h]
    exact h.choose_spec
  · exact .inl (dif_neg h)

/-- After normalizing, no fold block is bad. -/
theorem not_bad_normalize (hB : IsPacking G q B) (f : V → Fin q) {v : V} {Z : Finset V}
    (hb : (some v, Z) ∈ B) : ¬ Block.Bad (some v, Z) (normalize B f) := by
  classical
  rintro ⟨i, h1, h2⟩
  refine h2 (normalize_eq hB hb fun z hz ↦ ?_)
  rcases normalize_cases B f z with h | ⟨Z', hZ', -⟩
  · rw [← h]; exact h1 z hz
  · have h3 : ((some z, Z') : Block V) = (some v, Z) :=
      hB.eq_of_mem hZ' hb (mem_insert_self _ _) (mem_insert_of_mem hz)
    have h4 : z = v := Option.some_injective _ (Prod.ext_iff.1 h3).1
    exact absurd (h4 ▸ hz) (hB.1 _ hb).1

theorem coproper_normalize (hB : IsPacking G q B) {f g : V → Fin q}
    (h : Coproper (completeGraph (Fin q)) G f g) :
    Coproper (completeGraph (Fin q)) G (normalize B f) g := by
  intro v y hvy
  rcases normalize_cases B f v with h1 | ⟨Z, hZ, h1⟩
  · rw [h1]; exact h hvy
  · obtain ⟨z, hz, hzy⟩ := (hB.1 _ hZ).2.2.2 y hvy
    rw [← h1 z hz]
    exact h hzy

/-- The maps which are not bad for any block. -/
def goodMaps (B : Finset (Block V)) (q : ℕ) : Set (V → Fin q) := {f | ∀ b ∈ B, ¬ b.Bad f}

theorem normalize_mem_goodMaps (hB : IsPacking G q B) {f g : V → Fin q}
    (h : Coproper (completeGraph (Fin q)) G f g) : normalize B f ∈ goodMaps B q := by
  rintro ⟨_ | v, Z⟩ hb
  · intro hbad
    obtain ⟨-, y, hy⟩ := hB.1 _ hb
    obtain ⟨x, hx, hxy⟩ := hbad (g y)
    exact coproper_normalize hB h (hy x hx) hxy
  · exact not_bad_normalize hB f hb

/-- It is enough to colour the maps which are not bad for any block. -/
theorem colorable_of_goodMaps (hq : 0 < q) (hG : ¬ G.Colorable q) (hB : IsPacking G q B)
    (h : ((colorGraph q G).induce (goodMaps B q)).Colorable q) : (colorGraph q G).Colorable q := by
  classical
  have he : IsEmpty (G →g completeGraph (Fin q)) := isEmpty_hom_iff.2 hG
  obtain ⟨ψ⟩ := h
  refine ⟨Coloring.mk (fun f ↦ if hf : normalize B f ∈ goodMaps B q then ψ ⟨normalize B f, hf⟩
    else ⟨0, hq⟩) fun {f g} hfg ↦ ?_⟩
  have h1 := adj_iff_coproper.1 hfg
  have hf := normalize_mem_goodMaps hB h1
  have hg := normalize_mem_goodMaps hB h1.symm
  simp only [hf, hg, dite_true]
  exact ψ.valid (v := ⟨_, hf⟩) (w := ⟨_, hg⟩)
    (adj_iff_coproper.2 (coproper_normalize hB (coproper_normalize hB h1.symm).symm))

theorem ncard_goodMaps_le [Fintype V] (hq : 0 < q) (hB : IsPacking G q B) :
    ((goodMaps B q).ncard : ℝ) ≤
      q ^ Fintype.card V * (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ^ B.card := by
  classical
  have h1 : ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) ≤ 1 := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [div_le_one (by positivity)]
    rcases Nat.lt_or_ge q 2 with h | h
    · obtain rfl : q = 1 := by omega
      simp
    · have h2 : q - 1 ≤ q ^ (q - 1) :=
        (Nat.sub_le _ _).trans (Nat.le_self_pow (by omega) q)
      exact_mod_cast h2
  have h2 := card_avoid_le (V := V) (K := Fin q) B Block.supp (fun b f ↦ b.Bad f)
    (fun b _ f g hfg h ↦ Block.bad_congr hfg h) hB.2 h1
    fun b hb ↦ (hB.1 b hb).le_card_bad hq
  have h3 : (goodMaps B q).ncard = (univ.filter fun f : V → Fin q ↦ ∀ b ∈ B, ¬ b.Bad f).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [goodMaps]
  rw [h3]
  simpa using h2

/-- The number of live minimal covers has the same bound. -/
theorem ncard_liveCovers_le [Fintype V] (hq : 0 < q) (hB : IsPacking G q B) :
    ((liveCovers G q).ncard : ℝ) ≤
      q ^ Fintype.card V * (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ^ B.card := by
  classical
  refine le_trans (Nat.cast_le.2 ?_) (ncard_goodMaps_le hq hB)
  let cl : (V → Fin q) → Fin q → Set V := fun f i ↦ opp G (opp G {v | f v = i})
  have key : ∀ A ∈ liveCovers G q, ∃ f ∈ goodMaps B q, cl f = A := by
    rintro A ⟨hA, hlive⟩
    choose κ hκ using hA.1.covers
    have h1 : ∀ v, v ∈ A (normalize B κ v) := by
      intro v
      rcases normalize_cases B κ v with h | ⟨Z, hZ, h⟩
      · rw [h]; exact hκ v
      · rw [← hA.1.closed]
        intro a ha hav
        obtain ⟨z, hz, hza⟩ := (hB.1 _ hZ).2.2.2 a hav.symm
        exact ha z (h z hz ▸ hκ z) hza
    refine ⟨normalize B κ, ?_, ?_⟩
    · rintro ⟨_ | v, Z⟩ hb
      · intro hbad
        obtain ⟨-, y, hy⟩ := hB.1 _ hb
        obtain ⟨i, hi⟩ := hlive y
        obtain ⟨x, hx, hxi⟩ := hbad i
        exact hi x (hxi ▸ h1 x) (hy x hx)
      · exact not_bad_normalize hB κ hb
    · have h2 : cl (normalize B κ) ≤ A := fun i ↦ by
        rw [← hA.1.closed i]
        exact opp_anti (opp_anti fun v (hv : _ = i) ↦ hv ▸ h1 v)
      have h3 : IsCover G (cl (normalize B κ)) :=
        ⟨fun i ↦ opp_opp_opp, fun v ↦ ⟨normalize B κ v, subset_opp_opp rfl⟩⟩
      exact h2.antisymm (hA.2 h3 h2)
  have h1 : liveCovers G q ⊆ cl '' goodMaps B q := fun A hA ↦ by
    obtain ⟨f, hf, he⟩ := key A hA
    exact ⟨f, hf, he⟩
  exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-! ### Reduction to graphs in which all vertices have two neighbours -/

/-- A graph which is not `2`-colourable maps to an induced subgraph in which every vertex has at
least two neighbours. -/
theorem exists_reduced [Finite V] (hG : ¬ G.Colorable 2) : ∃ S : Set V,
    Nonempty (G →g G.induce S) ∧ ∀ v : S, ∃ a b, a ≠ b ∧ (G.induce S).Adj v a ∧
      (G.induce S).Adj v b := by
  classical
  obtain ⟨S, ⟨f⟩, hmin⟩ : ∃ S : Set V, Nonempty (G →g G.induce S) ∧
      ∀ T : Set V, Nonempty (G →g G.induce T) → S.ncard ≤ T.ncard := by
    have hne : ∃ n, ∃ S : Set V, Nonempty (G →g G.induce S) ∧ S.ncard = n :=
      ⟨_, Set.univ, ⟨⟨fun v ↦ ⟨v, trivial⟩, fun h ↦ h⟩⟩, rfl⟩
    obtain ⟨S, hS, hc⟩ := Nat.find_spec hne
    exact ⟨S, hS, fun T hT ↦ hc ▸ Nat.find_min' hne ⟨T, hT, rfl⟩⟩
  refine ⟨S, ⟨f⟩, ?_⟩
  have hS2 : ¬ (G.induce S).Colorable 2 := fun h ↦ hG (h.of_hom f)
  -- homomorphisms of the subgraph to itself are surjective
  have key : ∀ (σ : G.induce S →g G.induce S) (v : S), ∃ u, σ u = v := by
    intro σ v
    by_contra hne
    push Not at hne
    have h1 := hmin (S \ {v.1}) ⟨⟨fun x ↦ ⟨(σ (f x)).1, (σ (f x)).2, fun h ↦
      hne _ (Subtype.ext h)⟩, fun h ↦ σ.map_adj (f.map_adj h)⟩⟩
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem v.2 (Set.toFinite S)
    omega
  intro v
  by_contra hne
  push Not at hne
  by_cases hv : ∃ y, (G.induce S).Adj v y
  swap
  · -- `v` has no neighbours
    push Not at hv
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_contra hu
      push Not at hu
      exact hS2 ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦ absurd ((hu a).trans (hu b).symm) hab.ne⟩
    obtain ⟨w, hw⟩ := key ⟨fun x ↦ if x = v then u else x, fun {a b} hab ↦ by
      have ha : a ≠ v := by rintro rfl; exact hv _ hab
      have hb : b ≠ v := by rintro rfl; exact hv _ hab.symm
      simpa [ha, hb] using hab⟩ v
    change (if w = v then u else w) = v at hw
    split_ifs at hw with h
    · exact hu hw
    · exact h hw
  obtain ⟨y, hvy⟩ := hv
  have hv1 : ∀ x, (G.induce S).Adj v x → x = y := fun x hx ↦ by
    by_contra h
    exact hne x y h hx hvy
  by_cases hy : ∃ w, w ≠ v ∧ (G.induce S).Adj y w
  · -- map `v` to another neighbour of `y`
    obtain ⟨u, hu, hyu⟩ := hy
    obtain ⟨w, hw⟩ := key ⟨fun x ↦ if x = v then u else x, fun {a b} hab ↦ by
      by_cases ha : a = v
      · have hb : b ≠ v := fun hb ↦ hab.ne (ha.trans hb.symm)
        have hby := hv1 b (ha ▸ hab)
        simp only [ha, hb, if_true, if_false]
        rw [hby]; exact hyu.symm
      · by_cases hb : b = v
        · have hay := hv1 a (hb ▸ hab.symm)
          simp only [ha, hb, if_true, if_false]
          rw [hay]; exact hyu
        · simpa [ha, hb] using hab⟩ v
    change (if w = v then u else w) = v at hw
    split_ifs at hw with h
    · exact hu hw
    · exact h hw
  · -- `vy` is a component, map it to another edge
    push Not at hy
    obtain ⟨a, b, hab, hav, hay, hbv, hby⟩ : ∃ a b, (G.induce S).Adj a b ∧ a ≠ v ∧ a ≠ y ∧
        b ≠ v ∧ b ≠ y := by
      by_contra hno
      push Not at hno
      refine hS2 ⟨Coloring.mk (fun x ↦ if x = v then (0 : Fin 2) else 1) fun {a b} hab he ↦ ?_⟩
      have h1 : a ≠ v := by
        intro h
        have hb : b ≠ v := fun hb ↦ hab.ne (h.trans hb.symm)
        simp [h, hb] at he
      have h2 : b ≠ v := by
        intro h
        simp [h, h1] at he
      have h3 : a ≠ y := by
        intro h
        exact hy b h2 (h ▸ hab)
      have h4 := hno a b hab h1 h3 h2
      exact hy a h1 (h4 ▸ hab.symm)
    obtain ⟨w, hw⟩ := key ⟨fun x ↦ if x = v then a else if x = y then b else x, fun {c d} hcd ↦ by
      have hyv : y ≠ v := hvy.ne'
      have hy' : ∀ x, (G.induce S).Adj y x → x = v := fun x hx ↦ by
        by_contra h
        exact hy x h hx
      by_cases hc : c = v
      · have hd := hv1 d (hc ▸ hcd)
        simp only [hc, hd, hyv, if_true, if_false]
        exact hab
      by_cases hc' : c = y
      · have hd := hy' d (hc' ▸ hcd)
        simp only [hc', hd, hyv, if_true, if_false]
        exact hab.symm
      have hd : d ≠ v := fun h ↦ hc' (hv1 c (h ▸ hcd.symm))
      have hd' : d ≠ y := fun h ↦ hc (hy' c (h ▸ hcd.symm))
      simpa [hc, hc', hd, hd'] using hcd⟩ v
    change (if w = v then a else if w = y then b else w) = v at hw
    split_ifs at hw with h h'
    · exact hav hw
    · exact hbv hw
    · exact h hw

/-! ### The bound -/

/-- The base of the exponential bound. -/
noncomputable def base (q : ℕ) : ℝ :=
  q * (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ^ (1 / ((q * (2 * q - 1) : ℕ) : ℝ))

theorem frac_bounds (hq : 2 ≤ q) : 0 < 1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) ∧
    1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) < 1 ∧
      1 ≤ (q : ℝ) * (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : (q : ℝ) ≤ q ^ (q - 1) := by exact_mod_cast Nat.le_self_pow (by omega) q
  have h2 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have h3 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h4 : (q : ℝ) * (((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ≤ ((q - 1 : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
  have h5 : ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact ⟨by linarith, by linarith [show 0 < ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) by positivity], by
    rw [mul_sub, mul_one]; linarith⟩

theorem base_lt (hq : 2 ≤ q) : base q < q := by
  obtain ⟨h1, h2, -⟩ := frac_bounds hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hD : (0 : ℝ) < ((q * (2 * q - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have h3 := Real.rpow_lt_one h1.le h2 (one_div_pos.2 hD)
  calc base q < q * 1 := mul_lt_mul_of_pos_left h3 hq0
    _ = q := mul_one _

theorem one_le_base (hq : 2 ≤ q) : 1 ≤ base q := by
  obtain ⟨h1, h2, h3⟩ := frac_bounds hq
  have hD : (1 : ℝ) ≤ ((q * (2 * q - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
  calc _ = (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h1 h2.le (by
        rw [div_le_one (by linarith)]; exact hD)

theorem le_base_pow (hq : 2 ≤ q) {n s : ℕ} (h : n ≤ q * (2 * q - 1) * s) :
    (q : ℝ) ^ n * (1 - ((q - 1 : ℕ) : ℝ) / q ^ (q - 1)) ^ s ≤ base q ^ n := by
  obtain ⟨h1, h2, -⟩ := frac_bounds hq
  have hD : (0 : ℝ) < ((q * (2 * q - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [base, mul_pow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_natCast _ s]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1 h2.le ?_) (by positivity)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD, mul_comm]
  exact_mod_cast h

theorem critical_colorable_succ {H : SimpleGraph V} (h : HajosSum.IsCritical H q) :
    H.Colorable (q + 1) := by
  classical
  by_cases hE : ∃ v w, H.Adj v w
  swap
  · push Not at hE
    exact ⟨Coloring.mk (fun _ ↦ 0) fun {v w} hvw ↦ absurd hvw (hE v w)⟩
  obtain ⟨v, w, hvw⟩ := hE
  obtain ⟨c⟩ := h.delete hvw
  refine ⟨Coloring.mk (fun x ↦ if x = v then Fin.last q else (c x).castSucc) fun {x y} hxy he ↦ ?_⟩
  by_cases hx : x = v
  · have hy : y ≠ v := fun hy ↦ hxy.ne (hx.trans hy.symm)
    simp only [hx, hy, if_true, if_false] at he
    exact absurd he.symm (Fin.castSucc_lt_last _).ne
  by_cases hy : y = v
  · simp only [hx, hy, if_true, if_false] at he
    exact absurd he (Fin.castSucc_lt_last _).ne
  simp only [hx, hy, if_false] at he
  refine c.valid (deleteEdges_adj.2 ⟨hxy, fun hm ↦ ?_⟩) (Fin.castSucc_injective _ he)
  rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact hx h1
  · exact hy h1

/-- **Small partners.** Let `G` have `n` vertices and `χ(G) > q ≥ 2`. If `G` is not persistent at
`q`, then there is a graph `H` with `χ(H) = q + 1` and at most `base q ^ n` vertices, such that `G ×
H` is `q`-colourable. Here `base q < q`. -/
theorem exists_small_partner [Fintype V] (hq : 2 ≤ q) (hG : ¬ G.Colorable q)
    (h : ¬ Persistent G q) : ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      (m : ℝ) ≤ base q ^ Fintype.card V ∧ H.chromaticNumber = (q + 1 : ℕ) ∧
        (product G H).Colorable q := by
  classical
  obtain ⟨S, ⟨f⟩, hS⟩ := exists_reduced (G := G) fun h2 ↦ hG (h2.mono hq)
  have hGS : ¬ (G.induce S).Colorable q := fun h' ↦ hG (h'.of_hom f)
  have hPS : ¬ (colorGraph q (G.induce S)).Colorable q := fun h' ↦
    h ((persistent_iff_colorGraph.2 ⟨hGS, h'⟩).of_hom (Embedding.induce S).toHom)
  obtain ⟨B, hB, hBc⟩ := exists_packing hq hS
  have h1 : ¬ ((colorGraph q (G.induce S)).induce (goodMaps B q)).Colorable q := fun h' ↦
    hPS (colorable_of_goodMaps (by omega) hGS hB h')
  obtain ⟨T, H, hH, hHG⟩ := HajosSum.exists_isCritical (by omega : 0 < q) h1
  have hc : (Nat.card T : ℝ) ≤ base q ^ Fintype.card V := by
    have h2 : Nat.card T ≤ (goodMaps B q).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    calc (Nat.card T : ℝ) ≤ (goodMaps B q).ncard := by exact_mod_cast h2
      _ ≤ _ := ncard_goodMaps_le (by omega) hB
      _ ≤ base q ^ Fintype.card S := le_base_pow hq hBc
      _ ≤ base q ^ Fintype.card V := pow_le_pow_right₀ (one_le_base hq)
          (Fintype.card_le_of_injective _ Subtype.val_injective)
  let e := (Finite.equivFin T)
  let H' : SimpleGraph (Fin (Nat.card T)) := H.map e.toEmbedding
  let i : H ≃g H' := Iso.map e H
  refine ⟨Nat.card T, H', hc, ?_, ?_⟩
  · have h2 : ¬ H'.Colorable q := fun h' ↦ hH.not_colorable (h'.of_hom i.toHom)
    have h3 : H'.Colorable (q + 1) := (critical_colorable_succ hH).of_hom i.symm.toHom
    refine le_antisymm h3.chromaticNumber_le ?_
    by_contra hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2 ⟨_, h3⟩)
    rw [← hk] at hlt
    have h4 : k ≤ q := Nat.lt_succ_iff.1 (by exact_mod_cast not_le.1 hlt)
    exact h2 ((chromaticNumber_le_iff_colorable.1 hk.ge).mono h4)
  · have h2 : (product (G.induce S) (colorGraph q (G.induce S))).Colorable q :=
      product_colorGraph_colorable q _
    let j : H' →g colorGraph q (G.induce S) :=
      ⟨fun x ↦ (i.symm x).1.1, fun {x y} hxy ↦ hHG _ _ (i.symm.map_adj_iff.2 hxy)⟩
    exact h2.of_hom (Categorical.map f j)

end GraphCity.Persistence
