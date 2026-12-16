/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Thickening
public import TameKnots.ClosedPolygon
public import TameKnots.Cutoff
public import TameKnots.SmoothTube
public import TameKnots.Smoothing
public import TameKnots.Tame
public import TameKnots.UniformTube

/-!
# Tubular neighbourhoods and smoothing of polygonal links in three-space

A closed curve is a function `a : AddCircle p → E` with `0 < p`. It is *polygonal* (`IsPolygonal`)
if one period can be cut into finitely many intervals on which the curve is affine. A link is a
finite family of injective closed curves with pairwise disjoint images.

## Main results

* `exists_isOpenEmbedding_of_isLocalHomeomorphOn`: the uniform tube lemma over a compact core.
* `exists_tube_of_contDiff`: an injective closed curve in `ℝ³` of class `C¹` with nowhere vanishing
  derivative is the core of an open embedding `AddCircle p × ℂ → ℝ³`.
* `exists_smoothing_isotopy`: a polygonal link in a real Hilbert space becomes smooth and regular
  under an arbitrarily small ambient isotopy, with unchanged parametrisations.
* `exists_smoothing_homeomorph`: in finite dimension, a single homeomorphism with compact support
  and arbitrarily small displacement does this.
* `exists_tube_of_isPolygonal`: an injective polygonal closed curve in `ℝ³` is the core of an open
  embedding `AddCircle p × ℂ → ℝ³`.
* `exists_disjoint_tubes_of_isPolygonal`: the components of a polygonal link in `ℝ³` are the cores
  of pairwise disjoint open product tubes.
* `exists_disjoint_tubes_of_polygons`: the same statement for the boundaries of finitely many
  polygons, given by their vertices.
* `IsClassicallyTame.exists_disjoint_tubes`: the corresponding statement for classically tame links
  in the three-sphere.
-/

@[expose] public section

namespace TameKnots

open Function Set Topology
open scoped ContDiff

/-- **Smoothing a polygonal link by one homeomorphism.** Let `a i : AddCircle (p i) → E` be finitely
many injective, pairwise disjoint polygonal closed curves in a finite-dimensional real inner
product space, for example in three-space, and let `ε > 0`. There is one homeomorphism `H` of `E`
with compact support, meaning that `H x = x` outside a compact set, that moves no point by more than
`ε`, fixes all points at distance at least `ε` from the link, and makes every curve `t ↦ H (a i t)`
infinitely differentiable with nowhere vanishing derivative. The proof takes the end of the isotopy
in `exists_smoothing_isotopy`. -/
theorem exists_smoothing_homeomorph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {p : ι → ℝ} [∀ i, Fact (0 < p i)]
    {a : ∀ i, AddCircle (p i) → E} (hpoly : ∀ i, IsPolygonal (a i)) (hinj : ∀ i, Injective (a i))
    (hdisj : Pairwise (Disjoint on fun i => range (a i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : E ≃ₜ E, HasCompactSupport (fun x => H x - x) ∧ (∀ x, dist (H x) x ≤ ε) ∧
      (∀ x, (∀ i θ, ε ≤ dist x (a i θ)) → H x = x) ∧
      ∀ i, ContDiff ℝ ∞ (fun t : ℝ => H (a i t)) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => H (a i t)) t ≠ 0 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨H, -, -, -, hdist, hout, hreg⟩ := exists_smoothing_isotopy hpoly hinj hdisj hε
  refine ⟨H 1, ?_, hdist 1, hout 1, hreg⟩
  have hcompact : IsCompact (⋃ i, range (a i)) :=
    isCompact_iUnion fun i => isCompact_range (hpoly i).continuous
  refine HasCompactSupport.intro (hcompact.cthickening (r := ε)) fun x hx => ?_
  rw [hout 1 x, sub_self]
  intro i θ
  by_contra! h
  exact hx (Metric.mem_cthickening_of_dist_le x (a i θ) ε _ (mem_iUnion.mpr ⟨i, θ, rfl⟩) h.le)

/-- **Tubes around polygons.** Let `P i` be finitely many closed polygons in three-space, given by
their vertices. Suppose that the closed curves that traverse their edges are injective and that
their boundaries are pairwise disjoint. Then these curves are the cores of pairwise disjoint open
product tubes. The `i`-th tube can be chosen in any prescribed neighbourhood `N i` of the `i`-th
boundary. -/
theorem exists_disjoint_tubes_of_polygons {ι : Type*} [Finite ι] {n : ι → ℕ} [∀ i, NeZero (n i)]
    (P : ∀ i, Polygon (EuclideanSpace ℝ (Fin 3)) (n i))
    (hinj : ∀ i, Injective (closedPolygon (P i)))
    (hdisj : Pairwise (Disjoint on fun i => (P i).boundary ℝ))
    {N : ι → Set (EuclideanSpace ℝ (Fin 3))} (hN : ∀ i, N i ∈ 𝓝ˢ ((P i).boundary ℝ)) :
    ∃ j : ∀ i, AddCircle (n i : ℝ) × ℂ → EuclideanSpace ℝ (Fin 3),
      (∀ i, IsOpenEmbedding (j i)) ∧ (∀ i θ, j i (θ, 0) = closedPolygon (P i) θ) ∧
      (∀ i, range (j i) ⊆ N i) ∧ Pairwise (Disjoint on fun i => range (j i)) := by
  have (i : ι) := fact_natCast_pos (n i)
  exact exists_disjoint_tubes_of_isPolygonal (fun i => isPolygonal_closedPolygon (P i)) hinj
    (by simpa only [range_closedPolygon] using hdisj) (by simpa only [range_closedPolygon] using hN)

end TameKnots
