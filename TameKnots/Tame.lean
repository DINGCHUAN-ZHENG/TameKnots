/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TameKnots.SmoothTube
public import TameKnots.Smoothing

/-!
# Tubes around polygonal and tame links

Combining the ambient smoothing of polygonal links with the tubular neighbourhoods of regular
curves, we obtain pairwise disjoint open product tubes around the components of every polygonal
link in three-space. The cores carry the given parametrisations.

The conclusion is invariant under homeomorphisms of the ambient space and is local, so it extends
to links in an arbitrary topological space whose components are the images of the components of a
polygonal link under an open embedding of `ℝ³`. This applies to classically tame links in the
three-sphere.
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Filter Function Set Topology
open scoped ContDiff EuclideanSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {ι : Type*} [Finite ι] {p q : ι → ℝ} [∀ i, Fact (0 < p i)] [∀ i, Fact (0 < q i)]

/-- **Tubes around polygonal links.** Finitely many injective, pairwise disjoint polygonal closed
curves `a i` in three-space have pairwise disjoint open product tubes: there are open embeddings
`j i : AddCircle (p i) × ℂ → ℝ³` with pairwise disjoint images and `j i (θ, 0) = a i θ`. The `i`-th
tube can be chosen in any prescribed neighbourhood `N i` of the `i`-th curve. -/
theorem exists_disjoint_tubes_of_isPolygonal {a : ∀ i, AddCircle (p i) → ℝ³}
    (hpoly : ∀ i, IsPolygonal (a i)) (hinj : ∀ i, Injective (a i))
    (hdisj : Pairwise (Disjoint on fun i => range (a i)))
    {N : ι → Set ℝ³} (hN : ∀ i, N i ∈ 𝓝ˢ (range (a i))) :
    ∃ j : ∀ i, AddCircle (p i) × ℂ → ℝ³, (∀ i, IsOpenEmbedding (j i)) ∧
      (∀ i θ, j i (θ, 0) = a i θ) ∧ (∀ i, range (j i) ⊆ N i) ∧
      Pairwise (Disjoint on fun i => range (j i)) := by
  obtain ⟨K, -, -, -, -, -, hK⟩ := exists_smoothing_isotopy hpoly hinj hdisj one_pos
  let H : ℝ³ ≃ₜ ℝ³ := K 1
  have hdisj' : Pairwise (Disjoint on fun i => range fun θ => H (a i θ)) := fun i k hik => by
    simpa only [onFun, range_comp' H] using (disjoint_image_iff H.injective).mpr (hdisj hik)
  have hN' (i : ι) : H.symm ⁻¹' N i ∈ 𝓝ˢ (range fun θ => H (a i θ)) := by
    refine H.symm.continuous.tendsto_nhdsSet (t := range (a i)) ?_ (hN i)
    rintro _ ⟨θ, rfl⟩
    exact ⟨θ, (H.symm_apply_apply _).symm⟩
  obtain ⟨j, hj, hcore, hrange, hjdisj⟩ := exists_disjoint_tubes_of_contDiff
    (a := fun i θ => H (a i θ)) (fun i => (hK i).1.of_le (by simp)) (fun i => (hK i).2)
    (fun i => H.injective.comp (hinj i)) hdisj' hN'
  refine ⟨fun i => H.symm ∘ j i, fun i => H.symm.isOpenEmbedding.comp (hj i), fun i θ => ?_,
    fun i => ?_, fun i k hik => ?_⟩
  · change H.symm (j i (θ, 0)) = a i θ
    rw [hcore, H.symm_apply_apply]
  · rintro _ ⟨z, rfl⟩
    exact hrange i ⟨z, rfl⟩
  · simpa only [onFun, range_comp] using
      (disjoint_image_iff H.symm.injective).mpr (hjdisj hik)

omit [∀ i, Fact (0 < p i)] [Finite ι] in
/-- **Tube around a polygonal knot.** Every injective polygonal closed curve `a` in three-space is
the core of an open product tube: there is an open embedding `j : AddCircle r × ℂ → ℝ³` with
`j (θ, 0) = a θ`. Its image can be chosen in any prescribed neighbourhood `N` of the curve. -/
theorem exists_tube_of_isPolygonal {r : ℝ} [Fact (0 < r)] {a : AddCircle r → ℝ³}
    (hpoly : IsPolygonal a) (hinj : Injective a) {N : Set ℝ³} (hN : N ∈ 𝓝ˢ (range a)) :
    ∃ j : AddCircle r × ℂ → ℝ³, IsOpenEmbedding j ∧ (∀ θ, j (θ, 0) = a θ) ∧ range j ⊆ N := by
  obtain ⟨j, hj, hcore, hrange, -⟩ := exists_disjoint_tubes_of_isPolygonal (ι := Unit)
    (fun _ => hpoly) (fun _ => hinj) (fun i k hik => absurd (Subsingleton.elim i k) hik)
    (fun _ => hN)
  exact ⟨j (), hj (), hcore (), hrange ()⟩

/-! ### Transport to other ambient spaces -/

private theorem disjoint_range_of_comp {X Y Z M : Type*} (m : Z → M) {f : X → Z} {g : Y → Z}
    (h : Disjoint (range fun x => m (f x)) (range fun y => m (g y))) :
    Disjoint (range f) (range g) := by
  rw [range_comp' m f, range_comp' m g] at h
  exact h.of_image

/-- Two injective closed curves with the same image differ by a homeomorphism of circles. -/
private theorem exists_reparametrization {M : Type*} [TopologicalSpace M] {p q : ℝ}
    [Fact (0 < p)] {f : AddCircle q → M} (hf : IsEmbedding f) {L : AddCircle p → M}
    (hL : Continuous L) (hLinj : Injective L) (h : range L = range f) :
    ∃ e : AddCircle p ≃ₜ AddCircle q, ∀ θ, f (e θ) = L θ := by
  let r : AddCircle q ≃ₜ range f := hf.toHomeomorph
  let g : AddCircle p → AddCircle q := fun θ => r.symm ⟨L θ, h ▸ mem_range_self θ⟩
  have hg (θ : AddCircle p) : f (g θ) = L θ := congrArg Subtype.val (r.apply_symm_apply _)
  have hgc : Continuous g := r.symm.continuous.comp (hL.subtype_mk _)
  have hgb : Bijective g := by
    refine ⟨fun x y hxy => hLinj (by rw [← hg, ← hg, hxy]), fun y => ?_⟩
    obtain ⟨x, hx⟩ : f y ∈ range L := h ▸ mem_range_self y
    exact ⟨x, hf.injective ((hg x).trans hx)⟩
  exact ⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb), hg⟩

/-- **Tubes around links that are polygonal in a chart.** Let `m : ℝ³ → M` be an open embedding
into a topological space, and let `b i` be finitely many injective polygonal closed curves in
`ℝ³`. Let `L i : AddCircle (p i) → M` be continuous, injective and pairwise disjoint closed curves
such that `L i` and `m ∘ b i` have the same image. Then the curves `L i` have pairwise disjoint open
product tubes whose cores carry the given parametrisations `L i`. The `i`-th tube can be chosen in
any prescribed neighbourhood `N i` of the `i`-th curve. -/
theorem exists_disjoint_tubes_of_chart {M : Type*} [TopologicalSpace M] {m : ℝ³ → M}
    (hm : IsOpenEmbedding m) {b : ∀ i, AddCircle (q i) → ℝ³} (hpoly : ∀ i, IsPolygonal (b i))
    (hb : ∀ i, Injective (b i)) {L : ∀ i, AddCircle (p i) → M} (hL : ∀ i, Continuous (L i))
    (hinj : ∀ i, Injective (L i)) (hdisj : Pairwise (Disjoint on fun i => range (L i)))
    (himage : ∀ i, range (L i) = range fun θ => m (b i θ))
    {N : ι → Set M} (hN : ∀ i, N i ∈ 𝓝ˢ (range (L i))) :
    ∃ j : ∀ i, AddCircle (p i) × ℂ → M, (∀ i, IsOpenEmbedding (j i)) ∧
      (∀ i θ, j i (θ, 0) = L i θ) ∧ (∀ i, range (j i) ⊆ N i) ∧
      Pairwise (Disjoint on fun i => range (j i)) := by
  have hbdisj : Pairwise (Disjoint on fun i => range (b i)) := fun i k hik =>
    disjoint_range_of_comp m (by simpa only [onFun, himage] using hdisj hik)
  have hbN (i : ι) : m ⁻¹' N i ∈ 𝓝ˢ (range (b i)) := by
    refine hm.continuous.tendsto_nhdsSet (t := range (L i)) ?_ (hN i)
    rintro _ ⟨θ, rfl⟩
    exact himage i ▸ ⟨θ, rfl⟩
  obtain ⟨j, hj, hcore, hrange, hjdisj⟩ :=
    exists_disjoint_tubes_of_isPolygonal hpoly hb hbdisj hbN
  choose e he using fun i => exists_reparametrization
    (hm.isEmbedding.comp ((hpoly i).continuous.isClosedEmbedding (hb i)).isEmbedding)
    (hL i) (hinj i) (himage i)
  refine ⟨fun i => m ∘ j i ∘ Prod.map (e i) id, fun i => ?_, fun i θ => ?_, fun i => ?_,
    fun i k hik => ?_⟩
  · exact hm.comp ((hj i).comp ((e i).isOpenEmbedding.prodMap IsOpenEmbedding.id))
  · change m (j i (e i θ, 0)) = L i θ
    rw [hcore]
    exact he i θ
  · rintro _ ⟨z, rfl⟩
    exact hrange i ⟨_, rfl⟩
  · simp only [onFun, range_comp m]
    exact (disjoint_image_iff hm.injective).mpr
      ((hjdisj hik).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))

/-! ### Stereographic projection -/

section Stereographic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

/-- The inverse stereographic projection from the pole `N` is an open embedding of Euclidean space
into the sphere. This is the version of `isOpenEmbedding_stereographic_symm` for Mathlib's
`stereographic'`, whose target is `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpenEmbedding_stereographic'_symm (N : Metric.sphere (0 : V) 1) :
    IsOpenEmbedding (stereographic' n N).symm :=
  (stereographic' n N).symm.isOpenEmbedding (by simp)

/-- Every homeomorphism of Euclidean space extends along inverse stereographic projection to a
homeomorphism of the sphere that fixes the pole. -/
theorem exists_homeomorph_sphere_extending [FiniteDimensional ℝ V] (N : Metric.sphere (0 : V) 1)
    (G : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) :
    ∃ K : Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : V) 1, K N = N ∧
      ∀ x, K ((stereographic' n N).symm x) = (stereographic' n N).symm (G x) := by
  have hrange : range (stereographic' n N).symm = {N}ᶜ := by
    simpa using (stereographic' n N).symm.image_source_eq_target
  let c : OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ Metric.sphere (0 : V) 1 :=
    OnePoint.equivOfIsEmbeddingOfRangeEq N _
      (isOpenEmbedding_stereographic'_symm N).isEmbedding hrange
  have hc (x : EuclideanSpace ℝ (Fin n)) : c x = (stereographic' n N).symm x := rfl
  have hcN : c OnePoint.infty = N := rfl
  refine ⟨(c.symm.trans G.onePointCongr).trans c, ?_, fun x => ?_⟩
  · change c (G.onePointCongr (c.symm N)) = N
    rw [← hcN, c.symm_apply_apply]
    rfl
  · rw [← hc, ← hc]
    change c (G.onePointCongr (c.symm (c x))) = _
    rw [c.symm_apply_apply]
    rfl

end Stereographic

/-! ### Classically tame links in the three-sphere -/

/-- A family of closed curves in the three-sphere is *classically tame* if one homeomorphism of the
sphere carries a family of injective polygonal closed curves `b i` in `ℝ³`, viewed in the sphere
through stereographic projection from some pole `N`, onto it, component by component. Only the
images are compared, not the parametrisations. Disjointness of the components is not part of the
definition; it is a separate hypothesis of the theorems below. -/
def IsClassicallyTame (L : ∀ i, AddCircle (p i) → S³) : Prop :=
  ∃ (H : S³ ≃ₜ S³) (N : S³) (q : ι → ℝ) (b : ∀ i, AddCircle (q i) → ℝ³), (∀ i, 0 < q i) ∧
    (∀ i, IsPolygonal (b i)) ∧ (∀ i, Injective (b i)) ∧
    ∀ i, range (L i) = range fun θ => H ((stereographic' 3 N).symm (b i θ))

omit [Finite ι] in
/-- Injective polygonal closed curves in `ℝ³`, viewed in the sphere through stereographic
projection, form a classically tame family. -/
theorem isClassicallyTame_stereographic_symm (N : S³) {b : ∀ i, AddCircle (p i) → ℝ³}
    (hpoly : ∀ i, IsPolygonal (b i)) (hb : ∀ i, Injective (b i)) :
    IsClassicallyTame fun i θ => (stereographic' 3 N).symm (b i θ) :=
  ⟨Homeomorph.refl _, N, p, b, fun _ => Fact.out, hpoly, hb, fun _ => rfl⟩

omit [Finite ι] [∀ i, Fact (0 < p i)] in
/-- Classical tameness is invariant under homeomorphisms of the sphere. -/
theorem IsClassicallyTame.homeomorph_comp {L : ∀ i, AddCircle (p i) → S³}
    (htame : IsClassicallyTame L) (K : S³ ≃ₜ S³) : IsClassicallyTame fun i θ => K (L i θ) := by
  obtain ⟨H, N, q, b, hq, hpoly, hb, himage⟩ := htame
  refine ⟨H.trans K, N, q, b, hq, hpoly, hb, fun i => ?_⟩
  rw [range_comp' K (L i), himage, ← range_comp]
  rfl

/-- **Tubes around classically tame links.** The components of a classically tame link in the
three-sphere have pairwise disjoint open product tubes `AddCircle (p i) × ℂ → S³` whose cores carry
the given parametrisations. The `i`-th tube can be chosen in any prescribed neighbourhood `N i` of
the `i`-th component. -/
theorem IsClassicallyTame.exists_disjoint_tubes {L : ∀ i, AddCircle (p i) → S³}
    (htame : IsClassicallyTame L) (hL : ∀ i, Continuous (L i)) (hinj : ∀ i, Injective (L i))
    (hdisj : Pairwise (Disjoint on fun i => range (L i)))
    {N : ι → Set S³} (hN : ∀ i, N i ∈ 𝓝ˢ (range (L i))) :
    ∃ j : ∀ i, AddCircle (p i) × ℂ → S³, (∀ i, IsOpenEmbedding (j i)) ∧
      (∀ i θ, j i (θ, 0) = L i θ) ∧ (∀ i, range (j i) ⊆ N i) ∧
      Pairwise (Disjoint on fun i => range (j i)) := by
  obtain ⟨H, P, q, b, hq, hpoly, hb, himage⟩ := htame
  have (i : ι) : Fact (0 < q i) := ⟨hq i⟩
  exact exists_disjoint_tubes_of_chart
    (H.isOpenEmbedding.comp (isOpenEmbedding_stereographic'_symm P))
    hpoly hb hL hinj hdisj himage hN

omit [∀ i, Fact (0 < p i)] in
/-- **Smooth models of classically tame links.** A link in the three-sphere that is carried onto a
polygonal link by a homeomorphism of the sphere is also carried onto a smooth regular link by a
homeomorphism of the sphere. -/
theorem IsClassicallyTame.exists_smooth_model {L : ∀ i, AddCircle (p i) → S³}
    (htame : IsClassicallyTame L) (hdisj : Pairwise (Disjoint on fun i => range (L i))) :
    ∃ (H : S³ ≃ₜ S³) (N : S³) (q : ι → ℝ) (b : ∀ i, AddCircle (q i) → ℝ³), (∀ i, 0 < q i) ∧
      (∀ i, ContDiff ℝ ∞ (fun t : ℝ => b i t) ∧ ∀ t : ℝ, deriv (fun t : ℝ => b i t) t ≠ 0) ∧
      (∀ i, Injective (b i)) ∧
      ∀ i, range (L i) = range fun θ => H ((stereographic' 3 N).symm (b i θ)) := by
  obtain ⟨H, N, q, b, hq, hpoly, hb, himage⟩ := htame
  have (i : ι) : Fact (0 < q i) := ⟨hq i⟩
  have hbdisj : Pairwise (Disjoint on fun i => range (b i)) := fun i k hik =>
    disjoint_range_of_comp (fun x => H ((stereographic' 3 N).symm x))
      (by simpa only [onFun, himage] using hdisj hik)
  obtain ⟨G, -, -, -, -, -, hG⟩ := exists_smoothing_isotopy hpoly hb hbdisj one_pos
  obtain ⟨K, -, hK⟩ := exists_homeomorph_sphere_extending N (G 1)
  refine ⟨K.symm.trans H, N, q, fun i θ => G 1 (b i θ), hq, hG,
    fun i => (G 1).injective.comp (hb i), fun i => ?_⟩
  rw [himage]
  refine congrArg range (funext fun θ => ?_)
  change _ = H (K.symm _)
  rw [← hK, K.symm_apply_apply]

end TameKnots
