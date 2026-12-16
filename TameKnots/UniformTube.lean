/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Uniform tubes around a compact core

Let `B` be a compact space, `F` a real normed space and `Y` a Hausdorff space. Suppose that
`f : B × F → Y` is a local homeomorphism at every point of the core `B × {0}` and is injective on
the core. Then `f` is injective on `B × ball 0 r` for some `r > 0`, and shrinking the fibres
produces an open embedding of the whole product `B × F` with the same core. The tube may be placed
in any prescribed neighbourhood of the core.

No finite-dimensionality of `F` is used: compactness is only needed along the core.
-/

@[expose] public section

namespace TameKnots

open Filter Function Set Topology

variable {B F Y : Type*} [TopologicalSpace B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [T2Space Y]

omit [CompactSpace B] [NormedSpace ℝ F] [T2Space Y] in
/-- The points at which a map is a local homeomorphism form an open set. -/
private theorem isOpen_localHomeomorphPoints (f : B × F → Y) :
    IsOpen {q | ∃ e : OpenPartialHomeomorph (B × F) Y, q ∈ e.source ∧ f = e} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro q ⟨e, hq, he⟩
  exact ⟨e.source, fun x hx => ⟨e, hx, he⟩, e.open_source, hq⟩

/-- **Uniform tube lemma, explicit form.** If `f : B × F → Y` is a local homeomorphism at every
point of the compact core `B × {0}` and injective on the core, then for some radius `r > 0` the
map `f`, precomposed with the standard contraction `F → ball 0 r` in each fibre, is an open
embedding whose image lies in a prescribed neighbourhood `N` of the core. -/
theorem exists_radius_isOpenEmbedding {f : B × F → Y}
    (hloc : IsLocalHomeomorphOn f {q | q.2 = 0}) (hinj : Injective fun b => f (b, 0))
    {N : Set Y} (hN : N ∈ 𝓝ˢ (range fun b => f (b, 0))) :
    ∃ r : ℝ, 0 < r ∧
      IsOpenEmbedding (fun q : B × F => f (q.1, OpenPartialHomeomorph.univBall (0 : F) r q.2)) ∧
      ∀ q : B × F, q.2 ∈ Metric.ball 0 r → f q ∈ N := by
  have core : ({q | q.2 = 0} : Set (B × F)) = univ ×ˢ {0} := by
    ext q
    simp
  -- An open neighbourhood of the core on which `f` is injective.
  obtain ⟨V, hVo, hV, hVinj⟩ : ∃ V, IsOpen V ∧ {q : B × F | q.2 = 0} ⊆ V ∧ InjOn f V := by
    refine InjOn.exists_isOpen_superset ?_ ?_ (fun q hq => hloc.continuousAt hq) ?_
    · rintro ⟨b, z⟩ hz ⟨c, w⟩ hw h
      obtain rfl : z = 0 := hz
      obtain rfl : w = 0 := hw
      rw [hinj h]
    · rw [core]
      exact isCompact_univ.prod isCompact_singleton
    · intro q hq
      obtain ⟨e, he, rfl⟩ := hloc q hq
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩
  -- An open neighbourhood of the core that `f` maps into `N`.
  obtain ⟨O, hOo, hO, hON⟩ : ∃ O, IsOpen O ∧ {q : B × F | q.2 = 0} ⊆ O ∧ O ⊆ f ⁻¹' N := by
    refine mem_nhdsSet_iff_exists.mp (mem_nhdsSet_iff_forall.mpr fun q hq => ?_)
    refine (hloc.continuousAt hq).preimage_mem_nhds (mem_nhdsSet_iff_forall.mp hN _ ⟨q.1, ?_⟩)
    obtain ⟨b, z⟩ := q
    obtain rfl : z = 0 := hq
    rfl
  -- The tube lemma provides a uniform radius.
  obtain ⟨U, T, -, hT, hU, hT0, hUT⟩ := generalized_tube_lemma (isCompact_univ (X := B))
    (isCompact_singleton (x := (0 : F)))
    ((hVo.inter hOo).inter (isOpen_localHomeomorphPoints f))
    (core ▸ subset_inter (subset_inter hV hO) hloc)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT 0 (hT0 rfl)
  have inside (q : B × F) (hq : q.2 ∈ Metric.ball 0 r) :
      q ∈ (V ∩ O) ∩ {q | ∃ e : OpenPartialHomeomorph (B × F) Y, q ∈ e.source ∧ f = e} :=
    hUT ⟨hU (mem_univ _), hball hq⟩
  have shrink : IsOpenEmbedding
      (Prod.map id (OpenPartialHomeomorph.univBall (0 : F) r) : B × F → B × F) :=
    IsOpenEmbedding.id.prodMap ((OpenPartialHomeomorph.univBall (0 : F) r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _))
  have small (q : B × F) : OpenPartialHomeomorph.univBall (0 : F) r q.2 ∈ Metric.ball 0 r := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : F) hr]
    exact (OpenPartialHomeomorph.univBall (0 : F) r).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  refine ⟨r, hr, ?_, fun q hq => hON (inside q hq).1.2⟩
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ ?_
  · rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine IsLocalHomeomorphOn.comp (t := {q : B × F | q.2 ∈ Metric.ball 0 r})
      (fun q hq => (inside q hq).2)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp shrink.isLocalHomeomorph)
      (fun q _ => small q)
  · intro q q' h
    exact shrink.injective (hVinj (inside _ (small q)).1.1 (inside _ (small q')).1.1 h)

/-- **Uniform tube lemma.** Let `B` be compact, `F` a real normed space and `Y` Hausdorff. If
`f : B × F → Y` is a local homeomorphism at every point `(b, 0)` and `b ↦ f (b, 0)` is injective,
then there is an open embedding `B × F → Y` that agrees with `f` on the core `B × {0}`. Its image
can be chosen inside any prescribed neighbourhood `N` of the core. -/
theorem exists_isOpenEmbedding_of_isLocalHomeomorphOn {f : B × F → Y}
    (hloc : IsLocalHomeomorphOn f {q | q.2 = 0}) (hinj : Injective fun b => f (b, 0))
    {N : Set Y} (hN : N ∈ 𝓝ˢ (range fun b => f (b, 0))) :
    ∃ j : B × F → Y, IsOpenEmbedding j ∧ (∀ b, j (b, 0) = f (b, 0)) ∧ range j ⊆ N := by
  obtain ⟨r, hr, hj, hrN⟩ := exists_radius_isOpenEmbedding hloc hinj hN
  refine ⟨_, hj, fun b => by simp, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine hrN _ ?_
  rw [← OpenPartialHomeomorph.univBall_target (0 : F) hr]
  exact (OpenPartialHomeomorph.univBall (0 : F) r).map_source
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

/-- **Disjoint uniform tubes for a finite family.** If the cores of finitely many maps
`f i : B i × F → Y` as in `exists_isOpenEmbedding_of_isLocalHomeomorphOn` are pairwise disjoint,
then the tubes can be chosen with pairwise disjoint images, the image of the `i`-th one in a
prescribed neighbourhood `N i` of its core. -/
theorem exists_disjoint_isOpenEmbedding_of_isLocalHomeomorphOn {ι : Type*} [Finite ι]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)]
    {f : ∀ i, B i × F → Y} (hloc : ∀ i, IsLocalHomeomorphOn (f i) {q | q.2 = 0})
    (hinj : ∀ i, Injective fun b => f i (b, 0))
    (hdisj : Pairwise (Disjoint on fun i => range fun b => f i (b, 0)))
    {N : ι → Set Y} (hN : ∀ i, N i ∈ 𝓝ˢ (range fun b => f i (b, 0))) :
    ∃ j : ∀ i, B i × F → Y, (∀ i, IsOpenEmbedding (j i)) ∧ (∀ i b, j i (b, 0) = f i (b, 0)) ∧
      (∀ i, range (j i) ⊆ N i) ∧ Pairwise (Disjoint on fun i => range (j i)) := by
  have hcomp (i : ι) : IsCompact (range fun b => f i (b, 0)) := by
    refine isCompact_range (continuous_iff_continuousAt.mpr fun b => ?_)
    exact ContinuousAt.comp (f := fun b : B i => (b, (0 : F))) ((hloc i).continuousAt rfl)
      (by fun_prop)
  obtain ⟨O, hO, hOdisj⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i => 𝓝ˢ (range fun b => f i (b, 0))) fun i k hik =>
      (SeparatedNhds.of_isCompact_isCompact (hcomp i) (hcomp k) (hdisj hik)).disjoint_nhdsSet
  choose j hj hcore hrange using fun i =>
    exists_isOpenEmbedding_of_isLocalHomeomorphOn (hloc i) (hinj i)
      (Filter.inter_mem (hN i) (hO i))
  exact ⟨j, hj, hcore, fun i => (hrange i).trans inter_subset_left, fun i k hik =>
    (hOdisj hik).mono ((hrange i).trans inter_subset_right) ((hrange k).trans inter_subset_right)⟩

end TameKnots
