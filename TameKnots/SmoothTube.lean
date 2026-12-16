/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TameKnots.UniformTube

/-!
# Tubular neighbourhoods of regular closed curves in three-space

Let `a : AddCircle p → ℝ³` be a closed curve whose periodic lift `t ↦ a t` is continuously
differentiable with nowhere vanishing derivative. We construct a map `AddCircle p × ℂ → ℝ³` that
restricts to `a` on the core `AddCircle p × {0}` and is a local homeomorphism there. If `a` is
injective, the uniform tube lemma turns it into an open embedding.

A frame built from `a'` itself would only be continuous when `a` is of class `C¹`. We use instead
the chord field `T u = a (u + h) - a u` for a small step `h`. It is as smooth as `a`, it lives on
the circle, and it makes an acute angle with `a'` everywhere. A vector `v` outside the surface
swept out by the lines `ℝ ∙ T u` exists for dimension reasons, and the vector fields `T × v` and
`T × (T × v)` form a frame of the planes orthogonal to `T`. These planes are transverse to `a'`.
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Filter Function Module Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### The cross product on Euclidean three-space -/

private def cross (u v : ℝ³) : ℝ³ := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

private theorem inner_cross_left (u v : ℝ³) : ⟪u, cross u v⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact dot_self_cross _ _

private theorem inner_cross_right (u v : ℝ³) : ⟪v, cross u v⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact dot_cross_self _ _

private theorem cross_cross_ne_zero {u v : ℝ³} (hu : u ≠ 0) (hv : ∀ k : ℝ, k • u ≠ v) :
    cross u (cross u v) ≠ 0 := by
  intro h
  have h' : u.ofLp ⨯₃ (u.ofLp ⨯₃ v.ofLp) = 0 := congrArg WithLp.ofLp h
  rw [cross_cross_eq_smul_sub_smul', sub_eq_zero] at h'
  have hne : u.ofLp ⬝ᵥ u.ofLp ≠ 0 := fun h0 =>
    hu (congrArg (WithLp.toLp 2) (dotProduct_self_eq_zero.mp h0))
  refine hv ((u.ofLp ⬝ᵥ u.ofLp)⁻¹ * (u.ofLp ⬝ᵥ v.ofLp)) (congrArg (WithLp.toLp 2) ?_)
  change ((u.ofLp ⬝ᵥ u.ofLp)⁻¹ * (u.ofLp ⬝ᵥ v.ofLp)) • u.ofLp = v.ofLp
  rw [mul_smul, h', smul_smul, inv_mul_cancel₀ hne, one_smul]

private theorem cross_ne_zero {u v : ℝ³} (hu : u ≠ 0) (hv : ∀ k : ℝ, k • u ≠ v) :
    cross u v ≠ 0 := by
  intro h
  refine cross_cross_ne_zero hu hv ?_
  rw [h]
  simp [cross]

private theorem contDiff_cross {u v : ℝ → ℝ³} {n : ℕ∞ω} (hu : ContDiff ℝ n u)
    (hv : ContDiff ℝ n v) : ContDiff ℝ n fun t => cross (u t) (v t) := by
  rw [contDiff_euclidean] at *
  intro i
  have h (k l : Fin 3) : ContDiff ℝ n fun t => u t k * v t l - u t l * v t k :=
    ((hu k).mul (hv l)).sub ((hu l).mul (hv k))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

private theorem continuous_cross {X : Type*} [TopologicalSpace X] {u v : X → ℝ³}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun x => cross (u x) (v x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h (k l : Fin 3) : Continuous fun x => u x k * v x l - u x l * v x k := by fun_prop
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

/-! ### Chords of a regular closed curve -/

variable {p : ℝ}

/-- The derivative of the lift of a closed curve is periodic. -/
private theorem deriv_lift_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : AddCircle p → E) : Periodic (deriv fun t : ℝ => a t) p := by
  intro t
  simp only [← deriv_comp_add_const, AddCircle.coe_add_period]

/-- For a regular closed curve there is a step `h` such that for every `t` the chord from `a t` to
`a (t + h)` makes an acute angle with the velocity at `t`. -/
private theorem exists_chord [hp : Fact (0 < p)] {a : AddCircle p → ℝ³}
    (ha : ContDiff ℝ 1 fun t : ℝ => a t) (ha' : ∀ t : ℝ, deriv (fun t : ℝ => a t) t ≠ 0) :
    ∃ h : ℝ, ∀ t : ℝ, 0 < ⟪deriv (fun t : ℝ => a t) t, a ↑(t + h) - a t⟫ := by
  set c : ℝ → ℝ³ := fun t => a t
  have hc : Continuous (deriv c) := ContDiff.continuous_deriv_one ha
  have hper : Periodic (deriv c) p := deriv_lift_periodic a
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 p, 0 < ⟪deriv c t, deriv c (t + s)⟫ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hG : Continuous fun z : ℝ × ℝ => ⟪deriv c z.2, deriv c (z.2 + z.1)⟫ := by fun_prop
    refine hG.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using real_inner_self_pos.mpr (ha' t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp near
  have acute (t s : ℝ) (hs : |s| < ε) : 0 < ⟪deriv c t, deriv c (t + s)⟫ := by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hp.out t 0
    have h := hball s (by simpa using hs) _ (Ico_subset_Icc_self (by simpa using hn))
    rwa [add_right_comm, hper.int_mul n, hper.int_mul n] at h
  refine ⟨ε / 2, fun t => ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun s => ⟪deriv c t, c s⟫) ⟪deriv c t, deriv c s⟫ s := by
    simpa using (hasDerivAt_const s (deriv c t)).inner ℝ
      (ha.differentiable one_ne_zero s).hasDerivAt
  have mono : StrictMonoOn (fun s => ⟪deriv c t, c s⟫) (Icc t (t + ε / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have := acute t (s - t) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
    rwa [add_sub_cancel] at this
  rw [inner_sub_right, sub_pos]
  exact mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)

/-! ### The normal frame and the tube -/

/-- If `w` is orthogonal to two nonzero mutually orthogonal vectors `n₁ t` and `n₂ t`, but not to
the velocity of `c` at `t`, then `(s, z) ↦ c s + z.re • n₁ s + z.im • n₂ s` is a local
homeomorphism at `(t, 0)`. -/
private theorem exists_openPartialHomeomorph_of_frame {c n₁ n₂ : ℝ → ℝ³} (hc : ContDiff ℝ 1 c)
    (hn₁ : ContDiff ℝ 1 n₁) (hn₂ : ContDiff ℝ 1 n₂) {t : ℝ} {w : ℝ³} (hw₁ : ⟪w, n₁ t⟫ = 0)
    (hw₂ : ⟪w, n₂ t⟫ = 0) (h₁₂ : ⟪n₁ t, n₂ t⟫ = 0) (h₁ : n₁ t ≠ 0) (h₂ : n₂ t ≠ 0)
    (hwc : ⟪w, deriv c t⟫ ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) ℝ³, (t, 0) ∈ e.source ∧
      (fun q : ℝ × ℂ => c q.1 + q.2.re • n₁ q.1 + q.2.im • n₂ q.1) = e := by
  let re : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let im : ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  -- The derivative at `(t, 0)`.
  let L : ℝ × ℂ →L[ℝ] ℝ³ := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv c t) +
    re.smulRight (n₁ t) + im.smulRight (n₂ t)
  have hL (q : ℝ × ℂ) : L q = q.1 • deriv c t + q.2.re • n₁ t + q.2.im • n₂ t := rfl
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun q hq => ?_
    rw [hL] at hq
    have e₀ : q.1 = 0 := by
      have := congrArg (fun x => ⟪w, x⟫) hq
      simpa [inner_add_right, inner_smul_right, hw₁, hw₂, hwc] using this
    have e₁ : q.2.re = 0 := by
      have := congrArg (fun x => ⟪n₁ t, x⟫) hq
      simpa [inner_add_right, inner_smul_right, e₀, h₁₂, h₁] using this
    have e₂ : q.2.im = 0 := by simpa [e₀, e₁, h₂] using hq
    exact Prod.ext e₀ (Complex.ext e₁ e₂)
  let L' : (ℝ × ℂ) ≃L[ℝ] ℝ³ := (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  let Φ : ℝ × ℂ → ℝ³ := fun q => c q.1 + q.2.re • n₁ q.1 + q.2.im • n₂ q.1
  have hΦ : ContDiff ℝ 1 Φ :=
    ((hc.comp contDiff_fst).add (re.contDiff.smul (hn₁.comp contDiff_fst))).add
      (im.contDiff.smul (hn₂.comp contDiff_fst))
  have hd : HasFDerivAt Φ (L' : ℝ × ℂ →L[ℝ] ℝ³) (t, 0) := by
    have lift {g : ℝ → ℝ³} (hg : ContDiff ℝ 1 g) : HasFDerivAt (fun q : ℝ × ℂ => g q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv g t)) (t, 0) :=
      ((hg.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt.comp (t, (0 : ℂ))
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).congr_fderiv (by ext <;> simp)
    refine (((lift hc).add ((re.hasFDerivAt (x := (t, 0))).smul (lift hn₁))).add
      ((im.hasFDerivAt (x := (t, 0))).smul (lift hn₂))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    change _ = L q
    simp [hL, re, im]
  exact ⟨hΦ.contDiffAt.toOpenPartialHomeomorph Φ hd one_ne_zero,
    hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩

/-- **Normal coordinates along an immersed closed curve.** A closed curve in three-space whose lift
is continuously differentiable with nowhere vanishing derivative extends to a continuous map
`AddCircle p × ℂ → ℝ³` that is a local homeomorphism at every point of `AddCircle p × {0}`.
Self-intersections of the curve are allowed. -/
theorem exists_isLocalHomeomorphOn_of_contDiff [Fact (0 < p)] {a : AddCircle p → ℝ³}
    (ha : ContDiff ℝ 1 fun t : ℝ => a t) (ha' : ∀ t : ℝ, deriv (fun t : ℝ => a t) t ≠ 0) :
    ∃ f : AddCircle p × ℂ → ℝ³, Continuous f ∧ (∀ u, f (u, 0) = a u) ∧
      IsLocalHomeomorphOn f {q | q.2 = 0} := by
  obtain ⟨h, hh⟩ := exists_chord ha ha'
  -- The chord field on the circle, and its lift.
  let T : AddCircle p → ℝ³ := fun u => a (u + h) - a u
  have hT (t : ℝ) : T t = a ↑(t + h) - a t := by simp only [T, AddCircle.coe_add]
  have hTsmooth : ContDiff ℝ 1 fun t : ℝ => T t := by
    simp only [hT]
    exact (ha.comp (contDiff_id.add contDiff_const)).sub ha
  have hT0 (t : ℝ) : T t ≠ 0 := by
    intro h0
    have := hh t
    rw [← hT, h0, inner_zero_right] at this
    exact this.false
  -- A vector that is not proportional to any chord.
  obtain ⟨v, hv⟩ : ∃ v : ℝ³, ∀ t k : ℝ, k • T t ≠ v := by
    have hdiff : Differentiable ℝ fun q : ℝ × ℝ => q.2 • T q.1 :=
      (contDiff_snd.smul (hTsmooth.comp contDiff_fst)).differentiable one_ne_zero
    obtain ⟨v, hv⟩ := (hdiff.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
    exact ⟨v, fun t k e => hv ⟨(t, k), e⟩⟩
  have hacont : Continuous a :=
    (AddCircle.isLocalHomeomorph_coe p).isOpenMap.isQuotientMap (AddCircle.continuous_mk' p)
      QuotientAddGroup.mk_surjective |>.continuous_iff.mpr ha.continuous
  have hTcont : Continuous T := by fun_prop
  let n₂ : AddCircle p → ℝ³ := fun u => cross (T u) v
  let n₁ : AddCircle p → ℝ³ := fun u => cross (T u) (n₂ u)
  have hn₂ : ContDiff ℝ 1 fun t : ℝ => n₂ t := contDiff_cross hTsmooth contDiff_const
  have hn₁ : ContDiff ℝ 1 fun t : ℝ => n₁ t := contDiff_cross hTsmooth hn₂
  have hn₂cont : Continuous n₂ := continuous_cross hTcont continuous_const
  have hn₁cont : Continuous n₁ := continuous_cross hTcont hn₂cont
  refine ⟨fun q => a q.1 + q.2.re • n₁ q.1 + q.2.im • n₂ q.1, ?_, fun u => by simp, ?_⟩
  · fun_prop
  have hlift : IsLocalHomeomorphOn ((fun q : AddCircle p × ℂ =>
      a q.1 + q.2.re • n₁ q.1 + q.2.im • n₂ q.1) ∘ Prod.map ((↑) : ℝ → AddCircle p) id)
      {q | q.2 = 0} := by
    rintro ⟨t, z⟩ hz
    obtain rfl : z = 0 := hz
    refine exists_openPartialHomeomorph_of_frame (w := T t) ha hn₁ hn₂ (inner_cross_left _ _)
      (inner_cross_left _ _) ?_ (cross_cross_ne_zero (hT0 t) (hv t)) (cross_ne_zero (hT0 t) (hv t))
      ?_
    · rw [real_inner_comm]
      exact inner_cross_right _ _
    · rw [real_inner_comm, hT]
      exact (hh t).ne'
  have hcover : IsLocalHomeomorph (Prod.map ((↑) : ℝ → AddCircle p) (id : ℂ → ℂ)) := by
    rintro ⟨t, z⟩
    obtain ⟨e, ht, he⟩ := AddCircle.isLocalHomeomorph_coe p t
    exact ⟨e.prod (OpenPartialHomeomorph.refl ℂ), ⟨ht, trivial⟩, by rw [he]; rfl⟩
  refine (hlift.of_comp_right (hcover.isLocalHomeomorphOn)).mono ?_
  rintro ⟨u, z⟩ hz
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨(t, z), hz, rfl⟩

/-- **Tubular neighbourhood of a regular closed curve.** Let `a : AddCircle p → ℝ³` be an
injective closed curve whose lift is continuously differentiable with nowhere vanishing
derivative. Then there is an open embedding `j : AddCircle p × ℂ → ℝ³` with `j (u, 0) = a u`. Its
image can be chosen in any prescribed neighbourhood `N` of the curve. -/
theorem exists_tube_of_contDiff [Fact (0 < p)] {a : AddCircle p → ℝ³}
    (ha : ContDiff ℝ 1 fun t : ℝ => a t) (ha' : ∀ t : ℝ, deriv (fun t : ℝ => a t) t ≠ 0)
    (hinj : Injective a) {N : Set ℝ³} (hN : N ∈ 𝓝ˢ (range a)) :
    ∃ j : AddCircle p × ℂ → ℝ³, IsOpenEmbedding j ∧ (∀ u, j (u, 0) = a u) ∧ range j ⊆ N := by
  obtain ⟨f, -, hfa, hf⟩ := exists_isLocalHomeomorphOn_of_contDiff ha ha'
  obtain rfl : (fun u => f (u, 0)) = a := funext hfa
  exact exists_isOpenEmbedding_of_isLocalHomeomorphOn hf hinj hN

/-- **Disjoint tubular neighbourhoods of a regular link.** Finitely many injective, pairwise
disjoint closed curves in three-space whose lifts are continuously differentiable with nowhere
vanishing derivative have pairwise disjoint open product tubes with the given parametrised cores.
The `i`-th tube can be chosen in any prescribed neighbourhood `N i` of the `i`-th curve. -/
theorem exists_disjoint_tubes_of_contDiff {ι : Type*} [Finite ι] {p : ι → ℝ}
    [∀ i, Fact (0 < p i)] {a : ∀ i, AddCircle (p i) → ℝ³}
    (ha : ∀ i, ContDiff ℝ 1 fun t : ℝ => a i t)
    (ha' : ∀ i, ∀ t : ℝ, deriv (fun t : ℝ => a i t) t ≠ 0) (hinj : ∀ i, Injective (a i))
    (hdisj : Pairwise (Disjoint on fun i => range (a i)))
    {N : ι → Set ℝ³} (hN : ∀ i, N i ∈ 𝓝ˢ (range (a i))) :
    ∃ j : ∀ i, AddCircle (p i) × ℂ → ℝ³, (∀ i, IsOpenEmbedding (j i)) ∧
      (∀ i u, j i (u, 0) = a i u) ∧ (∀ i, range (j i) ⊆ N i) ∧
      Pairwise (Disjoint on fun i => range (j i)) := by
  choose f hfc hfa hf using fun i => exists_isLocalHomeomorphOn_of_contDiff (ha i) (ha' i)
  obtain rfl : (fun i u => f i (u, 0)) = a := funext fun i => funext (hfa i)
  exact exists_disjoint_isOpenEmbedding_of_isLocalHomeomorphOn hf hinj hdisj hN

end TameKnots
