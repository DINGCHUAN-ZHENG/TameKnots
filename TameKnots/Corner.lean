/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Topology.UnitInterval
public import TameKnots.Cutoff
public import TameKnots.Polygonal

/-!
# Straightening one corner by an ambient isotopy

Let `E` be a real Hilbert space, `x₀ : E` and `‖q‖ < 1`. The map `x ↦ x + φ (dist x x₀) • q`, where
`φ` is the smooth `1`-Lipschitz cutoff of the identity, differs from the identity by a map with
Lipschitz constant `‖q‖ < 1`. It is therefore a homeomorphism of `E`. It is the identity outside a
small ball around `x₀`, it is smooth with injective derivative away from `x₀`, and close to `x₀` it
equals `x ↦ x + dist x x₀ • q`.

Suppose that a curve enters `x₀` with velocity `u` and leaves it with velocity `v`. With
`q = (‖u‖ + ‖v‖)⁻¹ • (u - v)` both half-lines are mapped, with their given parametrisations, to
half-lines with the common velocity `w = (‖u‖ + ‖v‖)⁻¹ • (‖v‖ • u + ‖u‖ • v)`. The condition
`‖q‖ < 1` fails only if the curve turns back on itself at `x₀` or one of the velocities vanishes, and
both are excluded for injective curves. A curve that does turn back has no smoothing of this kind: whatever map is applied to the
ambient space, the derivative at the corner is zero (`HasCornerAt.deriv_comp_eq_zero_of_sameRay`).
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Filter Function Set Topology
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Corners of injective curves -/

private theorem tendsto_mul_const (k : ℝ) : Tendsto (fun d : ℝ => d * k) (𝓝[≥] 0) (𝓝 0) :=
  ((continuous_mul_const k).tendsto' 0 0 (zero_mul k)).mono_left nhdsWithin_le_nhds

/-- The incoming edge of a corner, traversed backwards with speed `x ≥ 0`. -/
private theorem HasCornerAt.eventually_left {c : ℝ → E} {u v : E} {t : ℝ}
    (h : HasCornerAt c u v t) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ d in 𝓝[≥] (0 : ℝ), c (t + d * -x) = c t + (d * -x) • u :=
  (tendsto_nhdsWithin_iff.mpr ⟨tendsto_mul_const _, by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 ≤ d)
    exact mul_nonpos_of_nonneg_of_nonpos hd (neg_nonpos.mpr hx)⟩).eventually h.1

/-- The outgoing edge of a corner, traversed with speed `y ≥ 0`. -/
private theorem HasCornerAt.eventually_right {c : ℝ → E} {u v : E} {t : ℝ}
    (h : HasCornerAt c u v t) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᶠ d in 𝓝[≥] (0 : ℝ), c (t + d * y) = c t + (d * y) • v :=
  (tendsto_nhdsWithin_iff.mpr ⟨tendsto_mul_const _, by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 ≤ d)
    exact mul_nonneg hd hy⟩).eventually h.2

/-- An injective curve does not turn back at a corner: both velocities are nonzero and they do not
point in opposite directions. Injectivity is only needed near the corner. -/
theorem HasCornerAt.not_sameRay {c : ℝ → E} {u v : E} {t : ℝ} (h : HasCornerAt c u v t)
    (hinj : ∃ S ∈ 𝓝 t, InjOn c S) : u ≠ 0 ∧ v ≠ 0 ∧ ¬SameRay ℝ u (-v) := by
  obtain ⟨S, hS, hinj⟩ := hinj
  -- If a displacement along the incoming edge equals one along the outgoing edge, both vanish.
  have key {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : (-x) • u = y • v) : x = 0 ∧ y = 0 := by
    have hS₀ : ∀ᶠ h in 𝓝 (0 : ℝ), t + h ∈ S :=
      (continuous_const.add continuous_id).continuousAt.eventually (by simpa using hS)
    have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
    obtain ⟨d, hd, ⟨h₁, h₂⟩, h₃, h₄⟩ := (pos.and (nhdsWithin_mono _ Ioi_subset_Ici_self
      (((h.eventually_left hx).and (h.eventually_right hy)).and
        (((tendsto_mul_const (-x)).eventually hS₀).and
          ((tendsto_mul_const y).eventually hS₀))))).exists
    have heq : d * -x = d * y := by
      refine add_left_cancel (hinj h₃ h₄ ?_)
      rw [h₁, h₂, mul_smul, mul_smul, hxy]
    have := mul_left_cancel₀ hd.ne' heq
    constructor <;> linarith
  refine ⟨?_, ?_, fun ray => ?_⟩
  · rintro rfl
    exact one_ne_zero (key zero_le_one le_rfl (by simp)).1
  · rintro rfl
    exact one_ne_zero (key le_rfl zero_le_one (by simp)).2
  · have h₁ : (-‖v‖) • u = ‖u‖ • v := by
      rw [neg_smul, ← norm_neg v, ← ray.norm_smul_eq, smul_neg, neg_neg]
    obtain ⟨hv, hu⟩ := key (norm_nonneg v) (norm_nonneg u) h₁
    obtain rfl := norm_eq_zero.mp hu
    obtain rfl := norm_eq_zero.mp hv
    exact one_ne_zero (key zero_le_one le_rfl (by simp)).1

/-- **A curve that turns back cannot be smoothed.** Suppose that the two velocities at a corner of
`c` point in opposite directions, or that one of them vanishes. Then for every map `G` the curve
`G ∘ c` has derivative zero at the corner whenever it is differentiable there. Hence the condition
`¬SameRay ℝ u (-v)` of `HasCornerAt.not_sameRay` is necessary for a smoothing of the corner with
nonvanishing derivative. -/
theorem HasCornerAt.deriv_comp_eq_zero_of_sameRay {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : ℝ → E} {u v : E} {t : ℝ} (h : HasCornerAt c u v t)
    (ray : SameRay ℝ u (-v)) (G : E → F) : deriv (fun s => G (c s)) t = 0 := by
  -- Speeds with which the curve visits the same points on both sides of the corner.
  obtain ⟨x, y, hx, hy, hxy, heq⟩ :
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < x + y ∧ (-x) • u = y • v := by
    rcases ray with rfl | hv | ⟨x, y, hx, hy, h⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by simp, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by simp, by simp [neg_eq_zero.mp hv]⟩
    · exact ⟨x, y, hx.le, hy.le, add_pos hx hy, by rw [neg_smul, h, smul_neg, neg_neg]⟩
  by_cases hd : DifferentiableAt ℝ (fun s => G (c s)) t
  · have along (k : ℝ) : HasDerivWithinAt (fun d : ℝ => G (c (t + d * k)))
        (k • deriv (fun s => G (c s)) t) (Ici 0) 0 := by
      have hk : HasDerivAt (fun d : ℝ => t + d * k) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add t
      exact (HasDerivAt.scomp_of_eq (0 : ℝ) hd.hasDerivAt hk (by simp)).hasDerivWithinAt
    have agree : (fun d : ℝ => G (c (t + d * -x))) =ᶠ[𝓝[≥] 0] fun d => G (c (t + d * y)) := by
      filter_upwards [h.eventually_left hx, h.eventually_right hy] with d h₁ h₂
      rw [h₁, h₂, mul_smul, mul_smul, heq]
    have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (along (-x))
      ((along y).congr_of_eventuallyEq agree (by simp))
    rw [neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.mp this).resolve_left hxy.ne'
  · exact deriv_zero_of_not_differentiableAt hd

/-! ### The isotopy at one corner -/

/-- Let `H s` be homeomorphisms that depend jointly continuously on `s` and the point. If their
inverses have a common Lipschitz constant, then the inverses are jointly continuous as well. -/
private theorem continuous_symm_of_antilipschitzWith {S X : Type*} [TopologicalSpace S]
    [PseudoMetricSpace X] {H : S → X ≃ₜ X} (hH : Continuous fun z : S × X => H z.1 z.2) {K : ℝ≥0}
    (hK : ∀ s, AntilipschitzWith K (H s)) : Continuous fun z : S × X => (H z.1).symm z.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨s, y⟩ => ?_
  have hc : Continuous fun z : S × X => K * dist z.2 (H z.1 ((H s).symm y)) :=
    continuous_const.mul (continuous_snd.dist (hH.comp (continuous_fst.prodMk continuous_const)))
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (hc.tendsto' (s, y) 0 (by simp)))
  simpa using (hK z.1).le_mul_dist ((H z.1).symm z.2) ((H s).symm y)

/-- **Isotopy at one point.** Let `q` be a vector of norm less than one in a Hilbert space, and let
`ρ > 0`. There is an isotopy `H` of `E`, starting at the identity, that fixes `x₀` and all points at
distance at least `5 ρ` from `x₀`, moves no point by more than `5 ρ`, and ends at a homeomorphism
`H 1` with the following properties: `H 1 x = x + dist x x₀ • q` on the closed ball of radius `ρ`
around `x₀`, and `H 1` is smooth with injective derivative at each `x ≠ x₀`. Both `H s x` and
`(H s).symm x` are jointly continuous in `(s, x)`. -/
theorem exists_isotopy_at_point [CompleteSpace E] (x₀ : E) {q : E} (hq : ‖q‖ < 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ H : unitInterval → E ≃ₜ E, Continuous (fun z : unitInterval × E => H z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (H z.1).symm z.2) ∧
      H 0 = Homeomorph.refl E ∧ (∀ s, H s x₀ = x₀) ∧
      (∀ s x, 5 * ρ ≤ dist x x₀ → H s x = x) ∧ (∀ s x, dist (H s x) x ≤ 5 * ρ) ∧
      (∀ x, dist x x₀ ≤ ρ → H 1 x = x + dist x x₀ • q) ∧
      ∀ x, x ≠ x₀ → ContDiffAt ℝ ∞ (H 1) x ∧ Injective (fderiv ℝ (H 1) x) := by
  obtain ⟨φ, hsmooth, hlip, hinner, houter⟩ := exists_contDiff_lipschitzWith_one_cutoff hρ
  let ψ : E → ℝ := fun x => φ (dist x x₀)
  have hψ : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y => by
    have h₁ := hlip.dist_le_mul (dist x x₀) (dist y x₀)
    have h₂ := dist_dist_dist_le_left x y x₀
    rw [NNReal.coe_one, one_mul] at *
    exact h₁.trans h₂
  have hψinner (x : E) (hx : dist x x₀ ≤ ρ) : ψ x = dist x x₀ :=
    hinner _ (by rwa [abs_of_nonneg dist_nonneg])
  have hψouter (x : E) (hx : 5 * ρ ≤ dist x x₀) : ψ x = 0 :=
    houter _ (by rwa [abs_of_nonneg dist_nonneg])
  have hψ0 : ψ x₀ = 0 := by rw [hψinner x₀ (by simpa using hρ.le), dist_self]
  have hψbound (x : E) : |ψ x| ≤ 5 * ρ := by
    rcases le_total (5 * ρ) (dist x x₀) with hx | hx
    · rw [hψouter x hx, abs_zero]
      positivity
    · have := hψ.dist_le_mul x x₀
      rw [hψ0, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at this
      exact this.trans hx
  -- The perturbation `x ↦ ψ x • (s • q)` has Lipschitz constant less than one.
  have hpert (s : unitInterval) : LipschitzWith ‖q‖₊ fun x => ψ x • ((s : ℝ) • q) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h₁ := hψ.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h₁
    have h₂ : ‖(s : ℝ) • q‖ ≤ ‖q‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (norm_nonneg q) s.2.2
    rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, mul_comm, ← dist_eq_norm]
    exact mul_le_mul h₂ h₁ dist_nonneg (norm_nonneg q)
  have happrox (s : unitInterval) : ApproximatesLinearOn (fun x => x + ψ x • ((s : ℝ) • q))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ ‖q‖₊ := by
    intro x _ y _
    have := (hpert s).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    refine le_trans (le_of_eq (congrArg norm ?_)) this
    change x + ψ x • ((s : ℝ) • q) - (y + ψ y • ((s : ℝ) • q)) - (x - y) = _
    abel
  have hconst : Subsingleton E ∨
      ‖q‖₊ < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · refine Or.inr ?_
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
        NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E))
      rw [this, inv_one]
      exact hq
  let H (s : unitInterval) : E ≃ₜ E := (happrox s).toHomeomorph _ hconst
  have hH (s : unitInterval) (x : E) : H s x = x + ψ x • ((s : ℝ) • q) := rfl
  have hH1 : ⇑(H 1) = fun x => x + ψ x • q := by
    funext x
    simp [hH]
  have hHc : Continuous fun z : unitInterval × E => H z.1 z.2 := by
    have := hψ.continuous
    simp only [hH]
    fun_prop
  have hHs : Continuous fun z : unitInterval × E => (H z.1).symm z.2 :=
    continuous_symm_of_antilipschitzWith hHc fun s x y =>
      (happrox s).antilipschitzWith hconst ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  refine ⟨H, hHc, hHs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [hH]
  · intro s
    rw [hH, hψ0, zero_smul, add_zero]
  · intro s x hx
    rw [hH, hψouter x hx, zero_smul, add_zero]
  · intro s x
    rw [hH, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg s.2.1]
    have h₁ : (s : ℝ) * ‖q‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg q) s.2.2).trans hq.le
    calc ‖ψ x‖ * ((s : ℝ) * ‖q‖) ≤ ‖ψ x‖ * 1 := by gcongr
      _ ≤ 5 * ρ := by simpa using hψbound x
  · intro x hx
    rw [hH1]
    simp only [hψinner x hx]
  · intro x hx
    have hψx : ContDiffAt ℝ ∞ ψ x :=
      hsmooth.contDiffAt.comp x (contDiffAt_id.dist ℝ contDiffAt_const hx)
    have hg : ContDiffAt ℝ ∞ (fun x => ψ x • q) x := hψx.smul contDiffAt_const
    rw [hH1]
    refine ⟨contDiffAt_id.add hg, ?_⟩
    have hfd : fderiv ℝ (fun x => x + ψ x • q) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun x => ψ x • q) x :=
      ((hasFDerivAt_id x).add (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hnorm : ‖fderiv ℝ (fun x => ψ x • q) x‖ ≤ ‖q‖ := by
      have : LipschitzWith ‖q‖₊ fun x => ψ x • q := by simpa using hpert 1
      exact norm_fderiv_le_of_lipschitz ℝ this
    rw [hfd]
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have h₁ : w = -fderiv ℝ (fun x => ψ x • q) x w := eq_neg_of_add_eq_zero_left hw
    have h₂ : ‖w‖ ≤ ‖q‖ * ‖w‖ := by
      calc ‖w‖ = ‖fderiv ℝ (fun x => ψ x • q) x w‖ := by rw [← norm_neg (fderiv ℝ _ x w), ← h₁]
        _ ≤ ‖q‖ * ‖w‖ := ContinuousLinearMap.le_of_opNorm_le _ hnorm w
    by_contra hw0
    nlinarith [norm_pos_iff.mpr hw0]

end TameKnots
