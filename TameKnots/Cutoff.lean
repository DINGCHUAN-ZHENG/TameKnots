/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth cutoff of the identity with Lipschitz constant one

We construct an infinitely differentiable function `φ : ℝ → ℝ` that is `1`-Lipschitz, equals the
identity on `[-1, 1]` and vanishes outside `[-5, 5]`. The Lipschitz constant is exactly the one
forced by the identity near the origin, so no constant is lost. Rescaling gives the same statement
with `[-ρ, ρ]` and `[-5ρ, 5ρ]`.

The construction integrates `β(x) - (β(x - 3) + β(x + 3)) / 2`, where `β` is a smooth even bump
with values in `[0, 1]` that equals one on `[-1, 1]` and vanishes outside `[-2, 2]`. The integrand
has values in `[-1, 1]` and its three bumps cancel outside `[-5, 5]`.
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Function MeasureTheory Set
open scoped ContDiff Interval

/-- A smooth even bump with values in `[0, 1]`, equal to one on `[-1, 1]` and to zero outside
`[-2, 2]`. -/
def cutoffBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private theorem bump_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : cutoffBump x = 1 :=
  cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump] using hx)

private theorem bump_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : cutoffBump x = 0 :=
  cutoffBump.zero_of_le_dist (by simpa [cutoffBump] using hx)

/-- The primitive of `cutoffBump` that vanishes at the origin. -/
def cutoffPrimitive (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, cutoffBump x

private theorem integrable_bump (a b : ℝ) : IntervalIntegrable cutoffBump volume a b :=
  cutoffBump.continuous.intervalIntegrable a b

private theorem hasDerivAt_primitive (r : ℝ) : HasDerivAt cutoffPrimitive (cutoffBump r) r :=
  intervalIntegral.integral_hasDerivAt_right (integrable_bump 0 r)
    cutoffBump.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    cutoffBump.continuous.continuousAt

private theorem contDiff_primitive : ContDiff ℝ ∞ cutoffPrimitive := by
  have h : deriv cutoffPrimitive = cutoffBump := funext fun r => (hasDerivAt_primitive r).deriv
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun r => (hasDerivAt_primitive r).differentiableAt, h ▸ cutoffBump.contDiff⟩

private theorem primitive_neg (r : ℝ) : cutoffPrimitive (-r) = -cutoffPrimitive r := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun x => cutoffBump x)
  simp only [cutoffBump.neg, neg_zero] at h
  rw [cutoffPrimitive, cutoffPrimitive, h, intervalIntegral.integral_symm]

private theorem primitive_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) : cutoffPrimitive r = r := by
  have h : EqOn cutoffBump (fun _ => 1) [[0, r]] := fun x hx =>
    bump_of_abs_le_one ((by simpa using abs_sub_left_of_mem_uIcc hx : |x| ≤ |r|).trans hr)
  rw [cutoffPrimitive, intervalIntegral.integral_congr h]
  simp

/-- The primitive is constant on `[2, ∞)`. -/
private theorem primitive_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    cutoffPrimitive r = cutoffPrimitive 2 := by
  have h : EqOn cutoffBump (fun _ => 0) [[2, r]] := fun x hx => by
    rw [uIcc_of_le hr] at hx
    exact bump_of_two_le_abs (hx.1.trans (le_abs_self x))
  rw [cutoffPrimitive, cutoffPrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable_bump 0 2) (integrable_bump 2 r),
    intervalIntegral.integral_congr h]
  simp

/-- The primitive is constant on `(-∞, -2]`. -/
private theorem primitive_of_le_neg_two {r : ℝ} (hr : r ≤ -2) :
    cutoffPrimitive r = -cutoffPrimitive 2 := by
  rw [← primitive_of_two_le (r := -r) (by linarith), primitive_neg, neg_neg]

/-- A smooth function `ℝ → ℝ` that is `1`-Lipschitz, equals the identity on `[-1, 1]` and vanishes
outside `[-5, 5]`. -/
def identityCutoff (r : ℝ) : ℝ :=
  cutoffPrimitive r - (cutoffPrimitive (r - 3) + cutoffPrimitive (r + 3)) / 2

/-- The cutoff `identityCutoff` is infinitely differentiable. -/
theorem contDiff_identityCutoff : ContDiff ℝ ∞ identityCutoff :=
  contDiff_primitive.sub (((contDiff_primitive.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_primitive.comp (contDiff_id.add contDiff_const))).div_const 2)

/-- The cutoff `identityCutoff` is the identity on `[-1, 1]`. -/
theorem identityCutoff_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) : identityCutoff r = r := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hr
  rw [identityCutoff, primitive_of_abs_le_one hr,
    primitive_of_le_neg_two (r := r - 3) (by linarith),
    primitive_of_two_le (r := r + 3) (by linarith)]
  ring

/-- The cutoff `identityCutoff` vanishes outside `(-5, 5)`. -/
theorem identityCutoff_of_five_le_abs {r : ℝ} (hr : 5 ≤ |r|) : identityCutoff r = 0 := by
  rw [identityCutoff]
  rcases le_abs.mp hr with h | h
  · rw [primitive_of_two_le (r := r) (by linarith), primitive_of_two_le (r := r - 3) (by linarith),
      primitive_of_two_le (r := r + 3) (by linarith)]
    ring
  · rw [primitive_of_le_neg_two (r := r) (by linarith),
      primitive_of_le_neg_two (r := r - 3) (by linarith),
      primitive_of_le_neg_two (r := r + 3) (by linarith)]
    ring

/-- The cutoff `identityCutoff` is Lipschitz with constant one. -/
theorem lipschitzWith_identityCutoff : LipschitzWith 1 identityCutoff := by
  refine lipschitzWith_of_nnNorm_deriv_le (contDiff_identityCutoff.differentiable (by simp)) ?_
  intro r
  have h : HasDerivAt identityCutoff
      (cutoffBump r - (cutoffBump (r - 3) + cutoffBump (r + 3)) / 2) r :=
    (hasDerivAt_primitive r).sub ((((hasDerivAt_primitive (r - 3)).comp_sub_const r 3).add
      ((hasDerivAt_primitive (r + 3)).comp_add_const r 3)).div_const 2)
  rw [h.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, abs_le]
  have h₁ := cutoffBump.nonneg' r
  have h₂ := cutoffBump.nonneg' (r - 3)
  have h₃ := cutoffBump.nonneg' (r + 3)
  have h₄ := cutoffBump.le_one (x := r)
  have h₅ := cutoffBump.le_one (x := r - 3)
  have h₆ := cutoffBump.le_one (x := r + 3)
  constructor <;> linarith

/-- **Smooth cutoff of the identity.** For every `ρ > 0` there is an infinitely differentiable
`1`-Lipschitz function `φ : ℝ → ℝ` with `φ r = r` for `|r| ≤ ρ` and `φ r = 0` for `|r| ≥ 5 ρ`. -/
theorem exists_contDiff_lipschitzWith_one_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧ (∀ r, |r| ≤ ρ → φ r = r) ∧
      ∀ r, 5 * ρ ≤ |r| → φ r = 0 := by
  refine ⟨fun r => ρ * identityCutoff (r / ρ), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_identityCutoff.comp (contDiff_id.div_const ρ))
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := lipschitzWith_identityCutoff.dist_le_mul (x / ρ) (y / ρ)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at *
    rw [← sub_div, abs_div, abs_of_pos hρ, le_div_iff₀ hρ] at h
    rw [← mul_sub, abs_mul, abs_of_pos hρ, mul_comm]
    exact h
  · intro r hr
    have h : |r / ρ| ≤ 1 := by rwa [abs_div, abs_of_pos hρ, div_le_one hρ]
    change ρ * identityCutoff (r / ρ) = r
    rw [identityCutoff_of_abs_le_one h, mul_div_cancel₀ _ hρ.ne']
  · intro r hr
    have h : 5 ≤ |r / ρ| := by rwa [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
    change ρ * identityCutoff (r / ρ) = 0
    rw [identityCutoff_of_five_le_abs h, mul_zero]

end TameKnots
