/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval

/-!
# Polygonal closed curves

A closed curve `a : AddCircle p → E` in a real vector space is *polygonal* if one period of its
lift can be cut into finitely many intervals on each of which the lift is affine. The speeds of the
pieces are arbitrary; consecutive pieces may be collinear, and no embeddedness is assumed.

The definition is equivalent to a local one, `isPolygonal_iff_forall_hasCornerAt`: at every
parameter `t` the lift is affine on a short interval to the left of `t` and on a short interval to
the right of `t`, possibly with different velocities.
-/

@[expose] public section

namespace TameKnots

open Filter Set Topology

/-- A closed curve `a : AddCircle p → E` is *polygonal* if there are finitely many parameters
`t 0 ≤ t 1 ≤ ⋯ ≤ t n = t 0 + p`, covering one period, such that `a` is affine on each interval
`[t i, t (i + 1)]`. Only the values `t 0, …, t n` matter. The definition is meant for `0 < p`: for
`p = 0` it holds for every function, and for `p < 0` for none. -/
def IsPolygonal {p : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E] (a : AddCircle p → E) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ), Monotone t ∧ t n = t 0 + p ∧
    ∀ i < n, ∃ v : E, ∀ s ∈ Icc (t i) (t (i + 1)), a s = a (t i) + (s - t i) • v

/-- The curve `c : ℝ → E` has a (possibly trivial) *corner* at `t` with incoming velocity `u` and
outgoing velocity `v`: it is affine with velocity `u` on a short interval to the left of `t`, and
affine with velocity `v` on a short interval to the right of `t`. If `u = v` then `c` is affine
near `t`. -/
def HasCornerAt {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ → E) (u v : E) (t : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[≤] (0 : ℝ), c (t + h) = c t + h • u) ∧
    ∀ᶠ h in 𝓝[≥] (0 : ℝ), c (t + h) = c t + h • v

section Algebra

variable {p : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E] {a : AddCircle p → E}

/-- Corners of the lift of a closed curve only depend on the point of the circle. -/
theorem HasCornerAt.of_coe_eq {u v : E} {s t : ℝ} (h : HasCornerAt (fun t : ℝ => a t) u v s)
    (hst : (s : AddCircle p) = t) : HasCornerAt (fun t : ℝ => a t) u v t := by
  simpa only [HasCornerAt, AddCircle.coe_add, hst] using h

private theorem coe_toIcoMod (hp : 0 < p) (x t : ℝ) :
    ((toIcoMod hp x t : ℝ) : AddCircle p) = t := by
  rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

private theorem coe_toIocMod (hp : 0 < p) (x t : ℝ) :
    ((toIocMod hp x t : ℝ) : AddCircle p) = t := by
  rw [toIocMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

/-- A monotone sequence of parameters `t 0 ≤ ⋯ ≤ t n` covers `[t 0, t n)` by the half-open
intervals `[t i, t (i + 1))`. -/
private theorem exists_mem_Ico {t : ℕ → ℝ} {x : ℝ} :
    ∀ {n : ℕ}, x ∈ Ico (t 0) (t n) → ∃ i < n, x ∈ Ico (t i) (t (i + 1))
  | 0, hx => absurd (hx.1.trans_lt hx.2) (lt_irrefl _)
  | n + 1, hx => by
    rcases lt_or_ge x (t n) with h | h
    · obtain ⟨i, hi, hxi⟩ := exists_mem_Ico ⟨hx.1, h⟩
      exact ⟨i, hi.trans n.lt_succ_self, hxi⟩
    · exact ⟨n, n.lt_succ_self, h, hx.2⟩

/-- On an interval where the curve is affine, increments are multiples of the velocity. -/
private theorem affine_increment {c : ℝ → E} {x y : ℝ} {v : E}
    (hv : ∀ s ∈ Icc x y, c s = c x + (s - x) • v) {s h : ℝ} (hs : s ∈ Icc x y)
    (hsh : s + h ∈ Icc x y) : c (s + h) = c s + h • v := by
  rw [hv _ hsh, hv _ hs, add_assoc, ← add_smul]
  congr 2
  ring

/-- Constant closed curves are polygonal. -/
theorem isPolygonal_const [hp : Fact (0 < p)] (x : E) : IsPolygonal fun _ : AddCircle p => x :=
  ⟨1, fun i => i * p, Nat.mono_cast.mul_const hp.out.le, by simp, fun _ _ => ⟨0, by simp⟩⟩

/-- The image of a polygonal closed curve under an affine map is polygonal. -/
theorem IsPolygonal.affineMap_comp {F : Type*} [AddCommGroup F] [Module ℝ F] (ha : IsPolygonal a)
    (f : E →ᵃ[ℝ] F) : IsPolygonal fun θ => f (a θ) := by
  obtain ⟨n, t, ht, hn, hpiece⟩ := ha
  refine ⟨n, t, ht, hn, fun i hi => ?_⟩
  obtain ⟨v, hv⟩ := hpiece i hi
  refine ⟨f.linear v, fun s hs => ?_⟩
  simp only [hv s hs, add_comm (a (t i)), ← vadd_eq_add, f.map_vadd, map_smul]
  exact add_comm _ _

/-- Each parameter of a polygonal closed curve is a corner of its lift. -/
theorem IsPolygonal.exists_hasCornerAt [hp : Fact (0 < p)] (ha : IsPolygonal a) (t : ℝ) :
    ∃ u v, HasCornerAt (fun t : ℝ => a t) u v t := by
  obtain ⟨n, τ, hmono, hn, hτ⟩ := ha
  -- The piece containing a short interval to the left of `t`.
  obtain ⟨u, hu⟩ : ∃ u, ∀ᶠ h in 𝓝[≤] (0 : ℝ), a ↑(t + h) = a t + h • u := by
    have hx := toIocMod_mem_Ioc hp.out (τ 0) t
    rw [← hn, ← hmono.biUnion_Ico_Ioc_map_succ 0 n] at hx
    obtain ⟨i, ⟨-, hi⟩, hxi : _ ∈ Ioc (τ i) (τ (i + 1))⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, hu⟩ := hτ i hi
    refine ⟨u, ?_⟩
    have hcoe : ((toIocMod hp.out (τ 0) t : ℝ) : AddCircle p) = t := coe_toIocMod _ _ _
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr hxi.1))]
      with h (h₁ : h ≤ 0) (h₂ : τ i - _ < h)
    rw [AddCircle.coe_add, ← hcoe, ← AddCircle.coe_add]
    exact affine_increment (c := fun t : ℝ => a t) hu (Ioc_subset_Icc_self hxi)
      ⟨by linarith, by linarith [hxi.2]⟩
  -- The piece containing a short interval to the right of `t`.
  obtain ⟨v, hv⟩ : ∃ v, ∀ᶠ h in 𝓝[≥] (0 : ℝ), a ↑(t + h) = a t + h • v := by
    have hx := toIcoMod_mem_Ico hp.out (τ 0) t
    rw [← hn] at hx
    obtain ⟨i, hi, hxi⟩ := exists_mem_Ico hx
    obtain ⟨v, hv⟩ := hτ i hi
    refine ⟨v, ?_⟩
    have hcoe : ((toIcoMod hp.out (τ 0) t : ℝ) : AddCircle p) = t := coe_toIcoMod _ _ _
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxi.2))]
      with h (h₁ : 0 ≤ h) (h₂ : h < _ - _)
    rw [AddCircle.coe_add, ← hcoe, ← AddCircle.coe_add]
    exact affine_increment (c := fun t : ℝ => a t) hv (Ico_subset_Icc_self hxi)
      ⟨by linarith [hxi.1], by linarith⟩
  exact ⟨u, v, hu, hv⟩

/-- Away from finitely many points of the circle a polygonal closed curve is locally affine. -/
theorem IsPolygonal.exists_finset [hp : Fact (0 < p)] (ha : IsPolygonal a) :
    ∃ C : Finset (AddCircle p), ∀ t : ℝ, (t : AddCircle p) ∉ C →
      ∃ v, HasCornerAt (fun t : ℝ => a t) v v t := by
  classical
  obtain ⟨n, τ, -, hn, hτ⟩ := ha
  refine ⟨(Finset.range n).image fun i => (τ i : AddCircle p), fun t ht => ?_⟩
  have hx := toIcoMod_mem_Ico hp.out (τ 0) t
  rw [← hn] at hx
  obtain ⟨i, hi, hxi⟩ := exists_mem_Ico hx
  set x := toIcoMod hp.out (τ 0) t
  have hcoe : (x : AddCircle p) = t := coe_toIcoMod _ _ _
  have hne : τ i < x := hxi.1.lt_of_ne fun h =>
    ht (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [h, hcoe]⟩)
  obtain ⟨v, hv⟩ := hτ i hi
  have near : ∀ᶠ h in 𝓝 (0 : ℝ), a ↑(x + h) = a x + h • v := by
    filter_upwards [Ioo_mem_nhds (sub_neg.mpr hne) (sub_pos.mpr hxi.2)] with h hh
    exact affine_increment (c := fun t : ℝ => a t) hv (Ico_subset_Icc_self hxi)
      ⟨by linarith [hh.1], by linarith [hh.2]⟩
  exact ⟨v, HasCornerAt.of_coe_eq ⟨nhdsWithin_le_nhds near, nhdsWithin_le_nhds near⟩ hcoe⟩

end Algebra

/-! ### The local characterisation -/

section Gluing

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The curve `c` is piecewise affine on `[x, y]` with finitely many pieces. -/
private def PiecewiseAffineOn (c : ℝ → E) (x y : ℝ) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = x ∧ t n = y ∧
    ∀ i < n, ∃ v : E, ∀ s ∈ Icc (t i) (t (i + 1)), c s = c (t i) + (s - t i) • v

/-- An affine piece can be appended to a piecewise affine curve. -/
private theorem PiecewiseAffineOn.append {c : ℝ → E} {x y z : ℝ} (h : PiecewiseAffineOn c x y)
    (hyz : y ≤ z) (hv : ∃ v : E, ∀ s ∈ Icc y z, c s = c y + (s - y) • v) :
    PiecewiseAffineOn c x z := by
  obtain ⟨n, t, ht, h0, hn, hpiece⟩ := h
  refine ⟨n + 1, fun k => if k ≤ n then t k else z, ?_, by simpa using h0, by simp, ?_⟩
  · refine monotone_nat_of_le_succ fun k => ?_
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk.le, Nat.succ_le_iff.mpr hk] using ht k.le_succ
    · simpa [hn] using hyz
    · simp [hk.not_ge, (hk.trans k.lt_succ_self).not_ge]
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hk | rfl
    · simpa [hk.le, Nat.succ_le_iff.mpr hk] using hpiece i hk
    · simpa [hn] using hv

/-- A curve that is affine on both sides of `x` near `x` is piecewise affine on every interval in
the corresponding neighbourhood of `x`. This appends two affine pieces, one of which may be
degenerate. -/
private theorem PiecewiseAffineOn.append_corner {c : ℝ → E} {w x y z : ℝ} {u v : E}
    (h : PiecewiseAffineOn c w y) (hyz : y ≤ z)
    (hu : ∀ s ∈ Icc y z, s ≤ x → c s = c x + (s - x) • u)
    (hv : ∀ s ∈ Icc y z, x ≤ s → c s = c x + (s - x) • v) : PiecewiseAffineOn c w z := by
  have degenerate (b : ℝ) : ∃ v : E, ∀ s ∈ Icc b b, c s = c b + (s - b) • v :=
    ⟨0, fun s hs => by simp [le_antisymm hs.2 hs.1]⟩
  have difference {b s : ℝ} {v : E} (hb : c b = c x + (b - x) • v)
      (hs : c s = c x + (s - x) • v) : c s = c b + (s - b) • v := by
    rw [hs, hb, add_assoc, ← add_smul]
    congr 2
    ring
  rcases le_total x y with hxy | hxy
  · exact h.append hyz ⟨v, fun s hs => difference (hv y (left_mem_Icc.mpr hyz) hxy)
      (hv s hs (hxy.trans hs.1))⟩
  rcases le_total z x with hzx | hzx
  · exact h.append hyz ⟨u, fun s hs => difference (hu y (left_mem_Icc.mpr hyz) hxy)
      (hu s hs (hs.2.trans hzx))⟩
  · exact (h.append hxy ⟨u, fun s hs => difference (hu y (left_mem_Icc.mpr hyz) hxy)
      (hu s ⟨hs.1, hs.2.trans hzx⟩ hs.2)⟩).append hzx ⟨v, fun s hs =>
        hv s ⟨hxy.trans hs.1, hs.2⟩ hs.1⟩

end Gluing

/-- **Local characterisation of polygonal curves.** A closed curve is polygonal if and only if at
every parameter its lift is affine on a short interval to the left and on a short interval to the
right. Finiteness of the set of corners is automatic, by compactness of one period. -/
theorem isPolygonal_iff_forall_hasCornerAt {p : ℝ} [hp : Fact (0 < p)] {E : Type*}
    [AddCommGroup E] [Module ℝ E] {a : AddCircle p → E} :
    IsPolygonal a ↔ ∀ t : ℝ, ∃ u v, HasCornerAt (fun t : ℝ => a t) u v t := by
  refine ⟨fun ha => ha.exists_hasCornerAt, fun h => ?_⟩
  choose u v hu hv using h
  set c : ℝ → E := fun t => a t
  -- A radius around each parameter on which the two affine formulas hold.
  have radius (x : ℝ) : ∃ δ > 0, ∀ s, |s - x| < δ →
      (s ≤ x → c s = c x + (s - x) • u x) ∧ (x ≤ s → c s = c x + (s - x) • v x) := by
    have h₁ := eventually_nhdsWithin_iff.mp (hu x)
    have h₂ := eventually_nhdsWithin_iff.mp (hv x)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := @hball (s - x) (by simpa using hs)
    rw [add_sub_cancel] at this
    exact ⟨fun h => this.1 (sub_nonpos.mpr h), fun h => this.2 (sub_nonneg.mpr h)⟩
  choose δ hδ hδc using radius
  obtain ⟨t, ht0, ht, ⟨m, hm⟩, hcover⟩ := exists_monotone_Icc_subset_open_cover_Icc hp.out.le
    (c := fun x : ℝ => {s : Icc 0 p | |(s : ℝ) - x| < δ x})
    (fun x => isOpen_lt (by fun_prop) continuous_const)
    (fun s _ => mem_iUnion.mpr ⟨s, by simpa using hδ s⟩)
  have pieces (n : ℕ) : PiecewiseAffineOn c 0 (t n) := by
    induction n with
    | zero => exact ⟨0, fun _ => 0, monotone_const, rfl, ht0.symm, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := hcover n
      have near (s : ℝ) (hs : s ∈ Icc (t n : ℝ) (t (n + 1))) : |s - x| < δ x :=
        hx (a := ⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩) ⟨hs.1, hs.2⟩
      exact ih.append_corner (ht n.le_succ) (fun s hs => (hδc x s (near s hs)).1)
        (fun s hs => (hδc x s (near s hs)).2)
  obtain ⟨n, τ, hτ, hτ0, hτn, hpiece⟩ := pieces m
  exact ⟨n, τ, hτ, by rw [hτ0, hτn, hm m le_rfl, zero_add], hpiece⟩

/-! ### Continuity -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve is continuous at each of its corners. -/
theorem HasCornerAt.continuousAt {c : ℝ → E} {u v : E} {t : ℝ} (h : HasCornerAt c u v t) :
    ContinuousAt c t := by
  have h₀ : ContinuousAt (fun h => c (t + h)) 0 := by
    refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · exact (ContinuousAt.continuousWithinAt (by fun_prop)).congr_of_eventuallyEq h.1 (by simp)
    · exact (ContinuousAt.continuousWithinAt (by fun_prop)).congr_of_eventuallyEq h.2 (by simp)
  have h₁ : ContinuousAt (fun s => c (t + (s - t))) t :=
    ContinuousAt.comp (g := fun h => c (t + h)) (f := fun s => s - t) (x := t)
      (by simpa using h₀) (by fun_prop)
  simpa using h₁

/-- Polygonal closed curves are continuous. -/
theorem IsPolygonal.continuous {p : ℝ} [Fact (0 < p)] {a : AddCircle p → E}
    (ha : IsPolygonal a) : Continuous a := by
  refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples p)).continuous_iff.mpr ?_
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u, v, h⟩ := ha.exists_hasCornerAt t
  exact h.continuousAt

end Continuity

end TameKnots
