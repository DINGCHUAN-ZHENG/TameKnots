/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Covering.AddCircle
public import TameKnots.Corner

/-!
# Smoothing a polygonal link by one ambient isotopy

A finite family of pairwise disjoint injective polygonal closed curves in a real Hilbert space
becomes a family of smooth regular curves after applying one homeomorphism of the ambient space.
Each curve keeps its parametrisation: the smoothed curve is `t ↦ H 1 (a i t)`. The homeomorphism is
the end of an isotopy that starts at the identity, moves no point by more than a prescribed `ε` and
fixes every point at distance at least `ε` from the link.

The corners are treated one at a time. Straightening one corner fixes the other corner points
together with a neighbourhood of each of them, and it preserves smoothness and regularity at all
parameters where the curves are already smooth and regular.
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Filter Function Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Regular points of curves -/

/-- The curve `c` is smooth near `t` and has nonzero derivative at `t`. -/
private def RegularAt (c : ℝ → E) (t : ℝ) : Prop := ContDiffAt ℝ ∞ c t ∧ deriv c t ≠ 0

/-- A corner with equal nonzero velocities is a regular point. -/
private theorem HasCornerAt.regularAt {c : ℝ → E} {w : E} {t : ℝ} (h : HasCornerAt c w w t)
    (hw : w ≠ 0) : RegularAt c t := by
  have h₀ : ∀ᶠ h in 𝓝 (0 : ℝ), c (t + h) = c t + h • w := by
    rw [← nhdsLE_sup_nhdsGE]
    exact eventually_sup.mpr h
  have shift : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
  have h₁ : c =ᶠ[𝓝 t] fun s => c t + (s - t) • w := by
    filter_upwards [shift.eventually h₀] with s hs
    simpa using hs
  have hd : HasDerivAt (fun s => c t + (s - t) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const t).smul_const w).const_add (c t)
  refine ⟨ContDiffAt.congr_of_eventuallyEq (ContDiff.contDiffAt ?_) h₁, ?_⟩
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  · rwa [h₁.deriv_eq, hd.deriv]

/-- A map with injective derivative preserves regular points. -/
private theorem RegularAt.comp {c : ℝ → E} {t : ℝ} (hc : RegularAt c t) {G : E → E}
    (hG : ContDiffAt ℝ ∞ G (c t)) (hG' : Injective (fderiv ℝ G (c t))) :
    RegularAt (fun s => G (c s)) t := by
  refine ⟨ContDiffAt.comp t hG hc.1, ?_⟩
  have hd : HasDerivAt (fun s => G (c s)) (fderiv ℝ G (c t) (deriv c t)) t :=
    (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hc.1.differentiableAt (by simp)).hasDerivAt
  rw [hd.deriv]
  exact fun h => hc.2 (hG' (h.trans (map_zero _).symm))

/-- The displacement that straightens a corner has norm less than one. -/
private theorem norm_correction_lt_one {u v : E} (hu : u ≠ 0) (huv : ¬SameRay ℝ u (-v)) :
    ‖(‖u‖ + ‖v‖)⁻¹ • (u - v)‖ < 1 := by
  have hpos : 0 < ‖u‖ + ‖v‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_inv_mul, div_lt_one hpos]
  simpa [sub_eq_add_neg] using norm_add_lt_of_not_sameRay huv

/-- The map `x ↦ x + dist x x₀ • q` with `q = (‖u‖ + ‖v‖)⁻¹ • (u - v)` turns a corner at `x₀` with
velocities `u` and `v` into a regular point. -/
private theorem HasCornerAt.regularAt_straighten {c : ℝ → E} {u v : E} {t : ℝ}
    (h : HasCornerAt c u v t) (hu : u ≠ 0) (hv : v ≠ 0) (huv : ¬SameRay ℝ u (-v)) {G : E → E}
    {ρ : ℝ} (hρ : 0 < ρ) (hG : ∀ x, dist x (c t) ≤ ρ →
      G x = x + dist x (c t) • ((‖u‖ + ‖v‖)⁻¹ • (u - v))) :
    RegularAt (fun s => G (c s)) t := by
  set q : E := (‖u‖ + ‖v‖)⁻¹ • (u - v) with hq
  have hpos : 0 < ‖u‖ + ‖v‖ := add_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  -- The common velocity, seen from both sides.
  have common : u - ‖u‖ • q = v + ‖v‖ • q := by
    have : (‖u‖ + ‖v‖) • q = u - v := by rw [hq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [sub_eq_iff_eq_add, add_assoc, ← add_smul, add_comm ‖v‖, this]
    abel
  have hne : v + ‖v‖ • q ≠ 0 := by
    intro h0
    have h₁ : ‖v‖ = ‖v‖ * ‖q‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, norm_norm]
    have := mul_lt_mul_of_pos_left (norm_correction_lt_one hu huv) (norm_pos_iff.mpr hv)
    rw [← hq, ← h₁, mul_one] at this
    exact this.false
  have hGt : G (c t) = c t := by rw [hG _ (by simpa using hρ.le), dist_self, zero_smul, add_zero]
  have near (w : E) : ∀ᶠ h in 𝓝 (0 : ℝ), |h| * ‖w‖ ≤ ρ := by
    have : Tendsto (fun h : ℝ => |h| * ‖w‖) (𝓝 0) (𝓝 0) :=
      (continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)
    exact this.eventually (ge_mem_nhds hρ)
  refine HasCornerAt.regularAt (w := v + ‖v‖ • q) ⟨?_, ?_⟩ hne
  · filter_upwards [h.1, nhdsWithin_le_nhds (near u), self_mem_nhdsWithin] with s h₁ h₂ (h₃ : s ≤ 0)
    have hdist : dist (c t + s • u) (c t) = -s * ‖u‖ := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonpos h₃]
    rw [h₁, hGt, hG _ (by rwa [hdist, ← abs_of_nonpos h₃]), hdist, ← common]
    simp only [smul_sub, mul_smul, neg_smul]
    abel
  · filter_upwards [h.2, nhdsWithin_le_nhds (near v), self_mem_nhdsWithin] with s h₁ h₂ (h₃ : 0 ≤ s)
    have hdist : dist (c t + s • v) (c t) = s * ‖v‖ := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg h₃]
    rw [h₁, hGt, hG _ (by rwa [hdist, ← abs_of_nonneg h₃]), hdist]
    simp only [smul_add, mul_smul]
    abel

/-! ### Induction over the corners -/

/-- The lift of an injective closed curve is injective near every parameter. -/
private theorem exists_injOn_lift {p : ℝ} {X : Type*} {a : AddCircle p → X} (ha : Injective a)
    (t : ℝ) : ∃ S ∈ 𝓝 t, InjOn (fun t : ℝ => a t) S := by
  obtain ⟨e, ht, he⟩ := AddCircle.isLocalHomeomorph_coe p t
  refine ⟨e.source, e.open_source.mem_nhds ht, fun x hx y hy hxy => e.injOn hx hy ?_⟩
  rw [← he]
  exact ha hxy

variable [CompleteSpace E]

private theorem exists_smoothing_isotopy_aux {ι : Type*} {p : ι → ℝ}
    (C : Finset (Σ i, AddCircle (p i))) :
    ∀ {a : ∀ i, AddCircle (p i) → E}, (∀ i, Continuous (a i)) →
      (Injective fun z : Σ i, AddCircle (p i) => a z.1 z.2) →
      (∀ i (t : ℝ), (⟨i, t⟩ : Σ i, AddCircle (p i)) ∉ C → RegularAt (fun t : ℝ => a i t) t) →
      (∀ i (t : ℝ), (⟨i, t⟩ : Σ i, AddCircle (p i)) ∈ C →
        ∃ u v, HasCornerAt (fun t : ℝ => a i t) u v t) →
      ∀ {ε : ℝ}, 0 < ε → ∃ H : unitInterval → E ≃ₜ E,
        Continuous (fun z : unitInterval × E => H z.1 z.2) ∧
        Continuous (fun z : unitInterval × E => (H z.1).symm z.2) ∧ H 0 = Homeomorph.refl E ∧
        (∀ s x, dist (H s x) x ≤ ε) ∧ (∀ s x, (∀ z ∈ C, ε ≤ dist x (a z.1 z.2)) → H s x = x) ∧
        ∀ i (t : ℝ), RegularAt (fun t : ℝ => H 1 (a i t)) t := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    intro a _ _ hreg _ ε hε
    exact ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, rfl,
      fun s x => by simpa using hε.le, fun _ _ _ => rfl,
      fun i t => hreg i t (Finset.notMem_empty _)⟩
  | insert z C hz ih =>
    intro a hcont hinj hreg hcorner ε hε
    obtain ⟨k, θ⟩ := z
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    -- The corner that is straightened at this stage.
    obtain ⟨u, v, huv⟩ := hcorner k r (Finset.mem_insert_self _ _)
    obtain ⟨hu, hv, hray⟩ := huv.not_sameRay
      (exists_injOn_lift (fun x y h => by simpa using @hinj ⟨k, x⟩ ⟨k, y⟩ h) r)
    set x₀ : E := a k r with hx₀
    -- A radius such that the other corner points are far away.
    obtain ⟨ρ, hρ, hρε, hfar⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 5 * ρ ≤ ε / 2 ∧
        ∀ w ∈ C, 5 * ρ < dist (a w.1 w.2) x₀ := by
      have lim : Tendsto (fun ρ : ℝ => 5 * ρ) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul 5).tendsto' 0 0 (mul_zero 5)).mono_left nhdsWithin_le_nhds
      have pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
      refine (pos.and ((lim.eventually (ge_mem_nhds (half_pos hε))).and
        ((Finset.eventually_all C).mpr fun w hw => lim.eventually (gt_mem_nhds ?_)))).exists
      exact dist_pos.mpr fun h => hz (@hinj w ⟨k, r⟩ h ▸ hw)
    obtain ⟨H, hHc, hHs, hH0, hHx₀, hHout, hHdist, hHin, hHsmooth⟩ :=
      exists_isotopy_at_point x₀ (norm_correction_lt_one hu hray) hρ
    have hCfix (w : Σ i, AddCircle (p i)) (hw : w ∈ C) : H 1 (a w.1 w.2) = a w.1 w.2 :=
      hHout 1 _ (hfar w hw).le
    -- The new family satisfies the induction hypothesis.
    obtain ⟨T, hTc, hTs, hT0, hTdist, hTout, hTreg⟩ := ih (a := fun i θ => H 1 (a i θ))
      (fun i => (H 1).continuous.comp (hcont i)) ((H 1).injective.comp hinj)
      (by
        intro i t ht
        by_cases h : a i t = x₀
        · obtain ⟨rfl, ht'⟩ := Sigma.mk.inj_iff.mp (@hinj ⟨i, t⟩ ⟨k, r⟩ h)
          refine (huv.of_coe_eq (eq_of_heq ht').symm).regularAt_straighten hu hv hray hρ ?_
          rw [h]
          exact hHin
        · have hreg' := hreg i t fun h' => (Finset.mem_insert.mp h').elim
            (fun e => h (by rw [hx₀]; exact congrArg (fun w => a w.1 w.2) e)) ht
          exact hreg'.comp (hHsmooth _ h).1 (hHsmooth _ h).2)
      (by
        intro i t ht
        obtain ⟨u', v', h'⟩ := hcorner i t (Finset.mem_insert_of_mem ht)
        refine ⟨u', v', ?_⟩
        have hc : Continuous fun s : ℝ => dist (a i ↑(t + s)) x₀ :=
          ((hcont i).comp ((AddCircle.continuous_mk' (p i)).comp
            (continuous_const.add continuous_id))).dist continuous_const
        have near : ∀ᶠ s in 𝓝 (0 : ℝ), 5 * ρ < dist (a i ↑(t + s)) x₀ :=
          hc.continuousAt.eventually (lt_mem_nhds (by simpa using hfar _ ht))
        have fix := hCfix _ ht
        constructor
        · filter_upwards [h'.1, nhdsWithin_le_nhds near] with s h₁ h₂
          rw [hHout 1 _ h₂.le, h₁, fix]
        · filter_upwards [h'.2, nhdsWithin_le_nhds near] with s h₁ h₂
          rw [hHout 1 _ h₂.le, h₁, fix])
      (half_pos hε)
    refine ⟨fun s => (H s).trans (T s), hTc.comp (continuous_fst.prodMk hHc),
      hHs.comp (continuous_fst.prodMk hTs), ?_, fun s x => ?_, fun s x hx => ?_, hTreg⟩
    · ext x
      simp [hH0, hT0]
    · calc dist (T s (H s x)) x ≤ dist (T s (H s x)) (H s x) + dist (H s x) x :=
          dist_triangle _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hTdist _ _) ((hHdist _ _).trans hρε)
        _ = ε := add_halves ε
    · have h₁ : H s x = x :=
        hHout s x (by linarith [hx _ (Finset.mem_insert_self _ _)])
      have h₂ : T s x = x := by
        refine hTout s x fun w hw => ?_
        rw [hCfix w hw]
        linarith [hx w (Finset.mem_insert_of_mem hw)]
      change T s (H s x) = x
      rw [h₁, h₂]

/-- **Ambient smoothing of polygonal links.** Let `a i : AddCircle (p i) → E` be finitely many
injective, pairwise disjoint polygonal closed curves in a real Hilbert space, and let `ε > 0`. There
is an isotopy `H` of `E`, starting at the identity, that moves no point by more than `ε`, fixes all
points at distance at least `ε` from the link, and ends at a homeomorphism `H 1` for which every
curve `t ↦ H 1 (a i t)` is infinitely differentiable with nowhere vanishing derivative. Both `H s x`
and `(H s).symm x` are jointly continuous in `(s, x)`, so `(s, x) ↦ (s, H s x)` is a homeomorphism
of `unitInterval × E`. -/
theorem exists_smoothing_isotopy {ι : Type*} [Finite ι] {p : ι → ℝ} [∀ i, Fact (0 < p i)]
    {a : ∀ i, AddCircle (p i) → E} (hpoly : ∀ i, IsPolygonal (a i)) (hinj : ∀ i, Injective (a i))
    (hdisj : Pairwise (Disjoint on fun i => range (a i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : unitInterval → E ≃ₜ E, Continuous (fun z : unitInterval × E => H z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (H z.1).symm z.2) ∧
      H 0 = Homeomorph.refl E ∧ (∀ s x, dist (H s x) x ≤ ε) ∧
      (∀ s x, (∀ i θ, ε ≤ dist x (a i θ)) → H s x = x) ∧
      ∀ i, ContDiff ℝ ∞ (fun t : ℝ => H 1 (a i t)) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => H 1 (a i t)) t ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  choose C hC using fun i => (hpoly i).exists_finset
  have hinj' : Injective fun z : Σ i, AddCircle (p i) => a z.1 z.2 := by
    rintro ⟨i, x⟩ ⟨k, y⟩ h
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.mp (hdisj hik) ⟨x, rfl⟩ ⟨y, h.symm⟩
    exact congrArg (Sigma.mk i) (hinj i h)
  obtain ⟨H, hc, hs, h0, hdist, hout, hreg⟩ :=
    exists_smoothing_isotopy_aux (Finset.univ.sigma C) (fun i => (hpoly i).continuous) hinj'
      (fun i t ht => by
        obtain ⟨v, hv⟩ := hC i t fun h => ht (Finset.mem_sigma.mpr ⟨Finset.mem_univ i, h⟩)
        exact hv.regularAt (hv.not_sameRay (exists_injOn_lift (hinj i) t)).1)
      (fun i t _ => (hpoly i).exists_hasCornerAt t) hε
  exact ⟨H, hc, hs, h0, hdist, fun s x hx => hout s x fun z _ => hx z.1 z.2, fun i =>
    ⟨contDiff_iff_contDiffAt.mpr fun t => (hreg i t).1, fun t => (hreg i t).2⟩⟩

end TameKnots
