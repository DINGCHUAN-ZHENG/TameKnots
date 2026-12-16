/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TameKnots.Polygonal

/-!
# The closed curve traced by a polygon

Mathlib's `Polygon E n` is a cyclic list of `n` vertices. Its edges, traversed one after the other
in unit time each, form a closed curve `closedPolygon P : AddCircle (n : ℝ) → E`. This curve is
polygonal in the sense of `IsPolygonal` and its image is the boundary `P.boundary ℝ`. Conversely,
the image of every polygonal closed curve is the boundary of a polygon.

Injectivity of `closedPolygon P` is a condition on pairs of edges
(`injective_closedPolygon_iff`). It forces at least three vertices, and it holds for nondegenerate
triangles, so embedded polygonal curves exist in every dimension at least two.
-/

@[expose] public section

noncomputable section

namespace TameKnots

open Function Set

/-- The length `n` of a polygon with at least one vertex is a positive period. -/
theorem fact_natCast_pos (n : ℕ) [NeZero n] : Fact (0 < (n : ℝ)) :=
  ⟨Nat.cast_pos.mpr (NeZero.pos n)⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n]

/-- The closed curve of period `n` that traverses the edges of the polygon `P` one after the other.
On the interval `[i, i + 1]` it runs along the `i`-th edge with unit time parameter. -/
def closedPolygon (P : Polygon E n) : AddCircle (n : ℝ) → E :=
  haveI := fact_natCast_pos n
  AddCircle.liftIco (n : ℝ) 0 fun t => P.edgePath ℝ (Fin.ofNat n ⌊t⌋₊) (t - ⌊t⌋₊)

/-- On the interval `[i, i + 1]` the curve `closedPolygon P` runs along the `i`-th edge. -/
theorem closedPolygon_apply (P : Polygon E n) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    closedPolygon P ↑((i : ℕ) + s : ℝ) = P.edgePath ℝ i s := by
  have := fact_natCast_pos n
  -- The formula on the half-open interval.
  have key (k : Fin n) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
      closedPolygon P ↑((k : ℕ) + r : ℝ) = P.edgePath ℝ k r := by
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    have hfloor : ⌊((k : ℕ) : ℝ) + r⌋₊ = k := by
      rw [Nat.floor_eq_iff (by have := hr.1; positivity)]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hmem : ((k : ℕ) : ℝ) + r ∈ Ico (0 : ℝ) (0 + n) :=
      ⟨by have := hr.1; positivity, by linarith [hr.2]⟩
    rw [closedPolygon, AddCircle.liftIco_coe_apply hmem, hfloor, add_sub_cancel_left]
    congr 1
    exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt k.2))
  rcases hs.2.lt_or_eq with h | rfl
  · exact key i ⟨hs.1, h⟩
  · -- At the end of an edge the next edge begins.
    have hend : (((i : ℕ) + 1 : ℝ) : AddCircle (n : ℝ)) = (((finRotate n i : Fin n) : ℕ) : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      rcases eq_or_ne i (Fin.last m) with rfl | hi
      · rw [finRotate_last]
        simpa using AddCircle.coe_period ((m + 1 : ℕ) : ℝ)
      · rw [coe_finRotate_of_ne_last hi]
        simp
    have h := key (finRotate n i) (r := 0) ⟨le_rfl, one_pos⟩
    rw [add_zero, ← hend] at h
    rw [h]
    simp [Polygon.edgePath]

/-- At time `i` the curve `closedPolygon P` passes through the vertex `P i`. -/
theorem closedPolygon_natCast (P : Polygon E n) (i : Fin n) :
    closedPolygon P (((i : ℕ) : ℝ) : AddCircle (n : ℝ)) = P i := by
  simpa [Polygon.edgePath] using closedPolygon_apply P i (left_mem_Icc.mpr zero_le_one)

/-- The curve traced by a polygon is polygonal. -/
theorem isPolygonal_closedPolygon (P : Polygon E n) : IsPolygonal (closedPolygon P) := by
  refine ⟨n, fun i => i, Nat.mono_cast, by simp, fun i hi => ?_⟩
  refine ⟨P (finRotate n ⟨i, hi⟩) - P ⟨i, hi⟩, fun s hs => ?_⟩
  simp only [Nat.cast_add, Nat.cast_one] at hs ⊢
  have h₀ := closedPolygon_apply P ⟨i, hi⟩ (s := 0) (left_mem_Icc.mpr zero_le_one)
  have h₁ := closedPolygon_apply P ⟨i, hi⟩ (s := s - i) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [add_zero] at h₀
  rw [add_sub_cancel] at h₁
  rw [h₁, h₀]
  simp [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]

/-- Every point of the circle of length `n` lies in exactly one interval `[i, i + 1)`. This is the
existence part. -/
private theorem exists_eq_coe_add (θ : AddCircle (n : ℝ)) :
    ∃ (i : Fin n) (s : ℝ), s ∈ Ico (0 : ℝ) 1 ∧ θ = ((i : ℕ) + s : ℝ) := by
  have := fact_natCast_pos n
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico θ
  exact ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩, t - ⌊t⌋₊,
    ⟨by linarith [Nat.floor_le ht.1], by linarith [Nat.lt_floor_add_one t]⟩, by simp⟩

/-- The image of the curve traced by a polygon is the boundary of the polygon. -/
theorem range_closedPolygon (P : Polygon E n) : range (closedPolygon P) = P.boundary ℝ := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := exists_eq_coe_add θ
    rw [closedPolygon_apply P i (Ico_subset_Icc_self hs)]
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ (Ico_subset_Icc_self hs)⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, closedPolygon_apply P i hs⟩

omit [NeZero n] in
/-- **Polygonal curves trace polygons.** The image of every polygonal closed curve is the boundary
of a polygon. Its vertices are the values of the curve at the parameters of a subdivision. -/
theorem IsPolygonal.exists_range_eq_boundary {p : ℝ} [hp : Fact (0 < p)] {a : AddCircle p → E}
    (ha : IsPolygonal a) : ∃ (n : ℕ) (P : Polygon E n), range a = P.boundary ℝ := by
  obtain ⟨n, t, ht, hn, hpiece⟩ := ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hn
    linarith [hp.out]
  let P : Polygon E (m + 1) := ⟨fun i => a (t i)⟩
  have hnext (i : Fin (m + 1)) : P (finRotate (m + 1) i) = a (t (i + 1)) := by
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · simp [P, hn]
    · simp only [P, coe_finRotate_of_ne_last hi]
  -- The curve maps the `i`-th parameter interval onto the `i`-th edge.
  have hedge (i : Fin (m + 1)) : P.edgeSet ℝ i = (fun s : ℝ => a s) '' Icc (t i) (t (i + 1)) := by
    have hle : t i ≤ t (i + 1) := ht (Nat.le_succ i)
    obtain ⟨v, hv⟩ := hpiece i i.2
    rw [← segment_eq_Icc hle, segment_eq_image_lineMap, image_image,
      Polygon.edgeSet_eq_image_edgePath]
    refine image_congr fun r hr => ?_
    have hmem : AffineMap.lineMap (t i) (t (i + 1)) r ∈ Icc (t i) (t (i + 1)) := by
      rw [← segment_eq_Icc hle, segment_eq_image_lineMap]
      exact mem_image_of_mem _ hr
    rw [hv _ hmem, Polygon.edgePath, hnext, hv _ (right_mem_Icc.mpr hle)]
    simp [P, AffineMap.lineMap_apply_module', mul_smul, add_comm]
  refine ⟨m + 1, P, Subset.antisymm ?_ (iUnion_subset fun i => ?_)⟩
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (AddCircle.coe_image_Ioc_eq p (t 0)).symm ▸ mem_univ θ
    rw [← hn, ← ht.biUnion_Ico_Ioc_map_succ 0 (m + 1)] at hx
    obtain ⟨i, ⟨-, hi⟩, hxi : _ ∈ Ioc (t i) (t (i + 1))⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hedge ⟨i, hi⟩ ▸ mem_image_of_mem _ (Ioc_subset_Icc_self hxi)⟩
  · rw [hedge]
    exact image_subset_iff.mpr fun s _ => mem_range_self _

/-! ### Injectivity -/

/-- The curve traced by a polygon is injective if and only if a point that lies on two edges, the
endpoint of each edge not counted, lies on them for the trivial reason: the edges and the positions
on them agree. -/
theorem injective_closedPolygon_iff (P : Polygon E n) :
    Injective (closedPolygon P) ↔ ∀ i k, ∀ s ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ico (0 : ℝ) 1,
      P.edgePath ℝ i s = P.edgePath ℝ k r → i = k ∧ s = r := by
  have := fact_natCast_pos n
  constructor
  · intro h i k s hs r hr hsr
    rw [← closedPolygon_apply P i (Ico_subset_Icc_self hs),
      ← closedPolygon_apply P k (Ico_subset_Icc_self hr)] at hsr
    have bound (l : Fin n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
        ((l : ℕ) + x : ℝ) ∈ Ico (0 : ℝ) (0 + n) := by
      have hl : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
      exact ⟨add_nonneg (Nat.cast_nonneg _) hx.1, by linarith [hx.2]⟩
    have floor (l : Fin n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ⌊((l : ℕ) + x : ℝ)⌋₊ = l := by
      rw [add_comm, Nat.floor_add_natCast hx.1, Nat.floor_eq_zero.mpr hx.2, zero_add]
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i hs) (bound k hr)).mp (h hsr)
    obtain rfl : i = k := Fin.ext (by rw [← floor i hs, ← floor k hr, heq])
    exact ⟨rfl, add_left_cancel heq⟩
  · intro h θ η hθη
    obtain ⟨i, s, hs, rfl⟩ := exists_eq_coe_add θ
    obtain ⟨k, r, hr, rfl⟩ := exists_eq_coe_add η
    rw [closedPolygon_apply P i (Ico_subset_Icc_self hs),
      closedPolygon_apply P k (Ico_subset_Icc_self hr)] at hθη
    obtain ⟨rfl, rfl⟩ := h i k s hs r hr hθη
    rfl

/-- If the curve traced by a polygon is injective, then the polygon has at least three vertices. A
polygon with two vertices traverses one segment twice. -/
theorem three_le_of_injective_closedPolygon {P : Polygon E n} (h : Injective (closedPolygon P)) :
    3 ≤ n := by
  rw [injective_closedPolygon_iff] at h
  have half : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra! hlt
  interval_cases n
  · exact NeZero.ne 0 rfl
  · simpa using (h 0 0 0 (by simp) _ half (by simp [Polygon.edgePath])).2
  · refine zero_ne_one (h 0 1 _ half _ half ?_).1
    have e₀ : finRotate 2 0 = 1 := rfl
    have e₁ : finRotate 2 1 = 0 := rfl
    rw [Polygon.edgePath, Polygon.edgePath, e₀, e₁, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, add_comm]
    norm_num

/-- **Nondegenerate triangles are embedded.** The closed curve that traverses the boundary of a
triangle with affinely independent vertices is injective. -/
theorem injective_closedPolygon_triangle (T : Affine.Triangle ℝ E) :
    Injective (closedPolygon T.toPolygon) := by
  -- The barycentric weights of a point on the `i`-th edge.
  let w (i : Fin 3) (s : ℝ) : Fin 3 → ℝ := Pi.single i (1 - s) + Pi.single (i + 1) s
  have hsum (i : Fin 3) (s : ℝ) : ∑ k, w i s k = 1 := by
    simp [w, Finset.sum_add_distrib]
  have hpoint (i : Fin 3) (s : ℝ) : T.toPolygon.edgePath ℝ i s = ∑ k, w i s k • T.points k := by
    simp [w, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, Polygon.edgePath,
      AffineMap.lineMap_apply_module]
  refine (injective_closedPolygon_iff _).mpr fun i k s hs r hr h => ?_
  rw [hpoint, hpoint] at h
  have hzero := affineIndependent_iff.mp T.independent Finset.univ (w i s - w k r)
    (by simp [Finset.sum_sub_distrib, hsum]) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  -- The weights determine the edge and the position on it.
  have hw (l : Fin 3) : w i s l = w k r l := sub_eq_zero.mp (hzero l (Finset.mem_univ l))
  have h₀ := hw 0
  have h₁ := hw 1
  have h₂ := hw 2
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨hr₀, hr₁⟩ := hr
  fin_cases i <;> fin_cases k <;> simp [w] at h₀ h₁ h₂ ⊢ <;> linarith

end TameKnots
