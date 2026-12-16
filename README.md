# TameKnots

Every polygonal link in three-space becomes a smooth link under one homeomorphism of the ambient space, without changing the parametrisations of its components. Every polygonal link, and every regular link of class C¹, has pairwise disjoint open product tubes around its components. This Lean library proves these two classical facts, together with the uniform tube lemma and the smoothing isotopy behind them.

## Conventions

A closed curve is a function `a : AddCircle p → E` with `0 < p`. Its lift is `fun t : ℝ => a t`. The components of a link are indexed by an arbitrary finite type `ι`, and the i-th component may have its own period `p i`. A *link* below means a family of injective closed curves whose images are pairwise disjoint. These two conditions appear as explicit hypotheses in the theorems.

`IsPolygonal a` says that there are parameters t₀ ≤ t₁ ≤ … ≤ tₙ = t₀ + p such that `a` is affine on each interval [tᵢ, tᵢ₊₁]. The speeds of the pieces are arbitrary. Continuity is a consequence. The definition does not include injectivity. An equivalent condition (`isPolygonal_iff_forall_hasCornerAt`) is that at every parameter the lift is affine on a short interval to the left and on a short interval to the right. Images of polygonal curves under affine maps are polygonal (`IsPolygonal.affineMap_comp`).

## What is proved

**Uniform tube lemma** (`exists_isOpenEmbedding_of_isLocalHomeomorphOn`). Let B be a compact space, F a real normed space and Y a Hausdorff space. Let f : B × F → Y be a local homeomorphism at every point (b, 0), and suppose that b ↦ f(b, 0) is injective. Then there is an open embedding j : B × F → Y with j(b, 0) = f(b, 0). Its image can be placed in any given neighbourhood of the core. F may have infinite dimension. There is an explicit form with a radius and a form for finite families with disjoint cores.

**Regular curves** (`exists_tube_of_contDiff`, `exists_disjoint_tubes_of_contDiff`). Let a : ℝ/pℤ → ℝ³ be injective, with a lift of class C¹ whose derivative never vanishes. Then there is an open embedding j : ℝ/pℤ × ℂ → ℝ³ with j(θ, 0) = a(θ). For a link with these properties the tubes can be chosen pairwise disjoint. Without injectivity there is still a continuous map ℝ/pℤ × ℂ → ℝ³ that extends a and is a local homeomorphism along ℝ/pℤ × {0} (`exists_isLocalHomeomorphOn_of_contDiff`).

**Smoothing** (`exists_smoothing_isotopy`, `exists_smoothing_homeomorph`). Let aᵢ be the components of a polygonal link in a real Hilbert space E, and let ε > 0. There are homeomorphisms Hₛ of E for 0 ≤ s ≤ 1 such that

- Hₛ(x) and Hₛ⁻¹(x) are jointly continuous in (s, x),
- H₀ is the identity,
- no Hₛ moves a point by more than ε,
- every Hₛ fixes all points at distance at least ε from the link,
- each curve t ↦ H₁(aᵢ(t)) is infinitely differentiable with nowhere vanishing derivative.

If E has finite dimension, `exists_smoothing_homeomorph` gives for every ε > 0 a single homeomorphism H of E with the last three properties (H in place of Hₛ and H₁) such that x ↦ H(x) − x has compact support.

**Polygonal links** (`exists_tube_of_isPolygonal`, `exists_disjoint_tubes_of_isPolygonal`, `exists_disjoint_tubes_of_polygons`). The components of a polygonal link in ℝ³ are the cores of pairwise disjoint open embeddings ℝ/pᵢℤ × ℂ → ℝ³, with the given parametrisations. The first theorem is the case of one component. The third states the result for Mathlib's `Polygon`, given by its vertices.

**Polygons and polygonal curves**. For a polygon `P` with n ≥ 1 vertices the curve `closedPolygon P` of period n runs along the edges in unit time each. It passes through the vertex `P i` at time i, it is polygonal, and its image is `P.boundary ℝ` (`closedPolygon_natCast`, `isPolygonal_closedPolygon`, `range_closedPolygon`). Conversely, the image of every polygonal closed curve is the boundary of a polygon (`IsPolygonal.exists_range_eq_boundary`). The curve `closedPolygon P` is injective if and only if the points `P.edgePath ℝ i s` with 0 ≤ s < 1 are pairwise different, that is, two of them agree only if the edges and the positions agree (`injective_closedPolygon_iff`).

**Links in other spaces** (`exists_disjoint_tubes_of_chart`, `IsClassicallyTame.exists_disjoint_tubes`). Let m : ℝ³ → M be an open embedding into a topological space. Let L be a link in M with continuous components, and let b be a family of injective polygonal closed curves in ℝ³ such that Lᵢ and m ∘ bᵢ have the same image for every i. Then L has pairwise disjoint open product tubes with its own parametrisations as cores. A family of closed curves in the three-sphere is called classically tame here if a homeomorphism of the sphere carries the stereographic image of a family of injective polygonal closed curves onto it, component by component. Links with this property have tubes if their components are continuous, and they are also the images of smooth regular links in the same sense (`IsClassicallyTame.exists_smooth_model`).

In all these tube theorems the tube of each component can be placed in any given neighbourhood of that component.

**A cutoff function** (`exists_contDiff_lipschitzWith_one_cutoff`). For every ρ > 0 there is an infinitely differentiable function φ : ℝ → ℝ with Lipschitz constant 1 such that φ(r) = r for |r| ≤ ρ and φ(r) = 0 for |r| ≥ 5ρ. The factor 5 is not optimal.

## What is not proved

- A tube is a topological open embedding with a prescribed core. Nothing is claimed about its framing, its orientation or the smoothness of the chart, and no uniqueness of tubes is proved.
- The converse of the smoothing theorem is not proved: the library does not show that a smooth link can be carried to a polygonal one.
- For a polygon with more than three vertices, injectivity of `closedPolygon` is a hypothesis that the user has to check. The library reduces it to pairs of edges and proves it only for nondegenerate triangles.
- `IsClassicallyTame` uses a polygonal model and a global homeomorphism of the sphere. Its equivalence with local flatness is not discussed.
- The tube theorems are restricted to ℝ³ because the frame is built with the cross product. The smoothing theorem is not restricted in this way.

## Module guide

- [Cutoff](TameKnots/Cutoff.lean) integrates a combination of three smooth bumps with values in [−1, 1].
- [UniformTube](TameKnots/UniformTube.lean) contains the uniform tube lemma. Compactness of the core gives injectivity on a uniform tube, and the fibres are then contracted into a ball.
- [SmoothTube](TameKnots/SmoothTube.lean) constructs normal coordinates along a curve of class C¹. The chord field T(θ) = a(θ + h) − a(θ) replaces the tangent, so that the frame T × v, T × (T × v) is again of class C¹. The vector v avoids all multiples of T(θ), which is possible because these multiples form the image of a two-dimensional space under a differentiable map.
- [Polygonal](TameKnots/Polygonal.lean) defines polygonal closed curves and proves the local characterisation.
- [ClosedPolygon](TameKnots/ClosedPolygon.lean) connects the definition with Mathlib's `Polygon`, reduces injectivity to pairs of edges and proves it for nondegenerate triangles.
- [Corner](TameKnots/Corner.lean) straightens one corner. The map is x ↦ x + φ(|x − x₀|) q with |q| < 1, where q depends only on the two velocities at the corner. The file also shows that a corner at which the curve turns back cannot be smoothed.
- [Smoothing](TameKnots/Smoothing.lean) treats all corners by induction.
- [Tame](TameKnots/Tame.lean) derives the tubes around polygonal links and around classically tame links in the three-sphere.
- [The main module](TameKnots.lean) imports everything and states the results for a compactly supported homeomorphism and for polygons given by vertices.

## Example

```lean
import TameKnots

open TameKnots Topology

/-- Every nondegenerate triangle in three-space is the core of an open product tube. -/
example (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ j : AddCircle ((3 : ℕ) : ℝ) × ℂ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding j ∧ ∀ θ, j (θ, 0) = closedPolygon T.toPolygon θ := by
  obtain ⟨j, hj, hcore, -⟩ := exists_disjoint_tubes_of_polygons (ι := Unit)
    (fun _ => T.toPolygon) (fun _ => injective_closedPolygon_triangle T)
    (fun i k h => absurd (Subsingleton.elim i k) h) (fun _ => Filter.univ_mem)
  exact ⟨j (), hj (), hcore ()⟩

/-- Two disjoint polygonal knots of period one become smooth, with nowhere vanishing derivative, under
one homeomorphism that moves no point by more than `ε`. -/
example (a b : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3))
    (ha : IsPolygonal a) (hb : IsPolygonal b) (ha' : a.Injective) (hb' : b.Injective)
    (hab : Disjoint (Set.range a) (Set.range b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ x, dist (H x) x ≤ ε) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => H (a t)) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H (a t)) t ≠ 0) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => H (b t)) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H (b t)) t ≠ 0) := by
  obtain ⟨H, -, hdist, -, hH⟩ := exists_smoothing_homeomorph (p := fun _ : Bool => 1)
    (a := fun i => cond i a b) (by simp [ha, hb]) (by simp [ha', hb'])
    (by simp [pairwise_iff_lt, Bool.forall_bool, Function.onFun, hab.symm]) hε
  exact ⟨H, hdist, hH true, hH false⟩
```

## Boundary cases

- The family may be empty, and every component has its own positive period. The smoothing theorem also applies in the plane and in infinite-dimensional Hilbert spaces.
- Injectivity cannot be dropped from the smoothing theorem. If a curve reaches a corner and then returns along the same segment, its derivative at the corner is zero after any homeomorphism of the space for which that derivative exists (`HasCornerAt.deriv_comp_eq_zero_of_sameRay`, which holds for any map in place of the homeomorphism). In Lean, injectivity enters in two ways. By `HasCornerAt.not_sameRay`, at a corner of an injective curve both velocities are nonzero and they do not point in opposite directions. Moreover, the corners of a link have distinct images, so each can be straightened in a ball that contains no other corner.
- Consecutive edges of a polygonal curve may be collinear, and intervals of length zero are allowed in the subdivision. Constant curves are polygonal (`isPolygonal_const`), but they are not injective.
- A polygon with two vertices traverses one segment twice, so `closedPolygon` is not injective for it. Injectivity requires at least three vertices (`three_le_of_injective_closedPolygon`), and three affinely independent vertices suffice (`injective_closedPolygon_triangle`).
- Classical tameness is defined by equality of images, and it is invariant under homeomorphisms of the sphere (`IsClassicallyTame.homeomorph_comp`). The given parametrisations of the components only have to be continuous and injective. Disjointness of the components is not part of `IsClassicallyTame`; it is a separate hypothesis.

## Related work

Tame and polygonal links, and the passage between polygonal and smooth links, are standard background in knot theory, see Burde, Zieschang and Heusener, *Knots*, Chapter 1.

[TauCeti](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/Geometry/Manifold/TubularNeighborhood/WholeBundle/Basic.lean) proves the tubular neighbourhood theorem for compact embedded submanifolds of Euclidean spaces, and [a smooth form](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/Geometry/Manifold/TubularNeighborhood/Riemannian/Coordinates.lean) in Riemannian manifolds. The tube is parametrized there by the normal bundle, without a trivialization. For smooth curves those results are more general than the tube theorem here, which is limited to curves in three-space, needs one continuous derivative and gives a product tube S¹ × ℂ. TauCeti also proves [the opposite direction to the smoothing theorem](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/KnotTheory/InscribedPolygon.lean#L135): a smooth knot is ambient isotopic to all sufficiently fine inscribed polygons. [exotic-s4](https://github.com/kim-em/exotic-s4/blob/cf326f705931a7f333189b31a42d9f526399e0be/ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean) works with regular projections of polygonal links. None of these projects is a dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 38 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **TameKnots**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
