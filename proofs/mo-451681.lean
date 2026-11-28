import OMAStatements.S_mo_451681

/-!
Proof of MathOverflow 451681 (`mo-451681`):
Every second-countable finite-dimensional manifold `M` is locally compact, so every open subset
`U ⊆ M` is locally compact and second-countable, hence σ-compact. Its image under a continuous
(in particular smooth) map `f : M → N` into a Hausdorff space `N` is a countable union of compact
(hence closed, hence Borel measurable) subsets of `N`, therefore Borel measurable.
-/

namespace MO451681

open Set
open scoped Topology Manifold ContDiff

theorem main : ∀ (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E' N]
    [IsManifold (𝓘(ℝ, E')) ω N] [MeasurableSpace N] [BorelSpace N],
    ∀ f : M → N, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E')) ω f →
      ∀ U : Set M, IsOpen U → MeasurableSet (f '' U) := by
  intro E E' _ _ _ _ _ _ M N _ _ _ _ _ _ _ _ _ _ _ _ f hf U hU
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  haveI : SigmaCompactSpace U := inferInstance
  have hsigU : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hsigIm : IsSigmaCompact (f '' U) := hsigU.image hf.continuous
  obtain ⟨K, hKcomp, hKeq⟩ := hsigIm
  rw [← hKeq]
  exact MeasurableSet.iUnion fun n => (hKcomp n).isClosed.measurableSet

end MO451681

theorem OMA.solution : type_of% @OMA.S_mo_451681.main := MO451681.main
