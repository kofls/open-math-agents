import OMAStatements.S_mo_294245

open MeasureTheory

namespace OMA.S_mo_294245.Proof

private abbrev G3 := Multiplicative (ZMod 3)

private local instance : TopologicalSpace G3 := ⊥
private local instance : MeasurableSpace G3 := ⊤
private local instance : DiscreteTopology G3 := ⟨rfl⟩
private local instance : DiscreteMeasurableSpace G3 := ⟨fun _ => trivial⟩
private local instance : IsTopologicalGroup G3 :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
private local instance : BorelSpace G3 :=
  ⟨by
    apply le_antisymm
    · intro s _
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
    · exact le_top⟩

private lemma convPow_dirac (x : G3) :
    ∀ k : ℕ, convPow (Measure.dirac x) k = Measure.dirac (x ^ k) := by
  intro k
  induction k with
  | zero => simp [convPow]
  | succ k ih =>
    simp only [convPow, ih, Measure.dirac_mconv_dirac, pow_succ']

private lemma mconv_singleton_ge {μ ν : Measure G3}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : G3) :
    μ {a} * ν {b} ≤ (μ.mconv ν) {a * b} := by
  have hdef : μ.mconv ν = Measure.map (fun p : G3 × G3 => p.1 * p.2) (μ.prod ν) := rfl
  rw [hdef, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hsub : ({a} : Set G3) ×ˢ ({b} : Set G3) ⊆
      (fun p : G3 × G3 => p.1 * p.2) ⁻¹' {a * b} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    rfl
  calc μ {a} * ν {b} = (μ.prod ν) (({a} : Set G3) ×ˢ ({b} : Set G3)) :=
        (Measure.prod_prod {a} {b}).symm
    _ ≤ (μ.prod ν) ((fun p : G3 × G3 => p.1 * p.2) ⁻¹' {a * b}) := measure_mono hsub

private lemma main_proof :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (μ ν : Measure G) (n : ℕ),
      IsInfDiv μ ∧ 1 ≤ n ∧ IsProbabilityMeasure ν ∧ convPow ν n = μ ∧ ¬ IsInfDiv ν := by
  let g : G3 := Multiplicative.ofAdd (1 : ZMod 3)
  let μ : Measure G3 := Measure.dirac 1
  let ν : Measure G3 := Measure.dirac g
  refine ⟨G3, inferInstance, ⊥, inferInstance, ⊤, inferInstance, μ, ν, 3, ?_, by decide,
    inferInstance, ?_, ?_⟩
  · refine ⟨inferInstance, fun k _ => ⟨μ, inferInstance, ?_⟩⟩
    rw [convPow_dirac 1 k, one_pow]
  · rw [convPow_dirac g 3]
    have hg3 : g ^ 3 = 1 := by
      show Multiplicative.ofAdd (1 : ZMod 3) ^ 3 = Multiplicative.ofAdd (0 : ZMod 3)
      rw [← ofAdd_nsmul]
      decide
    rw [hg3]
  · intro hinf
    rcases hinf.2 3 (by decide) with ⟨ρ, hρ_prob, hρ3⟩
    haveI : IsProbabilityMeasure ρ := hρ_prob
    have hex : ∃ x : G3, ρ {x} ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h1 : ρ Set.univ = 1 := measure_univ
      have h2 : ρ Set.univ = ∑ x : G3, ρ {x} := by
        rw [show (Set.univ : Set G3) = ⋃ x ∈ (Finset.univ : Finset G3), ({x} : Set G3) by
          ext x; simp]
        rw [measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
          (fun _ _ => MeasurableSet.of_discrete)]
      rw [h2] at h1
      simp [hall] at h1
    rcases hex with ⟨x, hx⟩
    have hx3 : x * (x * x) = 1 := by
      have : x ^ 3 = 1 := by
        change (Multiplicative.ofAdd (Multiplicative.toAdd x)) ^ 3 = Multiplicative.ofAdd (0 : ZMod 3)
        rw [← ofAdd_nsmul]
        congr 1
        generalize Multiplicative.toAdd x = z
        fin_cases z <;> decide
      simpa [pow_succ, mul_assoc] using this
    have hstep1 : convPow ρ 1 = ρ := by
      simp [convPow, Measure.mconv_dirac_one]
    have hstep2 : ρ {x} * ρ {x} ≤ (convPow ρ 2) {x * x} := by
      change ρ {x} * ρ {x} ≤ (ρ.mconv (convPow ρ 1)) {x * x}
      rw [hstep1]
      exact mconv_singleton_ge x x
    have hstep3 : ρ {x} * (ρ {x} * ρ {x}) ≤ (convPow ρ 3) {1} := by
      haveI : IsProbabilityMeasure (convPow ρ 2) := by
        change IsProbabilityMeasure (ρ.mconv (convPow ρ 1))
        rw [hstep1]
        infer_instance
      have hge := mconv_singleton_ge (μ := ρ) (ν := convPow ρ 2) x (x * x)
      rw [hx3] at hge
      calc ρ {x} * (ρ {x} * ρ {x})
          ≤ ρ {x} * (convPow ρ 2) {x * x} := mul_le_mul' le_rfl hstep2
        _ ≤ (ρ.mconv (convPow ρ 2)) {1} := hge
    rw [hρ3] at hstep3
    have hdirac0 : ν {1} = 0 := by
      dsimp only [ν]
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]
      simp only [Set.mem_singleton_iff]
      intro heq
      have : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd heq
      revert this; decide
    rw [hdirac0] at hstep3
    have hprod0 : ρ {x} * (ρ {x} * ρ {x}) = 0 := le_antisymm hstep3 zero_le
    rcases mul_eq_zero.mp hprod0 with h0 | h0
    · exact hx h0
    · rcases mul_eq_zero.mp h0 with h0 | h0 <;> exact hx h0

end OMA.S_mo_294245.Proof

theorem OMA.solution : type_of% @OMA.S_mo_294245.main :=
  OMA.S_mo_294245.Proof.main_proof
