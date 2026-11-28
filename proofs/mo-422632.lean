import OMAStatements.S_mo_422632

namespace OMA.S_mo_422632.Proof

open MeasureTheory

private lemma clause1
    (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (z : E) (f : E → WithTop ℝ) (g : Ω → ℝ)
    (hepi : EpigraphCone f) (hpet : PettisValue μ X z) (hg : Integrable g μ)
    (hae : ∀ᵐ ω ∂μ, f (X ω) ≤ (g ω : WithTop ℝ)) :
    f z ≤ ((∫ ω, g ω ∂μ : ℝ) : WithTop ℝ) := by
  rcases hepi with ⟨C, hC⟩
  rw [← hC]
  by_contra hnot
  obtain ⟨φ, hφ_nonneg, hφ_neg⟩ := C.hyperplane_separation_point hnot
  let L : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := φ (0, 1)
  have hφ_split : ∀ (x : E) (r : ℝ), φ (x, r) = L x + c * r := by
    intro x r
    have hdecomp : (x, r) = (x, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hLX := hpet L
  have hcomb_int : Integrable (fun ω => L (X ω) + c * g ω) μ :=
    hLX.1.add (hg.const_mul c)
  have hcomb_nonneg : ∀ᵐ ω ∂μ, 0 ≤ L (X ω) + c * g ω := by
    filter_upwards [hae] with ω hω
    have hmem : (X ω, g ω) ∈ C := (hC (X ω) (g ω)).mpr hω
    rw [← hφ_split]
    exact hφ_nonneg (X ω, g ω) hmem
  have hint_nonneg : 0 ≤ ∫ ω, (L (X ω) + c * g ω) ∂μ :=
    integral_nonneg_of_ae hcomb_nonneg
  have hint_eq : ∫ ω, (L (X ω) + c * g ω) ∂μ = φ (z, ∫ ω, g ω ∂μ) := by
    rw [integral_add hLX.1 (hg.const_mul c), integral_const_mul, ← hLX.2, hφ_split]
  linarith

private lemma clause2
    (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) (X : Ω → E) (hX : Integrable X μ) :
    PettisValue μ X (∫ ω, X ω ∂μ) :=
  fun L => ⟨L.integrable_comp hX, (L.integral_comp_comm hX).symm⟩

private lemma clause3 :
    ∃ (μ : Measure ℕ) (X : ℕ → H) (F : H →ₗ[ℝ] ℝ),
      ¬SigmaFinite μ ∧ Integrable X μ ∧ (∀ n, F (X n) = 0) ∧
      F (∫ n, X n ∂μ) = 1 ∧ (∫ n, F (X n) ∂μ) < F (∫ n, X n ∂μ) := by
  let μ : Measure ℕ :=
    Measure.sum (fun n : ℕ => if n = 0 then (⊤ : ENNReal) • Measure.dirac 0 else Measure.dirac n)
  have hμ_single0 : μ {0} = ⊤ := by
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    rw [ENNReal.tsum_eq_add_tsum_ite 0]
    simp
  have hμ_single_succ : ∀ n : ℕ, μ {n + 1} = 1 := by
    intro n
    rw [Measure.sum_apply _ (measurableSet_singleton (n + 1))]
    rw [tsum_eq_single (n + 1)]
    · simp
    · intro k hk
      split_ifs with h0
      · subst h0
        simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1))]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1)), Ne.symm hk]
  have hnot_sf : ¬ SigmaFinite μ := by
    intro hsf
    have hcov : (0 : ℕ) ∈ ⋃ i, spanningSets μ i := by
      rw [iUnion_spanningSets]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcov
    have hfin := measure_spanningSets_lt_top μ i
    have hle : μ {0} ≤ μ (spanningSets μ i) :=
      measure_mono (Set.singleton_subset_iff.mpr hi)
    rw [hμ_single0, top_le_iff] at hle
    exact hfin.ne hle
  let X : ℕ → H := fun n =>
    if n = 0 then 0 else ((1 / 2 : ℝ) ^ n) • lp.single 2 n (1 : ℝ)
  have hX_norm : ∀ n : ℕ, ‖X n‖ = if n = 0 then 0 else (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp only [X]
    split_ifs with h0
    · simp
    · rw [norm_smul, lp.norm_single]
      · simp [abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]
      · norm_num
  have hX_int : Integrable X μ := by
    refine ⟨continuous_of_discreteTopology.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    rw [ENNReal.tsum_eq_add_tsum_ite 0]
    have hzero : ∫⁻ x, ‖X x‖ₑ ∂(if (0 : ℕ) = 0 then (⊤ : ENNReal) • Measure.dirac 0 else Measure.dirac 0) = 0 := by
      simp [X]
    rw [hzero, zero_add]
    refine lt_of_eq_of_lt (tsum_congr (g := fun n : ℕ =>
        if n = 0 then (0 : ENNReal) else ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) fun n => ?_) ?_
    · split_ifs with h0
      · rfl
      · rw [lintegral_dirac' _ (measurable_of_countable _), ← ofReal_norm, hX_norm n,
          if_neg h0]
    have hle : ∑' n : ℕ, (if n = 0 then (0 : ENNReal) else ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ≤
        ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      split_ifs <;> simp
    refine lt_of_le_of_lt hle ?_
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  set z : H := ∫ n, X n ∂μ
  have hz_coord : ∀ k : ℕ, (z : ℕ → ℝ) (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    let ev : H →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun v => (v : ℕ → ℝ) (k + 1)
          map_add' := fun u v => by simp [lp.coeFn_add]
          map_smul' := fun r v => by simp [lp.coeFn_smul] }
        1
        (fun v => by
          rw [one_mul]
          exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v (k + 1))
    have hev_z : ev z = ∫ n, ev (X n) ∂μ := (ev.integral_comp_comm hX_int).symm
    change ev z = (1 / 2 : ℝ) ^ (k + 1)
    rw [hev_z]
    have hev_X : ∀ n : ℕ, ev (X n) = Set.indicator {k + 1} (fun _ => (1 / 2 : ℝ) ^ (k + 1)) n := by
      intro n
      change ((X n : H) : ℕ → ℝ) (k + 1) = Set.indicator {k + 1} (fun _ => (1 / 2 : ℝ) ^ (k + 1)) n
      dsimp only [X]
      simp only [Set.indicator, Set.mem_singleton_iff]
      by_cases h0 : n = 0
      · subst h0; simp
      · by_cases hnk : n = k + 1
        · subst hnk; simp [lp.coeFn_smul, lp.single_apply]
        · simp [h0, hnk, lp.coeFn_smul, lp.single_apply, Ne.symm hnk]
    simp_rw [hev_X]
    rw [integral_indicator_const _ (measurableSet_singleton (k + 1))]
    simp [Measure.real, hμ_single_succ k]
  have hz_not_mem : z ∉ Submodule.span ℝ (Set.range X) := by
    intro hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    let N : ℕ := c.support.sup id + 1
    have hcoord_sum : ((c.sum fun n a => a • X n : H) : ℕ → ℝ) (N + 1) = 0 := by
      rw [Finsupp.sum]
      have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → H),
          ((∑ i ∈ s, f i : H) : ℕ → ℝ) (N + 1) = ∑ i ∈ s, ((f i : H) : ℕ → ℝ) (N + 1) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
      rw [hsum_apply]
      apply Finset.sum_eq_zero
      intro n hn
      have hle : n ≤ c.support.sup id := Finset.le_sup (f := id) hn
      have hne : n ≠ N + 1 := by omega
      dsimp only [X]
      split_ifs with h0
      · simp
      · simp [lp.coeFn_smul, lp.single_apply, Ne.symm hne]
    rw [hc] at hcoord_sum
    rw [hz_coord N] at hcoord_sum
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
    linarith
  set S : Submodule ℝ H := Submodule.span ℝ (Set.range X)
  have hq_ne : Submodule.Quotient.mk (p := S) z ≠ 0 := by
    intro h0
    exact hz_not_mem ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let b := Module.Basis.ofVectorSpace ℝ (H ⧸ S)
  have hcoord_ne : ∃ i, b.coord i (Submodule.Quotient.mk (p := S) z) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hq_ne
    apply b.ext_elem
    intro i
    simpa [Module.Basis.coord_apply] using hall0 i
  rcases hcoord_ne with ⟨i0, hG⟩
  let G : (H ⧸ S) →ₗ[ℝ] ℝ := b.coord i0
  let F : H →ₗ[ℝ] ℝ := ((G (Submodule.Quotient.mk z))⁻¹ • G).comp (Submodule.mkQ S)
  have hFX : ∀ n, F (X n) = 0 := by
    intro n
    dsimp only [F]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, Submodule.mkQ_apply]
    have hmem : X n ∈ S := Submodule.subset_span (Set.mem_range_self n)
    rw [(Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero, mul_zero]
  have hFz : F z = 1 := by
    dsimp only [F]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, Submodule.mkQ_apply]
    exact inv_mul_cancel₀ hG
  refine ⟨μ, X, F, hnot_sf, hX_int, hFX, hFz, ?_⟩
  simp_rw [hFX]
  rw [integral_zero, hFz]
  norm_num

private lemma main_proof :
    (∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (μ : Measure Ω) (X : Ω → E) (z : E) (f : E → WithTop ℝ) (g : Ω → ℝ),
      EpigraphCone f → PettisValue μ X z → Integrable g μ →
      (∀ᵐ ω ∂μ, f (X ω) ≤ (g ω : WithTop ℝ)) → f z ≤ ((∫ ω, g ω ∂μ : ℝ) : WithTop ℝ)) ∧
    (∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (μ : Measure Ω) (X : Ω → E), Integrable X μ →
      PettisValue μ X (∫ ω, X ω ∂μ)) ∧
    (∃ (μ : Measure ℕ) (X : ℕ → H) (F : H →ₗ[ℝ] ℝ),
      ¬SigmaFinite μ ∧ Integrable X μ ∧ (∀ n, F (X n) = 0) ∧
      F (∫ n, X n ∂μ) = 1 ∧ (∫ n, F (X n) ∂μ) < F (∫ n, X n ∂μ)) :=
  ⟨clause1, clause2, clause3⟩

end OMA.S_mo_422632.Proof

theorem OMA.solution : type_of% @OMA.S_mo_422632.main :=
  OMA.S_mo_422632.Proof.main_proof
