import OMAStatements.S_mo_10356

namespace OMA.S_mo_10356.Disproof

open scoped Topology BigOperators

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private noncomputable def basis (n : ℕ) : L1 := lp.single 1 n (1 : ℝ)

private lemma norm_basis (n : ℕ) : ‖basis n‖ = 1 := by
  simp [basis, lp.norm_single]

private lemma basis_apply (n k : ℕ) : (basis n : ℕ → ℝ) k = if k = n then 1 else 0 := by
  by_cases h : k = n <;> simp [basis, lp.single_apply, Pi.single_apply, h]

private lemma l1_summable (x : L1) : Summable (fun n : ℕ => |((x : ℕ → ℝ) n)|) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simpa using h

private lemma l1_tsum_abs (x : L1) : ∑' n : ℕ, |((x : ℕ → ℝ) n)| = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp

private lemma l1_tendsto_partial (x : L1) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((x : ℕ → ℝ) n) • basis n)
      Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := l1_summable x
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  set s : L1 := ∑ n ∈ Finset.range m, ((x : ℕ → ℝ) n) • basis n
  have hs_coord : ∀ k : ℕ, (s : ℕ → ℝ) k = if k < m then (x : ℕ → ℝ) k else 0 := by
    intro k
    have hsum_apply : ∀ (F : Finset ℕ) (f : ℕ → L1),
        ((∑ i ∈ F, f i : L1) : ℕ → ℝ) k = ∑ i ∈ F, ((f i : L1) : ℕ → ℝ) k := by
      intro F f
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f a : ℕ → ℝ) k + ((∑ i ∈ F, f i : L1) : ℕ → ℝ) k = _
        rw [ih]
    rw [hsum_apply]
    have hterm : ∀ n : ℕ, (((x : ℕ → ℝ) n • basis n : L1) : ℕ → ℝ) k =
        if k = n then (x : ℕ → ℝ) n else 0 := by
      intro n
      simp [lp.coeFn_smul, basis_apply]
    simp_rw [hterm]
    by_cases hk : k < m
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hbm : b < m := Finset.mem_range.mp hb
      have hne : k ≠ b := by omega
      simp [hne]
  have hdiff_coord : ∀ k : ℕ, ((s - x : L1) : ℕ → ℝ) k = if k < m then 0 else -((x : ℕ → ℝ) k) := by
    intro k
    simp [lp.coeFn_sub, hs_coord]
    split_ifs <;> ring
  have hnorm_eq : ‖s - x‖ = (∑' n : ℕ, |((x : ℕ → ℝ) n)|) - ∑ n ∈ Finset.range m, |((x : ℕ → ℝ) n)| := by
    rw [← l1_tsum_abs (s - x)]
    have h1 : ∀ k : ℕ, |((s - x : L1) : ℕ → ℝ) k| =
        if k < m then 0 else |((x : ℕ → ℝ) k)| := by
      intro k
      rw [hdiff_coord k]
      split_ifs <;> simp
    simp_rw [h1]
    have hsum_fin := hsum.sum_add_tsum_compl (s := Finset.range m)
    have hcompl : ∑' k : ℕ, (if k < m then (0 : ℝ) else |((x : ℕ → ℝ) k)|) =
        ∑' k : ↥((Finset.range m : Set ℕ)ᶜ), |((x : ℕ → ℝ) k)| := by
      rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range m : Set ℕ)ᶜ)]
      · refine tsum_congr fun ⟨k, hk⟩ => ?_
        have hkm : ¬ k < m := by simpa [Finset.mem_range] using hk
        simp [hkm]
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
        intro hlt
        exact hk (if_pos hlt)
    rw [hcompl]
    linarith
  rw [hnorm_eq]
  have hdist := hN m hm
  rw [Real.dist_eq] at hdist
  have hle : ∑ n ∈ Finset.range m, |((x : ℕ → ℝ) n)| ≤ ∑' n : ℕ, |((x : ℕ → ℝ) n)| :=
    hsum.sum_le_tsum (Finset.range m) (fun _ _ => abs_nonneg _)
  rw [abs_of_nonpos (by linarith)] at hdist
  linarith

private lemma dual_eval_eq_tsum (φ : L1 →L[ℝ] ℝ) (x : L1) :
    φ x = ∑' n : ℕ, ((x : ℕ → ℝ) n) * φ (basis n) := by
  have ht1 : Filter.Tendsto (fun N : ℕ => φ (∑ n ∈ Finset.range N, ((x : ℕ → ℝ) n) • basis n))
      Filter.atTop (nhds (φ x)) :=
    (φ.continuous.tendsto x).comp (l1_tendsto_partial x)
  have ht2 : ∀ N : ℕ, φ (∑ n ∈ Finset.range N, ((x : ℕ → ℝ) n) • basis n) =
      ∑ n ∈ Finset.range N, ((x : ℕ → ℝ) n) * φ (basis n) := by
    intro N
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => by simp [map_smul, smul_eq_mul]
  simp_rw [ht2] at ht1
  have hsum_prod : Summable (fun n : ℕ => ((x : ℕ → ℝ) n) * φ (basis n)) := by
    apply Summable.of_norm_bounded (g := fun n => ‖φ‖ * |((x : ℕ → ℝ) n)|)
    · exact (l1_summable x).mul_left ‖φ‖
    · intro n
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |φ (basis n)| ≤ ‖φ‖ := by
        simpa [norm_basis] using φ.le_opNorm (basis n)
      calc |((x : ℕ → ℝ) n)| * |φ (basis n)|
          ≤ |((x : ℕ → ℝ) n)| * ‖φ‖ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = ‖φ‖ * |((x : ℕ → ℝ) n)| := mul_comm _ _
  exact tendsto_nhds_unique ht1 hsum_prod.hasSum.tendsto_sum_nat

private noncomputable def fromSeq (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, |a n| ≤ M) :
    L1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n : ℕ, ((x : ℕ → ℝ) n) * a n
      map_add' := fun x y => by
        have hx : Summable (fun n => ((x : ℕ → ℝ) n) * a n) :=
          Summable.of_norm_bounded (g := fun n => M * |((x : ℕ → ℝ) n)|)
            ((l1_summable x).mul_left M) (fun n => by
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _))
        have hy : Summable (fun n => ((y : ℕ → ℝ) n) * a n) :=
          Summable.of_norm_bounded (g := fun n => M * |((y : ℕ → ℝ) n)|)
            ((l1_summable y).mul_left M) (fun n => by
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _))
        have hfg : (fun n => (((x + y : L1) : ℕ → ℝ) n) * a n) =
            fun n => ((x : ℕ → ℝ) n) * a n + ((y : ℕ → ℝ) n) * a n := by
          ext n; simp [lp.coeFn_add, add_mul]
        rw [hfg, hx.tsum_add hy]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hfg : (fun n => (((r • x : L1) : ℕ → ℝ) n) * a n) =
            fun n => r * (((x : ℕ → ℝ) n) * a n) := by
          ext n; simp [lp.coeFn_smul, mul_assoc]
        rw [hfg, tsum_mul_left] }
    M
    (fun x => by
      have hx : Summable (fun n => |((x : ℕ → ℝ) n) * a n|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun n => by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _))
          ((l1_summable x).mul_left M)
      calc |∑' n : ℕ, ((x : ℕ → ℝ) n) * a n|
          ≤ ∑' n : ℕ, |((x : ℕ → ℝ) n) * a n| := by
            have hx' : Summable (fun n => ‖((x : ℕ → ℝ) n) * a n‖) :=
              hx.congr fun n => (Real.norm_eq_abs _).symm
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hx'
        _ ≤ ∑' n : ℕ, M * |((x : ℕ → ℝ) n)| :=
            hx.tsum_le_tsum (fun n => by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _))
              ((l1_summable x).mul_left M)
        _ = M * ∑' n : ℕ, |((x : ℕ → ℝ) n)| := tsum_mul_left
        _ = M * ‖x‖ := by rw [l1_tsum_abs])

private lemma fromSeq_basis (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, |a n| ≤ M) (k : ℕ) :
    fromSeq a M hM ha (basis k) = a k := by
  change ∑' n : ℕ, ((basis k : ℕ → ℝ) n) * a n = a k
  rw [tsum_eq_single k]
  · simp [basis_apply]
  · intro n hn
    simp [basis_apply, hn]

private noncomputable def clamp (t : ℝ) : ℝ := min 1 |t|

private lemma clamp_nonneg (t : ℝ) : 0 ≤ clamp t :=
  le_min (by norm_num) (abs_nonneg t)

private lemma clamp_le_one (t : ℝ) : clamp t ≤ 1 := min_le_left _ _

private lemma abs_clamp_le_one (t : ℝ) : |clamp t| ≤ 1 := by
  rw [abs_of_nonneg (clamp_nonneg t)]
  exact clamp_le_one t

private lemma clamp_lip (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  have h1 : |min 1 (|s|) - min 1 (|t|)| ≤ |(|s| - |t|)| := by
    rw [abs_le]
    constructor
    · rcases le_total 1 |s| with hs | hs <;> rcases le_total 1 |t| with ht | ht
      · rw [min_eq_left hs, min_eq_left ht]; linarith [abs_nonneg (|s| - |t|)]
      · rw [min_eq_left hs, min_eq_right ht]; linarith [abs_nonneg (|s| - |t|)]
      · rw [min_eq_right hs, min_eq_left ht]
        have := neg_le_abs (|s| - |t|)
        linarith
      · rw [min_eq_right hs, min_eq_right ht]
        have := neg_le_abs (|s| - |t|)
        linarith
    · rcases le_total 1 |s| with hs | hs <;> rcases le_total 1 |t| with ht | ht
      · rw [min_eq_left hs, min_eq_left ht]; linarith [abs_nonneg (|s| - |t|)]
      · rw [min_eq_left hs, min_eq_right ht]
        have := le_abs_self (|s| - |t|)
        linarith
      · rw [min_eq_right hs, min_eq_left ht]; linarith [abs_nonneg (|s| - |t|)]
      · rw [min_eq_right hs, min_eq_right ht]
        exact le_abs_self _
  exact h1.trans (abs_abs_sub_abs_le_abs_sub s t)

private noncomputable def Tmap (φ : L1 →L[ℝ] ℝ) : L1 →L[ℝ] ℝ :=
  fromSeq (fun n => clamp (φ (basis n))) 1 (by norm_num) (fun n => abs_clamp_le_one _)

private lemma Tmap_basis (φ : L1 →L[ℝ] ℝ) (n : ℕ) :
    Tmap φ (basis n) = clamp (φ (basis n)) :=
  fromSeq_basis _ 1 (by norm_num) _ n

private lemma Tmap_zero : Tmap 0 = 0 := by
  ext x
  rw [dual_eval_eq_tsum]
  simp [Tmap_basis, clamp]

private lemma Tmap_continuous_norm : Continuous Tmap := by
  refine LipschitzWith.continuous (K := 1) fun φ ψ => ?_
  rw [edist_dist, edist_dist]
  simp only [ENNReal.coe_one, one_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [ContinuousLinearMap.sub_apply, dual_eval_eq_tsum, dual_eval_eq_tsum]
  have h1 : Summable (fun n => ((x : ℕ → ℝ) n) * Tmap φ (basis n)) :=
    Summable.of_norm_bounded (g := fun n => |((x : ℕ → ℝ) n)|) (l1_summable x) fun n => by
      rw [Real.norm_eq_abs, abs_mul, Tmap_basis]
      simpa using mul_le_mul_of_nonneg_left (abs_clamp_le_one (φ (basis n))) (abs_nonneg _)
  have h2 : Summable (fun n => ((x : ℕ → ℝ) n) * Tmap ψ (basis n)) :=
    Summable.of_norm_bounded (g := fun n => |((x : ℕ → ℝ) n)|) (l1_summable x) fun n => by
      rw [Real.norm_eq_abs, abs_mul, Tmap_basis]
      simpa using mul_le_mul_of_nonneg_left (abs_clamp_le_one (ψ (basis n))) (abs_nonneg _)
  rw [← h1.tsum_sub h2]
  have hsub : (fun n => ((x : ℕ → ℝ) n) * Tmap φ (basis n) - ((x : ℕ → ℝ) n) * Tmap ψ (basis n)) =
      fun n => ((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n))) := by
    ext n; rw [Tmap_basis, Tmap_basis]; ring
  rw [hsub]
  have hbound : ∀ n, |((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))| ≤
      ‖φ - ψ‖ * |((x : ℕ → ℝ) n)| := by
    intro n
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |clamp (φ (basis n)) - clamp (ψ (basis n))|
        ≤ |φ (basis n) - ψ (basis n)| := clamp_lip _ _
      _ = |(φ - ψ) (basis n)| := rfl
      _ ≤ ‖φ - ψ‖ * ‖basis n‖ := (φ - ψ).le_opNorm (basis n)
      _ = ‖φ - ψ‖ := by rw [norm_basis, mul_one]
  have hsabs : Summable (fun n => |((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbound ((l1_summable x).mul_left ‖φ - ψ‖)
  calc ‖∑' n, ((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))‖
      = |∑' n, ((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))| := Real.norm_eq_abs _
    _ ≤ ∑' n, |((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))| := by
        have hsabs' : Summable (fun n => ‖((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (ψ (basis n)))‖) :=
          hsabs.congr fun n => (Real.norm_eq_abs _).symm
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsabs'
    _ ≤ ∑' n, ‖φ - ψ‖ * |((x : ℕ → ℝ) n)| :=
        hsabs.tsum_le_tsum hbound ((l1_summable x).mul_left ‖φ - ψ‖)
    _ = ‖φ - ψ‖ * ∑' n, |((x : ℕ → ℝ) n)| := tsum_mul_left
    _ = ‖φ - ψ‖ * ‖x‖ := by rw [l1_tsum_abs]

private lemma Tmap_continuous_weakStar :
    @Continuous _ _ (weakStar L1) (weakStar L1) Tmap := by
  letI : TopologicalSpace (L1 →L[ℝ] ℝ) := weakStar L1
  change @Continuous _ _ (weakStar L1) (TopologicalSpace.induced _ _) Tmap
  rw [continuous_induced_rng]
  rw [continuous_pi_iff]
  intro x
  rw [continuous_iff_continuousAt]
  intro φ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hsum := l1_summable x
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 4) (by linarith)
  have htail : (∑' n : ℕ, |((x : ℕ → ℝ) n)|) - ∑ n ∈ Finset.range N, |((x : ℕ → ℝ) n)| < ε / 4 := by
    have hd := hN N le_rfl
    rw [Real.dist_eq] at hd
    have hle := hsum.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)
    rw [abs_of_nonpos (by linarith)] at hd
    linarith
  let U : Set (L1 →L[ℝ] ℝ) :=
    ⋂ n ∈ Finset.range N, {φ | |φ (basis n) - φ₀ (basis n)| < ε / (2 * (‖x‖ + 1))}
  have hU_open : IsOpen U := by
    apply isOpen_biInter_finset
    intro n _
    have hev : Continuous (fun φ : L1 →L[ℝ] ℝ => φ (basis n)) :=
      (continuous_apply (basis n)).comp continuous_induced_dom
    exact isOpen_lt (hev.sub continuous_const).abs continuous_const
  have hφ0_U : φ₀ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, sub_self, abs_zero]
    intro n _
    positivity
  refine Filter.mem_of_superset (hU_open.mem_nhds hφ0_U) fun φ hφ => ?_
  change dist (Tmap φ x) (Tmap φ₀ x) < ε
  rw [Real.dist_eq]
  change |Tmap φ x - Tmap φ₀ x| < ε
  rw [dual_eval_eq_tsum (Tmap φ) x, dual_eval_eq_tsum (Tmap φ₀) x]
  have h1 : Summable (fun n => ((x : ℕ → ℝ) n) * Tmap φ (basis n)) :=
    Summable.of_norm_bounded (g := fun n => |((x : ℕ → ℝ) n)|) (l1_summable x) fun n => by
      rw [Real.norm_eq_abs, abs_mul, Tmap_basis]
      simpa using mul_le_mul_of_nonneg_left (abs_clamp_le_one _) (abs_nonneg _)
  have h2 : Summable (fun n => ((x : ℕ → ℝ) n) * Tmap φ₀ (basis n)) :=
    Summable.of_norm_bounded (g := fun n => |((x : ℕ → ℝ) n)|) (l1_summable x) fun n => by
      rw [Real.norm_eq_abs, abs_mul, Tmap_basis]
      simpa using mul_le_mul_of_nonneg_left (abs_clamp_le_one _) (abs_nonneg _)
  rw [← h1.tsum_sub h2]
  set d : ℕ → ℝ := fun n => ((x : ℕ → ℝ) n) * (clamp (φ (basis n)) - clamp (φ₀ (basis n)))
  have hd_eq : (fun n => ((x : ℕ → ℝ) n) * Tmap φ (basis n) - ((x : ℕ → ℝ) n) * Tmap φ₀ (basis n)) = d := by
    ext n; simp [d, Tmap_basis, mul_sub]
  rw [hd_eq]
  have hd_abs_bound : ∀ n, |d n| ≤ 2 * |((x : ℕ → ℝ) n)| := by
    intro n
    simp only [d, abs_mul]
    have hc : |clamp (φ (basis n)) - clamp (φ₀ (basis n))| ≤ 2 := by
      have h1 := abs_clamp_le_one (φ (basis n))
      have h2 := abs_clamp_le_one (φ₀ (basis n))
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    calc |((x : ℕ → ℝ) n)| * |clamp (φ (basis n)) - clamp (φ₀ (basis n))|
        ≤ |((x : ℕ → ℝ) n)| * 2 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = 2 * |((x : ℕ → ℝ) n)| := mul_comm _ _
  have hd_abs_sum : Summable (fun n => |d n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hd_abs_bound ((l1_summable x).mul_left 2)
  have hsplit := (hd_abs_sum.sum_add_tsum_compl (s := Finset.range N)).symm
  have hhead : ∑ n ∈ Finset.range N, |d n| ≤ (ε / (2 * (‖x‖ + 1))) * ∑ n ∈ Finset.range N, |((x : ℕ → ℝ) n)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hφn : |φ (basis n) - φ₀ (basis n)| < ε / (2 * (‖x‖ + 1)) := by
      simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hφ
      exact hφ n hn
    simp only [d, abs_mul]
    calc |((x : ℕ → ℝ) n)| * |clamp (φ (basis n)) - clamp (φ₀ (basis n))|
        ≤ |((x : ℕ → ℝ) n)| * |φ (basis n) - φ₀ (basis n)| :=
          mul_le_mul_of_nonneg_left (clamp_lip _ _) (abs_nonneg _)
      _ ≤ |((x : ℕ → ℝ) n)| * (ε / (2 * (‖x‖ + 1))) :=
          mul_le_mul_of_nonneg_left hφn.le (abs_nonneg _)
      _ = ε / (2 * (‖x‖ + 1)) * |((x : ℕ → ℝ) n)| := mul_comm _ _
  have hhead_lt : ∑ n ∈ Finset.range N, |d n| < ε / 2 := by
    have hsum_le : ∑ n ∈ Finset.range N, |((x : ℕ → ℝ) n)| ≤ ‖x‖ := by
      rw [← l1_tsum_abs]
      exact hsum.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _)
    have hpos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
    have h1 : (ε / (2 * (‖x‖ + 1))) * ∑ n ∈ Finset.range N, |((x : ℕ → ℝ) n)| ≤
        (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2 : (ε / (2 * (‖x‖ + 1))) * ‖x‖ < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have htail_bound : ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), |d n| < ε / 2 := by
    have hsub_sum : Summable (fun n : ↥((Finset.range N : Set ℕ)ᶜ) => |d n|) :=
      hd_abs_sum.subtype _
    have hx_sub : Summable (fun n : ↥((Finset.range N : Set ℕ)ᶜ) => 2 * |((x : ℕ → ℝ) n)|) :=
      ((l1_summable x).mul_left 2).subtype _
    have hle1 : ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), |d n| ≤
        ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), 2 * |((x : ℕ → ℝ) n)| :=
      hsub_sum.tsum_le_tsum (fun n => hd_abs_bound n.1) hx_sub
    have hsplit_x := hsum.sum_add_tsum_compl (s := Finset.range N)
    have htsum_eq : ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), 2 * |((x : ℕ → ℝ) n)| =
        2 * ((∑' n : ℕ, |((x : ℕ → ℝ) n)|) - ∑ n ∈ Finset.range N, |((x : ℕ → ℝ) n)|) := by
      rw [tsum_mul_left]
      linarith
    linarith
  calc |∑' n, d n| ≤ ∑' n, |d n| := by
        have hd_abs_sum' : Summable (fun n => ‖d n‖) :=
          hd_abs_sum.congr fun n => (Real.norm_eq_abs _).symm
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd_abs_sum'
    _ = ∑ n ∈ Finset.range N, |d n| + ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), |d n| := hsplit
    _ < ε / 2 + ε / 2 := add_lt_add hhead_lt htail_bound
    _ = ε := by ring

private noncomputable def cesaroAvg (φ : L1 →L[ℝ] ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 ^ k), φ (basis n)) / (2 ^ k : ℝ)

private def HasCesaro (φ : L1 →L[ℝ] ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (cesaroAvg φ) Filter.atTop (nhds L)

private def cesaroSubspace : Submodule ℝ (L1 →L[ℝ] ℝ) where
  carrier := {φ | HasCesaro φ}
  add_mem' := by
    rintro φ ψ ⟨L1, h1⟩ ⟨L2, h2⟩
    refine ⟨L1 + L2, ?_⟩
    have heq : cesaroAvg (φ + ψ) = fun k => cesaroAvg φ k + cesaroAvg ψ k := by
      ext k
      simp [cesaroAvg, Finset.sum_add_distrib, add_div]
    rw [heq]
    exact h1.add h2
  zero_mem' := by
    refine ⟨0, ?_⟩
    have heq : cesaroAvg 0 = fun _ => 0 := by ext k; simp [cesaroAvg]
    rw [heq]
    exact tendsto_const_nhds
  smul_mem' := by
    rintro c φ ⟨L, hL⟩
    refine ⟨c * L, ?_⟩
    have heq : cesaroAvg (c • φ) = fun k => c * cesaroAvg φ k := by
      ext k
      simp [cesaroAvg, ← Finset.mul_sum, mul_div_assoc]
    rw [heq]
    exact hL.const_mul c

private noncomputable def cesaroLim (φ : cesaroSubspace) : ℝ :=
  Classical.choose φ.2

private lemma cesaroLim_spec (φ : cesaroSubspace) :
    Filter.Tendsto (cesaroAvg φ.1) Filter.atTop (nhds (cesaroLim φ)) :=
  Classical.choose_spec φ.2

private noncomputable def cesaroCLM : cesaroSubspace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := cesaroLim
      map_add' := fun φ ψ => by
        have h1 := cesaroLim_spec (φ + ψ)
        have h2 := (cesaroLim_spec φ).add (cesaroLim_spec ψ)
        have heq : cesaroAvg (φ.1 + ψ.1) = fun k => cesaroAvg φ.1 k + cesaroAvg ψ.1 k := by
          ext k; simp [cesaroAvg, Finset.sum_add_distrib, add_div]
        rw [show (φ + ψ).1 = φ.1 + ψ.1 from rfl, heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h1 := cesaroLim_spec (c • φ)
        have h2 := (cesaroLim_spec φ).const_mul c
        have heq : cesaroAvg (c • φ.1) = fun k => c * cesaroAvg φ.1 k := by
          ext k; simp [cesaroAvg, ← Finset.mul_sum, mul_div_assoc]
        rw [show (c • φ).1 = c • φ.1 from rfl, heq] at h1
        exact tendsto_nhds_unique h1 h2 }
    1
    (fun φ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hspec := cesaroLim_spec φ
      have hbound : ∀ k : ℕ, ‖cesaroAvg φ.1 k‖ ≤ ‖φ‖ := by
        intro k
        rw [Real.norm_eq_abs, cesaroAvg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
        rw [div_le_iff₀ (by positivity)]
        calc |∑ n ∈ Finset.range (2 ^ k), φ.1 (basis n)|
            ≤ ∑ n ∈ Finset.range (2 ^ k), |φ.1 (basis n)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.range (2 ^ k), ‖φ.1‖ := by
              apply Finset.sum_le_sum
              intro n _
              simpa [norm_basis] using φ.1.le_opNorm (basis n)
          _ = ‖φ‖ * (2 ^ k : ℝ) := by
              simp [Finset.sum_const, mul_comm]
      exact le_of_tendsto (hspec.norm) (Filter.Eventually.of_forall hbound))

private noncomputable def rademacher (j : ℕ) : L1 →L[ℝ] ℝ :=
  fromSeq (fun n => if n.testBit j then (1 : ℝ) else -1) 1 (by norm_num) (fun n => by
    split_ifs <;> norm_num)

private lemma rademacher_basis (j n : ℕ) :
    rademacher j (basis n) = if n.testBit j then (1 : ℝ) else -1 :=
  fromSeq_basis _ 1 (by norm_num) _ n

private lemma sum_periodic_pow2 (f : ℕ → ℝ) (m : ℕ)
    (hper : ∀ n : ℕ, f (n % 2 ^ m) = f n) :
    ∀ k : ℕ, m ≤ k →
      (∑ n ∈ Finset.range (2 ^ k), f n) / (2 ^ k : ℝ) =
        (∑ n ∈ Finset.range (2 ^ m), f n) / (2 ^ m : ℝ) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 2 ^ (m + (d + 1)) = 2 ^ (m + d) + 2 ^ (m + d) := by
      rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ]
      ring
    rw [hpow, Finset.sum_range_add]
    have hshift : ∑ x ∈ Finset.range (2 ^ (m + d)), f (2 ^ (m + d) + x) =
        ∑ x ∈ Finset.range (2 ^ (m + d)), f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hper (2 ^ (m + d) + x), ← hper x]
      congr 1
      have hdvd : 2 ^ m ∣ 2 ^ (m + d) := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod]
    rw [hshift, ← two_mul]
    have hden : (2 : ℝ) ^ (m + (d + 1)) = 2 * (2 : ℝ) ^ (m + d) := by
      rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ]
      ring
    rw [hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ih (by omega)

private lemma rademacher_combo_nonzero_half (m : ℕ) (c : Fin (m + 1) → ℝ) (hc : c ≠ 0) :
    (2 ^ m : ℕ) ≤ ((Finset.range (2 ^ (m + 1))).filter
      (fun n => ∑ j : Fin (m + 1), c j * (if n.testBit j.1 then (1 : ℝ) else -1) ≠ 0)).card := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (m + 1), c j0 ≠ 0 := Function.ne_iff.mp hc
  let S := (Finset.range (2 ^ (m + 1))).filter
    (fun n => ∑ j : Fin (m + 1), c j * (if n.testBit j.1 then (1 : ℝ) else -1) ≠ 0)
  let flip : ℕ → ℕ := fun n => n ^^^ (2 ^ j0.1)
  have hflip_in : ∀ n < 2 ^ (m + 1), flip n < 2 ^ (m + 1) := by
    intro n hn
    exact Nat.xor_lt_two_pow hn (Nat.pow_lt_pow_right (by norm_num) j0.2)
  have hflip_invol : ∀ n, flip (flip n) = n := fun n => by
    dsimp only [flip]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hflip_bit : ∀ n (j : Fin (m + 1)),
      (flip n).testBit j.1 = if j = j0 then !(n.testBit j.1) else n.testBit j.1 := by
    intro n j
    simp only [flip, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hjj : j = j0
    · subst hjj; simp
    · have hne : j0.1 ≠ j.1 := fun h => hjj (Fin.ext h.symm)
      simp [hjj, hne]
  have hor : ∀ n < 2 ^ (m + 1), n ∈ S ∨ flip n ∈ S := by
    intro n hn
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at h1 h2
    have hv1 := h1 hn
    have hv2 := h2 (hflip_in n hn)
    have hdiff : (∑ j : Fin (m + 1), c j * (if (flip n).testBit j.1 then (1 : ℝ) else -1)) -
        (∑ j : Fin (m + 1), c j * (if n.testBit j.1 then (1 : ℝ) else -1)) =
        c j0 * ((if !(n.testBit j0.1) then (1 : ℝ) else -1) - (if n.testBit j0.1 then (1 : ℝ) else -1)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0]
      · rw [hflip_bit n j0, if_pos rfl, mul_sub]
      · intro j _ hne
        rw [hflip_bit n j, if_neg hne, sub_self]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hv1, hv2, sub_self] at hdiff
    cases hb : n.testBit j0.1
    · rw [hb] at hdiff
      norm_num at hdiff
      exact hj0 hdiff
    · rw [hb] at hdiff
      norm_num at hdiff
      exact hj0 hdiff
  have hcover : Finset.range (2 ^ (m + 1)) ⊆ S ∪ S.image flip := by
    intro n hn
    have hlt := Finset.mem_range.mp hn
    rcases hor n hlt with h1 | h2
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨flip n, h2, hflip_invol n⟩)
  have hcard : 2 ^ (m + 1) ≤ S.card + S.card := by
    calc 2 ^ (m + 1) = (Finset.range (2 ^ (m + 1))).card := (Finset.card_range _).symm
      _ ≤ (S ∪ S.image flip).card := Finset.card_le_card hcover
      _ ≤ S.card + (S.image flip).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
  rw [pow_succ] at hcard
  change 2 ^ m ≤ S.card
  omega

private lemma not_main : ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ)),
      Continuous T → @Continuous _ _ (weakStar E) (weakStar E) T →
        @Continuous _ _ (weak E) (weak E) T) := by
  intro hall
  have hweak : @Continuous _ _ (weak L1) (weak L1) Tmap :=
    hall L1 Tmap Tmap_continuous_norm Tmap_continuous_weakStar
  obtain ⟨ℓ, hℓ_ext, _⟩ := exists_extension_norm_eq cesaroSubspace cesaroCLM
  have hcont_at0 : @ContinuousAt _ _ (weak L1) inferInstance (fun φ => ℓ (Tmap φ)) 0 := by
    have hℓ_cont : @Continuous _ _ (weak L1) inferInstance (fun φ : L1 →L[ℝ] ℝ => ℓ φ) := by
      rw [weak]
      exact @Continuous.comp _ _ _
        (TopologicalSpace.induced (fun (φ : L1 →L[ℝ] ℝ) (g : (L1 →L[ℝ] ℝ) →L[ℝ] ℝ) => g φ)
          Pi.topologicalSpace)
        Pi.topologicalSpace inferInstance _ _
        (@continuous_apply ((L1 →L[ℝ] ℝ) →L[ℝ] ℝ) (fun _ => ℝ) _ ℓ)
        (@continuous_induced_dom _ _ (fun (φ : L1 →L[ℝ] ℝ) (g : (L1 →L[ℝ] ℝ) →L[ℝ] ℝ) => g φ)
          Pi.topologicalSpace)
    exact @Continuous.continuousAt _ _ (weak L1) inferInstance _ _
      (@Continuous.comp _ _ _ (weak L1) (weak L1) inferInstance _ _ hℓ_cont hweak)
  have hmem_nhds : (fun φ => ℓ (Tmap φ)) ⁻¹' Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∈
      @nhds _ (weak L1) 0 := by
    have h0 : ℓ (Tmap 0) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
      rw [Tmap_zero, map_zero]
      constructor <;> norm_num
    exact hcont_at0 (isOpen_Ioo.mem_nhds h0)
  rw [weak, nhds_induced, Filter.mem_comap] at hmem_nhds
  rcases hmem_nhds with ⟨V, hV_nhds, hV_sub⟩
  rw [nhds_pi, Filter.mem_pi'] at hV_nhds
  rcases hV_nhds with ⟨I, U, hU_nhds, hU_sub⟩
  let m := I.card
  let eI : Fin m ≃ I := I.equivFin.symm
  let F : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c i => (eI i).1 (∑ j : Fin (m + 1), c j • rademacher j.1)
      map_add' := fun c1 c2 => by
        ext i; simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c => by
        ext i; simp [mul_smul, ← Finset.smul_sum, map_smul] }
  have hker_nontriv : ∃ c : Fin (m + 1) → ℝ, c ≠ 0 ∧ F c = 0 := by
    by_contra hall0
    push_neg at hall0
    have hinj : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      exact hall0 c hc0 hc
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_fin_fun] at hle
  rcases hker_nontriv with ⟨c, hc_ne, hFc⟩
  let φ : L1 →L[ℝ] ℝ := ∑ j : Fin (m + 1), c j • rademacher j.1
  have hφ_ker : ∀ ℓ' ∈ I, ℓ' φ = 0 := by
    intro ℓ' hℓ'
    have := congrFun hFc (eI.symm ⟨ℓ', hℓ'⟩)
    simpa [F, φ] using this
  let val : ℕ → ℝ := fun n => φ (basis n)
  have hval_eq : ∀ n, val n = ∑ j : Fin (m + 1), c j * (if n.testBit j.1 then (1 : ℝ) else -1) := by
    intro n
    simp [val, φ, ContinuousLinearMap.coe_sum', Finset.sum_apply, rademacher_basis]
  have hval_per : ∀ n, val (n % 2 ^ (m + 1)) = val n := by
    intro n
    rw [hval_eq, hval_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [Nat.testBit_mod_two_pow]
    simp [j.2]
  let S := (Finset.range (2 ^ (m + 1))).filter (fun n => val n ≠ 0)
  have hS_card : 2 ^ m ≤ S.card := by
    have h := rademacher_combo_nonzero_half m c hc_ne
    simpa [S, hval_eq] using h
  have hS_nonempty : S.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < 2 ^ m := by positivity
    omega
  let vals_pos := S.image (fun n => |val n|)
  have hvals_ne : vals_pos.Nonempty := hS_nonempty.image _
  let δ := vals_pos.min' hvals_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ vals_pos := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨n, hn, hdn⟩
    have hn0 : val n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [← hdn]
    exact abs_pos.mpr hn0
  let M : ℝ := 1 / δ
  have hM_pos : 0 < M := by positivity
  let ψ : L1 →L[ℝ] ℝ := M • φ
  have hψ_in : ψ ∈ (fun φ => ℓ (Tmap φ)) ⁻¹' Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
    apply hV_sub
    apply hU_sub
    intro ℓ' hℓ'
    have h0 : ℓ' ψ = 0 := by simp [ψ, map_smul, hφ_ker ℓ' hℓ']
    have hmem0 : (0 : ℝ) ∈ U ℓ' := by
      have := mem_of_mem_nhds (hU_nhds ℓ')
      simpa using this
    simpa [h0] using hmem0
  have hTψ_per : ∀ n, Tmap ψ (basis (n % 2 ^ (m + 1))) = Tmap ψ (basis n) := by
    intro n
    simp only [Tmap_basis, ψ, ContinuousLinearMap.smul_apply, smul_eq_mul]
    congr 2
    exact hval_per n
  let avg := (∑ n ∈ Finset.range (2 ^ (m + 1)), Tmap ψ (basis n)) / (2 ^ (m + 1) : ℝ)
  have hTψ_cesaro : Filter.Tendsto (cesaroAvg (Tmap ψ)) Filter.atTop (nhds avg) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with k hk
    exact (sum_periodic_pow2 (fun n => Tmap ψ (basis n)) (m + 1) hTψ_per k hk).symm
  have hTψ_mem : Tmap ψ ∈ cesaroSubspace := ⟨avg, hTψ_cesaro⟩
  have hℓ_eq : ℓ (Tmap ψ) = avg := by
    have h1 : ℓ (Tmap ψ) = cesaroCLM ⟨Tmap ψ, hTψ_mem⟩ := hℓ_ext ⟨Tmap ψ, hTψ_mem⟩
    rw [h1]
    exact tendsto_nhds_unique (cesaroLim_spec ⟨Tmap ψ, hTψ_mem⟩) hTψ_cesaro
  have havg_ge : (1 / 2 : ℝ) ≤ avg := by
    have hsum_ge : (S.card : ℝ) ≤ ∑ n ∈ Finset.range (2 ^ (m + 1)), Tmap ψ (basis n) := by
      calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ S, Tmap ψ (basis n) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Tmap_basis]
            simp only [clamp, ψ, ContinuousLinearMap.smul_apply, smul_eq_mul]
            have hle : δ ≤ |val n| := Finset.min'_le vals_pos _ (Finset.mem_image_of_mem _ hn)
            have h1 : 1 ≤ |M * val n| := by
              rw [abs_mul, abs_of_pos hM_pos]
              have : 1 = M * δ := by simp [M, inv_mul_cancel₀ hδ_pos.ne']
              rw [this]
              exact mul_le_mul_of_nonneg_left hle hM_pos.le
            rw [min_eq_left h1]
        _ ≤ ∑ n ∈ Finset.range (2 ^ (m + 1)), Tmap ψ (basis n) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro n _ _
            rw [Tmap_basis]
            exact clamp_nonneg _
    have hcard_R : (2 ^ m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
    have h2 : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by rw [pow_succ]; ring
    dsimp only [avg]
    rw [le_div_iff₀ (by positivity), h2]
    linarith
  have hlt : ℓ (Tmap ψ) < 1 / 4 := (Set.mem_Ioo.mp hψ_in).2
  linarith

end OMA.S_mo_10356.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_10356.main) :=
  OMA.S_mo_10356.Disproof.not_main
