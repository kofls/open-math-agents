import OMAStatements.S_oeis_a259148

namespace OMA.P_oeis_a259148

open OMA.S_oeis_a259148 Filter Topology

private noncomputable def P (N : ℕ) : Polynomial ℤ :=
  ∏ m ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ m)

private noncomputable def Q (N : ℕ) : Polynomial ℕ :=
  ∏ m ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ m)

private lemma coeff_P_eq_PS (N k : ℕ) :
    (P N).coeff k = PowerSeries.coeff k (∏ m ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ m : PowerSeries ℤ)) := by
  have h : (↑(P N) : PowerSeries ℤ) = ∏ m ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ m : PowerSeries ℤ) := by
    unfold P
    induction Finset.Icc 1 N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
      simp
  rw [← h, Polynomial.coeff_coe]

private lemma PS_prod_coeff_stable (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k (∏ m ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ m : PowerSeries ℤ)) = A010815 k := by
  unfold A010815
  induction N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ N ih =>
    by_cases hle : k ≤ N
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      rw [sub_mul, one_mul, map_sub]
      have h0 : PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ (N + 1) *
          ∏ m ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ m : PowerSeries ℤ)) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        rw [if_neg (by omega)]
      rw [h0, sub_zero]
      exact ih hle
    · have hkeq : k = N + 1 := by omega
      subst hkeq; rfl

private lemma coeff_P_eq_A (N k : ℕ) (hk : k ≤ N) : (P N).coeff k = A010815 k := by
  rw [coeff_P_eq_PS, PS_prod_coeff_stable N k hk]

private lemma abs_coeff_P_le_Q (N k : ℕ) : |((P N).coeff k : ℝ)| ≤ ((Q N).coeff k : ℝ) := by
  suffices h : ∀ N k, ((P N).coeff k).natAbs ≤ (Q N).coeff k by
    have := h N k
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  intro N
  induction N with
  | zero =>
    intro k
    simp only [P, Q, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> decide
  | succ N ih =>
    intro k
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hP : P (N + 1) = (1 - Polynomial.X ^ (N + 1)) * P N := by
      unfold P; rw [hIcc, Finset.prod_insert (by simp)]
    have hQ : Q (N + 1) = (1 + Polynomial.X ^ (N + 1)) * Q N := by
      unfold Q; rw [hIcc, Finset.prod_insert (by simp)]
    rw [hP, hQ, sub_mul, one_mul, add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    split_ifs with hk'
    · calc ((P N).coeff k - (P N).coeff (k - (N + 1))).natAbs
          ≤ ((P N).coeff k).natAbs + ((P N).coeff (k - (N + 1))).natAbs := Int.natAbs_sub_le _ _
        _ ≤ (Q N).coeff k + (Q N).coeff (k - (N + 1)) := Nat.add_le_add (ih k) (ih _)
    · simpa using ih k

private lemma eval_Q_le_exp (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Polynomial.aeval r (Q N) ≤ Real.exp (r / (1 - r)) := by
  have hQeval : Polynomial.aeval r (Q N) = ∏ m ∈ Finset.Icc 1 N, (1 + r ^ m) := by
    unfold Q
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ => by simp
  rw [hQeval]
  have hle : ∏ m ∈ Finset.Icc 1 N, (1 + r ^ m) ≤ ∏ m ∈ Finset.Icc 1 N, Real.exp (r ^ m) := by
    refine Finset.prod_le_prod (fun m _ => by positivity) fun m _ => ?_
    linarith [Real.add_one_le_exp (r ^ m)]
  rw [← Real.exp_sum] at hle
  refine le_trans hle (Real.exp_le_exp.mpr ?_)
  have hsum : ∑ m ∈ Finset.Icc 1 N, r ^ m = r * ∑ m ∈ Finset.range N, r ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [← pow_succ', Nat.sub_add_cancel hm.1]
  rw [hsum, geom_sum_eq (ne_of_lt hr1)]
  have h1r : 0 < 1 - r := by linarith
  have hle1 : 1 - r ^ N ≤ 1 := by
    have : 0 ≤ r ^ N := pow_nonneg hr0 N
    linarith
  have hdiv : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hdiv]
  calc r * ((1 - r ^ N) / (1 - r)) ≤ r * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ hr0
        exact div_le_div_of_nonneg_right hle1 (le_of_lt h1r)
    _ = r / (1 - r) := by ring

private lemma sum_Q_coeffs_le (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) :
    ∑ k ∈ S, ((Q N).coeff k : ℝ) * r ^ k ≤ Real.exp (r / (1 - r)) := by
  have hsub : ∑ k ∈ S, ((Q N).coeff k : ℝ) * r ^ k ≤
      ∑ k ∈ S ∪ (Q N).support, ((Q N).coeff k : ℝ) * r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => by positivity)
  have heq : ∑ k ∈ S ∪ (Q N).support, ((Q N).coeff k : ℝ) * r ^ k =
      Polynomial.aeval r (Q N) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro k _ hkn
    rw [Polynomial.notMem_support_iff.mp hkn]
    simp
  exact le_trans hsub (heq.trans_le (eval_Q_le_exp N hr0 hr1))

private lemma exp_neg_pi_lt_quarter : Real.exp (-Real.pi) < 1 / 4 := by
  have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : Real.exp (-Real.pi) < Real.exp (-2) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h3 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  linarith

private lemma tail_bound (N : ℕ) :
    |(∏ m ∈ Finset.Icc 1 N, (1 - Real.exp (-Real.pi) ^ m)) -
      ∑ k ∈ Finset.range (N + 1), (A010815 k : ℝ) * Real.exp (-Real.pi) ^ k| ≤
      Real.exp ((2 * Real.exp (-Real.pi)) / (1 - 2 * Real.exp (-Real.pi))) * (1 / 2 : ℝ) ^ N := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q < 1 / 4 := exp_neg_pi_lt_quarter
  have h2q1 : 2 * q < 1 := by linarith
  have hPeval : ∏ m ∈ Finset.Icc 1 N, (1 - q ^ m) = Polynomial.aeval q (P N) := by
    unfold P
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ => by simp
  rw [hPeval]
  let U := (P N).support ∪ Finset.range (N + 1)
  have hsumP : Polynomial.aeval q (P N) = ∑ k ∈ U, ((P N).coeff k : ℝ) * q ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro k _ hkn
    rw [Polynomial.notMem_support_iff.mp hkn]; simp
  have hsumA : ∑ k ∈ Finset.range (N + 1), (A010815 k : ℝ) * q ^ k =
      ∑ k ∈ Finset.range (N + 1), ((P N).coeff k : ℝ) * q ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_P_eq_A N k (by rw [Finset.mem_range] at hk; omega)]
  rw [hsumP, hsumA]
  have hdiff : (∑ k ∈ U, ((P N).coeff k : ℝ) * q ^ k) -
      (∑ k ∈ Finset.range (N + 1), ((P N).coeff k : ℝ) * q ^ k) =
      ∑ k ∈ U \ Finset.range (N + 1), ((P N).coeff k : ℝ) * q ^ k := by
    rw [← Finset.sum_sdiff Finset.subset_union_right]
    ring
  rw [hdiff]
  calc |∑ k ∈ U \ Finset.range (N + 1), ((P N).coeff k : ℝ) * q ^ k|
      ≤ ∑ k ∈ U \ Finset.range (N + 1), |((P N).coeff k : ℝ) * q ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ U \ Finset.range (N + 1), ((Q N).coeff k : ℝ) * (2 * q) ^ k * (1 / 2 : ℝ) ^ N := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkgt : N < k := by
          have := (Finset.mem_sdiff.mp hk).2
          rw [Finset.mem_range] at this; omega
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hq0) k)]
        have hqsplit : q ^ k = (2 * q) ^ k * (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; congr 1; ring
        have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hkgt)
        rw [hqsplit]
        calc |((P N).coeff k : ℝ)| * ((2 * q) ^ k * (1 / 2 : ℝ) ^ k)
            ≤ ((Q N).coeff k : ℝ) * ((2 * q) ^ k * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (abs_coeff_P_le_Q N k) (by positivity)
          _ ≤ ((Q N).coeff k : ℝ) * ((2 * q) ^ k * (1 / 2 : ℝ) ^ N) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((Q N).coeff k : ℝ) * (2 * q) ^ k * (1 / 2 : ℝ) ^ N := by ring
    _ = (∑ k ∈ U \ Finset.range (N + 1), ((Q N).coeff k : ℝ) * (2 * q) ^ k) * (1 / 2 : ℝ) ^ N := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp ((2 * q) / (1 - 2 * q)) * (1 / 2 : ℝ) ^ N := by
        exact mul_le_mul_of_nonneg_right (sum_Q_coeffs_le N (by positivity) h2q1 _) (by positivity)

private lemma summable_A :
    Summable (fun k : ℕ => (A010815 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q < 1 / 4 := exp_neg_pi_lt_quarter
  have h2q1 : 2 * q < 1 := by linarith
  set C : ℝ := Real.exp ((2 * q) / (1 - 2 * q))
  refine Summable.of_norm_bounded (g := fun k => C * (1 / 2 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) fun k => ?_
  have hqpow : (A010815 k : ℝ) / Real.exp ((k : ℝ) * Real.pi) = (A010815 k : ℝ) * q ^ k := by
    rw [div_eq_mul_inv, ← Real.exp_neg, show q ^ k = Real.exp (-(k : ℝ) * Real.pi) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    congr 1; ring_nf
  rw [hqpow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hq0) k),
    ← coeff_P_eq_A k k le_rfl]
  have hqsplit : q ^ k = (2 * q) ^ k * (1 / 2 : ℝ) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [hqsplit]
  have hQle : ((Q k).coeff k : ℝ) * (2 * q) ^ k ≤ C := by
    have := sum_Q_coeffs_le k (by positivity) h2q1 {k}
    simpa using this
  calc |((P k).coeff k : ℝ)| * ((2 * q) ^ k * (1 / 2 : ℝ) ^ k)
      ≤ ((Q k).coeff k : ℝ) * ((2 * q) ^ k * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right (abs_coeff_P_le_Q k k) (by positivity)
    _ = (((Q k).coeff k : ℝ) * (2 * q) ^ k) * (1 / 2 : ℝ) ^ k := by ring
    _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hQle (by positivity)

private theorem proof :
    ∑' k : ℕ, (A010815 k : ℝ) / Real.exp ((k : ℝ) * Real.pi) =
      ∏' n : ℕ, (1 - Real.exp (-Real.pi) ^ (n + 1)) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q < 1 / 4 := exp_neg_pi_lt_quarter
  have hmulti : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
    have hsum : Summable (fun n : ℕ => -(q ^ (n + 1))) := by
      have : Summable (fun n : ℕ => q * q ^ n) :=
        (summable_geometric_of_lt_one (le_of_lt hq0) (by linarith)).mul_left q
      exact (this.congr fun n => by rw [pow_succ']).neg
    have h1 := Real.multipliable_one_add_of_summable hsum
    exact h1.congr fun n => by ring
  have htend_prod : Tendsto (fun N : ℕ => ∏ m ∈ Finset.Icc 1 N, (1 - q ^ m)) atTop
      (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))) := by
    have h1 := hmulti.hasProd.tendsto_prod_nat
    refine h1.congr fun N => ?_
    refine Finset.prod_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have htend_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (A010815 k : ℝ) * q ^ k) atTop
      (𝓝 (∑' k : ℕ, (A010815 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))) := by
    have h1 := (summable_A.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, show q ^ k = Real.exp (-(k : ℝ) * Real.pi) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    congr 1; ring_nf
  have htend_diff : Tendsto (fun N : ℕ => (∏ m ∈ Finset.Icc 1 N, (1 - q ^ m)) -
      ∑ k ∈ Finset.range (N + 1), (A010815 k : ℝ) * q ^ k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        Real.exp ((2 * q) / (1 - 2 * q)) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.exp ((2 * q) / (1 - 2 * q)))
    refine squeeze_zero_norm (fun N => ?_) h0
    rw [Real.norm_eq_abs]
    exact tail_bound N
  have hsub := htend_prod.sub htend_sum
  have heq := tendsto_nhds_unique hsub htend_diff
  linarith

end OMA.P_oeis_a259148

theorem OMA.solution : type_of% @OMA.S_oeis_a259148.main := OMA.P_oeis_a259148.proof
