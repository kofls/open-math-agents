import OMAStatements.S_oeis_a357539

namespace OMA.P_oeis_a357539

open OMA.S_oeis_a357539
open Finset Filter Topology

/-! ### Step 1: Existence of the Omega constant w > 0 with w * exp w = 1 -/

private lemma exists_omega : ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 := by
  let f : ℝ → ℝ := fun x => x * Real.exp x
  have hcont : Continuous f := continuous_id.mul Real.continuous_exp
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 1 ≤ f 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    simp only [f, one_mul]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨by linarith, hf1⟩
  obtain ⟨w, hwIcc, hfw⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at hfw
    simp [f] at hfw
  exact ⟨w, lt_of_le_of_ne hwIcc.1 (Ne.symm hw0), hfw⟩

/-! ### Step 2: Exact formula for coeff n ((X * exp ℚ) ^ m) -/

private lemma coeff_exp_pow (m : ℕ) :
    ∀ r : ℕ, PowerSeries.coeff r ((PowerSeries.exp ℚ) ^ m) =
      (m : ℚ) ^ r / (r.factorial : ℚ) := by
  induction m with
  | zero =>
    intro r
    cases r with
    | zero => simp [PowerSeries.coeff_one]
    | succ r => simp [PowerSeries.coeff_one]
  | succ m ih =>
    intro r
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsum :
        ∑ p ∈ Finset.antidiagonal r,
            PowerSeries.coeff p.1 ((PowerSeries.exp ℚ) ^ m) *
              PowerSeries.coeff p.2 (PowerSeries.exp ℚ) =
          ∑ i ∈ Finset.range (r + 1),
            ((m : ℚ) ^ i / (i.factorial : ℚ)) * (1 / ((r - i).factorial : ℚ)) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i ((PowerSeries.exp ℚ) ^ m) * PowerSeries.coeff j (PowerSeries.exp ℚ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i, PowerSeries.coeff_exp]
      simp [Algebra.algebraMap_eq_smul_one, one_div]
    rw [hsum]
    have hfac_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [eq_div_iff hfac_ne, Finset.sum_mul]
    have hterm :
        ∑ i ∈ Finset.range (r + 1),
            ((m : ℚ) ^ i / (i.factorial : ℚ)) * (1 / ((r - i).factorial : ℚ)) * (r.factorial : ℚ) =
          ∑ i ∈ Finset.range (r + 1), (m : ℚ) ^ i * (1 : ℚ) ^ (r - i) * (r.choose i : ℚ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (r.choose i : ℚ) * (i.factorial : ℚ) * ((r - i).factorial : ℚ) = (r.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
      have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hri_ne : ((r - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - i))
      rw [one_pow, mul_one, ← hch]
      field_simp
    rw [hterm, ← add_pow (m : ℚ) 1 r]
    push_cast
    rfl

private lemma coeff_X_mul_exp_pow (m n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℚ) ^ m) =
      if m ≤ n then (m : ℚ) ^ (n - m) / ((n - m).factorial : ℚ) else 0 := by
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_exp_pow m (n - m)
  · rfl

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  exact Nat.mul_div_cancel' heven

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k + 1 := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  have h3 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma a_div_fact_eq (n : ℕ) :
    (a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        if tri k ≤ n then (tri k : ℝ) ^ (n - tri k) / ((n - tri k).factorial : ℝ) else 0 := by
  unfold a
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Rat.cast_mul, Rat.cast_natCast, mul_div_cancel_left₀ _ hfn, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (((PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℚ) ^ (tri k))) : ℚ) : ℝ) = _
  rw [coeff_X_mul_exp_pow]
  split_ifs <;> simp

/-! ### Step 3: Elementary Stirling bound and exponential upper bound -/

private lemma factorial_le_stirling (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.exp 1 * (((r + 1 : ℝ) ^ (r + 1)) / Real.exp (r + 1 : ℝ)) := by
  induction r with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, pow_one]
    have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    rw [mul_div_cancel₀ _ he]
  | succ r ih =>
    have hstep : Real.exp 1 ≤ ((r + 2 : ℝ) / (r + 1 : ℝ)) ^ (r + 2) := by
      have hle := Real.add_one_le_exp (-(1 : ℝ) / (r + 2 : ℝ))
      have hfrac : -(1 : ℝ) / (r + 2 : ℝ) + 1 = (r + 1 : ℝ) / (r + 2 : ℝ) := by
        field_simp; ring
      rw [hfrac] at hle
      have hpow : ((r + 1 : ℝ) / (r + 2 : ℝ)) ^ (r + 2) ≤ (Real.exp (-(1 : ℝ) / (r + 2 : ℝ))) ^ (r + 2) :=
        pow_le_pow_left₀ (by positivity) hle (r + 2)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : ((r + 2 : ℕ) : ℝ) * (-(1 : ℝ) / (r + 2 : ℝ)) = -1 := by
        push_cast; field_simp
      rw [hmul, Real.exp_neg] at hpow
      have hinv := (inv_le_inv₀ (by positivity : 0 < (Real.exp 1)⁻¹)
        (by positivity : 0 < ((r + 1 : ℝ) / (r + 2 : ℝ)) ^ (r + 2))).mpr hpow
      rw [inv_inv, ← inv_pow, inv_div] at hinv
      exact hinv
    have hfac : ((r + 1).factorial : ℝ) = (r + 1 : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac]
    have h1 : (r + 1 : ℝ) * (r.factorial : ℝ) ≤
        (r + 1 : ℝ) * (Real.exp 1 * (((r + 1 : ℝ) ^ (r + 1)) / Real.exp (r + 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine le_trans h1 ?_
    have h1pos : 0 < Real.exp 1 := Real.exp_pos 1
    push_cast
    rw [Real.exp_add ((r : ℝ) + 1) 1, show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
    have hpow_le : (r + 1 : ℝ) ^ (r + 2) * Real.exp 1 ≤ (r + 2 : ℝ) ^ (r + 2) := by
      have h := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (r + 1 : ℝ) ^ (r + 2))
      rw [div_pow, mul_div_cancel₀ _ (by positivity : (r + 1 : ℝ) ^ (r + 2) ≠ 0)] at h
      exact h
    have heqL : (r + 1 : ℝ) * (Real.exp 1 * ((r + 1 : ℝ) ^ (r + 1) / Real.exp (r + 1 : ℝ))) =
        (Real.exp 1 * ((r + 1 : ℝ) ^ (r + 2) * Real.exp 1)) / (Real.exp (r + 1 : ℝ) * Real.exp 1) := by
      have hne1 : Real.exp 1 ≠ 0 := ne_of_gt h1pos
      have hne2 : Real.exp (r + 1 : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
      rw [pow_succ']
      field_simp
      ring
    have heqR : Real.exp 1 * ((r + 2 : ℝ) ^ (r + 2) / (Real.exp (r + 1 : ℝ) * Real.exp 1)) =
        (Real.exp 1 * (r + 2 : ℝ) ^ (r + 2)) / (Real.exp (r + 1 : ℝ) * Real.exp 1) := by
      have hne1 : Real.exp 1 ≠ 0 := ne_of_gt h1pos
      have hne2 : Real.exp (r + 1 : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp
    rw [heqL, heqR]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_of_lt h1pos)) (by positivity)

private lemma term_le_inv_w_pow {w : ℝ} (hw : 0 < w) (hwe : w * Real.exp w = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    (m : ℝ) ^ (n - m) / ((n - m).factorial : ℝ) ≤ (1 / w) ^ n := by
  have hwn_pos : 0 < w ^ n := pow_pos hw n
  have hmul : w ^ n * ((m : ℝ) ^ (n - m) / ((n - m).factorial : ℝ)) ≤ 1 := by
    have hsplit : w ^ n = w ^ (n - m) * w ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hsplit]
    have hrew : w ^ (n - m) * w ^ m * ((m : ℝ) ^ (n - m) / ((n - m).factorial : ℝ)) =
        ((w * (m : ℝ)) ^ (n - m) / ((n - m).factorial : ℝ)) * w ^ m := by
      rw [mul_pow]; ring
    rw [hrew]
    have hexp_le : (w * (m : ℝ)) ^ (n - m) / ((n - m).factorial : ℝ) ≤ Real.exp (w * (m : ℝ)) :=
      Real.pow_div_factorial_le_exp (w * (m : ℝ)) (by positivity) (n - m)
    calc
      ((w * (m : ℝ)) ^ (n - m) / ((n - m).factorial : ℝ)) * w ^ m
          ≤ Real.exp (w * (m : ℝ)) * w ^ m := mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (w * Real.exp w) ^ m := by
          rw [mul_pow, mul_comm w (m : ℝ), Real.exp_nat_mul, mul_comm]
      _ = 1 := by rw [hwe, one_pow]
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hwn_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hwn_pos)] at hdiv
  simpa [one_div, inv_pow] using hdiv

private lemma upper_bound {w : ℝ} (hw : 0 < w) (hwe : w * Real.exp w = 1) (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℝ) / (n.factorial : ℝ)) ^ (1 / (n : ℝ)) ≤
      ((n + 1 : ℝ) ^ (1 / (n : ℝ))) * (1 / w) := by
  have hsum_le : (a n : ℝ) / (n.factorial : ℝ) ≤ (n + 1 : ℝ) * (1 / w) ^ n := by
    rw [a_div_fact_eq]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (if tri k ≤ n then (tri k : ℝ) ^ (n - tri k) / ((n - tri k).factorial : ℝ) else 0) ≤
          (1 / w) ^ n := by
      intro k _
      split_ifs with h
      · exact term_le_inv_w_pow hw hwe h
      · positivity
    calc
      ∑ k ∈ Finset.range (n + 1),
          (if tri k ≤ n then (tri k : ℝ) ^ (n - tri k) / ((n - tri k).factorial : ℝ) else 0)
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 / w) ^ n := Finset.sum_le_sum hterm
      _ = (n + 1 : ℝ) * (1 / w) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hnonneg : 0 ≤ (a n : ℝ) / (n.factorial : ℝ) := by
    rw [a_div_fact_eq]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    ((a n : ℝ) / (n.factorial : ℝ)) ^ (1 / (n : ℝ))
        ≤ ((n + 1 : ℝ) * (1 / w) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hnonneg hsum_le (by positivity)
    _ = ((n + 1 : ℝ) ^ (1 / (n : ℝ))) * (((1 / w) ^ n) ^ (1 / (n : ℝ))) :=
          Real.mul_rpow (by positivity) (by positivity)
    _ = ((n + 1 : ℝ) ^ (1 / (n : ℝ))) * (1 / w) := by
          rw [← Real.rpow_natCast (1 / w) n, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]

/-! ### Step 4: Lower bound via optimal triangular index -/

private lemma exists_best_tri {w : ℝ} (hw : 0 < w) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ tri k ≤ n ∧ (tri k : ℝ) ≤ (n : ℝ) / (1 + w) ∧
      (n : ℝ) / (1 + w) < (tri (k + 1) : ℝ) := by
  have hex : ∃ j : ℕ, (n : ℝ) / (1 + w) < (tri j : ℝ) := by
    refine ⟨n + 1, ?_⟩
    have hle : n + 1 ≤ tri (n + 1) := by
      have h2 := two_mul_tri (n + 1)
      have : 2 * (n + 1) ≤ (n + 1) * (n + 1 + 1) := by nlinarith
      omega
    have h1 : (n : ℝ) / (1 + w) < (n : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have h2 : (n : ℝ) < (tri (n + 1) : ℝ) := by exact_mod_cast (by omega : n < tri (n + 1))
    linarith
  classical
  let j := Nat.find hex
  have hj_spec : (n : ℝ) / (1 + w) < (tri j : ℝ) := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have hje : j = 0 := by omega
    rw [hje] at hj_spec
    have htri0 : tri 0 = 0 := rfl
    rw [htri0, Nat.cast_zero] at hj_spec
    have hn_pos : (0 : ℝ) < (n : ℝ) / (1 + w) := by positivity
    linarith
  let k := j - 1
  have hk_succ : k + 1 = j := Nat.sub_add_cancel hj_pos
  have hk_le : (tri k : ℝ) ≤ (n : ℝ) / (1 + w) := by
    have hmin := Nat.find_min hex (show k < j by omega)
    linarith
  have htri_lt_n : (tri k : ℝ) < (n : ℝ) := by
    have h1 : (n : ℝ) / (1 + w) < (n : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    linarith
  have htri_le_n : tri k ≤ n := by
    exact_mod_cast (le_of_lt htri_lt_n)
  have hk_le_n : k ≤ n := by
    have h2 := two_mul_tri k
    by_cases h0 : k = 0
    · omega
    · have : 2 * k ≤ k * (k + 1) := by nlinarith
      omega
  exact ⟨k, hk_le_n, htri_le_n, hk_le, by rwa [hk_succ]⟩

private noncomputable def optK (w : ℝ) (n : ℕ) : ℕ :=
  if h : 0 < w ∧ 1 ≤ n then Classical.choose (exists_best_tri h.1 n h.2) else 0

private lemma optK_spec {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) :
    optK w n ≤ n ∧ tri (optK w n) ≤ n ∧
      (tri (optK w n) : ℝ) ≤ (n : ℝ) / (1 + w) ∧
      (n : ℝ) / (1 + w) < (tri (optK w n + 1) : ℝ) := by
  unfold optK
  rw [dif_pos ⟨hw, hn⟩]
  exact Classical.choose_spec (exists_best_tri hw n hn)

private lemma optK_le_sqrt {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) :
    (optK w n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
  have hspec := optK_spec hw hn
  have h2 := two_mul_tri (optK w n)
  have hsq : (optK w n : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have hnat : (optK w n) * (optK w n) ≤ 2 * n := by
      have : optK w n * optK w n ≤ optK w n * (optK w n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    have hcast : ((optK w n * optK w n : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma tendsto_one_div_nat :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun n => by simp [one_div])

private lemma tendsto_tri_div {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n : ℕ => (tri (optK w n) : ℝ) / (n : ℝ)) atTop (nhds (1 / (1 + w))) := by
  have hup : Tendsto (fun _n : ℕ => (1 : ℝ) / (1 + w)) atTop (nhds (1 / (1 + w))) :=
    tendsto_const_nhds
  have hlow : Tendsto (fun n : ℕ => 1 / (1 + w) - (Real.sqrt (2 * (n : ℝ)) + 1) / (n : ℝ))
      atTop (nhds (1 / (1 + w))) := by
    have hsqrt_div : Tendsto (fun n : ℕ => (Real.sqrt (2 * (n : ℝ)) + 1) / (n : ℝ))
        atTop (nhds 0) := by
      have h2n : Tendsto (fun n : ℕ => 2 * (1 / (n : ℝ))) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_one_div_nat.const_mul (2 : ℝ)
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (2 * (1 / (n : ℝ)))) atTop (nhds 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp h2n
        rw [Real.sqrt_zero] at h
        exact h
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := tendsto_one_div_nat
      have hsum : Tendsto (fun n : ℕ => Real.sqrt (2 * (1 / (n : ℝ))) + 1 / (n : ℝ))
          atTop (nhds 0) := by simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [add_div]
      congr 1
      have hsq_eq : (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) ^ 2 = 2 * (1 / (n : ℝ)) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    simpa using hup.sub hsqrt_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspec := optK_spec hw hn
    have hsqrt := optK_le_sqrt hw hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hts : (tri (optK w n + 1) : ℝ) = (tri (optK w n) : ℝ) + (optK w n : ℝ) + 1 := by
      exact_mod_cast tri_succ (optK w n)
    have hlb : (n : ℝ) / (1 + w) - (Real.sqrt (2 * (n : ℝ)) + 1) ≤ (tri (optK w n) : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hlb (le_of_lt hn_pos)
    rw [sub_div, div_div, mul_comm (1 + w) (n : ℝ), ← div_div, div_self (ne_of_gt hn_pos)] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspec := optK_spec hw hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv := div_le_div_of_nonneg_right hspec.2.2.1 (le_of_lt hn_pos)
    rw [div_div, mul_comm (1 + w) (n : ℝ), ← div_div, div_self (ne_of_gt hn_pos)] at hdiv
    exact hdiv

private lemma tendsto_add_one_rpow_inv :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (n + 1 : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_nat
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hprod := hcomp.mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)), mul_comm]

private lemma limit_val {w : ℝ} (hw : 0 < w) (hwe : w * Real.exp w = 1) :
    (Real.exp 1 / w) ^ (w / (1 + w)) = 1 / w := by
  have hlogw : Real.log w = -w := by
    have h := congrArg Real.log hwe
    rw [Real.log_mul (ne_of_gt hw) (ne_of_gt (Real.exp_pos w)), Real.log_exp, Real.log_one] at h
    linarith
  have hpos : 0 < Real.exp 1 / w := by positivity
  rw [Real.rpow_def_of_pos hpos, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hw),
    Real.log_exp, hlogw]
  have hmul : (1 - -w) * (w / (1 + w)) = w := by
    have h1w : (1 + w : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hmul]
  have hinv : Real.exp w = 1 / w := by
    rw [eq_div_iff (ne_of_gt hw), mul_comm]
    exact hwe
  exact hinv

private lemma main_proof :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 ∧
      Tendsto
        (fun n : ℕ => ((a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)))
        atTop (nhds (1 / w)) := by
  obtain ⟨w, hw, hwe⟩ := exists_omega
  refine ⟨w, hw, hwe, ?_⟩
  have hup_lim : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ (1 / (n : ℝ))) * (1 / w))
      atTop (nhds (1 / w)) := by
    simpa using tendsto_add_one_rpow_inv.mul tendsto_const_nhds
  let lowSeq : ℕ → ℝ := fun n =>
    (((n + 1 : ℝ) ^ (1 / (n : ℝ)))⁻¹) *
      (((tri (optK w n) : ℝ) * Real.exp 1 / ((n - tri (optK w n) : ℕ) + 1 : ℝ)) ^
        (((n - tri (optK w n) : ℕ) : ℝ) / (n : ℝ)))
  have htri_lim := tendsto_tri_div hw
  have hrem_lim : Tendsto (fun n : ℕ => ((n - tri (optK w n) : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds (w / (1 + w))) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (tri (optK w n) : ℝ) / (n : ℝ))
        atTop (nhds (1 - 1 / (1 + w))) := tendsto_const_nhds.sub htri_lim
    have heq : 1 - 1 / (1 + w) = w / (1 + w) := by
      have h1w : (1 + w : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [heq] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hspec := optK_spec hw hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hspec.2.1, sub_div, div_self hn0]
  have hrem1_lim : Tendsto (fun n : ℕ => (((n - tri (optK w n) : ℕ) + 1 : ℝ) / (n : ℝ)))
      atTop (nhds (w / (1 + w))) := by
    have hsum := hrem_lim.add tendsto_one_div_nat
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _hn
    rw [← add_div]
  have hbase_lim : Tendsto (fun n : ℕ =>
      (tri (optK w n) : ℝ) * Real.exp 1 / ((n - tri (optK w n) : ℕ) + 1 : ℝ))
      atTop (nhds (Real.exp 1 / w)) := by
    have hnum : Tendsto (fun n : ℕ => ((tri (optK w n) : ℝ) / (n : ℝ)) * Real.exp 1)
        atTop (nhds ((1 / (1 + w)) * Real.exp 1)) := htri_lim.mul tendsto_const_nhds
    have hdiv := hnum.div hrem1_lim (by positivity : w / (1 + w) ≠ 0)
    have hval : (1 / (1 + w)) * Real.exp 1 / (w / (1 + w)) = Real.exp 1 / w := by
      have h1w : (1 + w : ℝ) ≠ 0 := by linarith
      have hw0 : w ≠ 0 := ne_of_gt hw
      field_simp
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Pi.div_apply]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hn0]
  have hpow_lim : Tendsto (fun n : ℕ =>
      ((tri (optK w n) : ℝ) * Real.exp 1 / ((n - tri (optK w n) : ℕ) + 1 : ℝ)) ^
        (((n - tri (optK w n) : ℕ) : ℝ) / (n : ℝ)))
      atTop (nhds (1 / w)) := by
    rw [← limit_val hw hwe, Real.rpow_def_of_pos (by positivity : 0 < Real.exp 1 / w)]
    have hlog_lim : Tendsto (fun n : ℕ =>
        Real.log ((tri (optK w n) : ℝ) * Real.exp 1 / ((n - tri (optK w n) : ℕ) + 1 : ℝ)))
        atTop (nhds (Real.log (Real.exp 1 / w))) :=
      (Real.continuousAt_log (by positivity : Real.exp 1 / w ≠ 0)).tendsto.comp hbase_lim
    have hexp_lim := (Real.continuous_exp.tendsto _).comp (hlog_lim.mul hrem_lim)
    refine hexp_lim.congr' ?_
    filter_upwards [hbase_lim.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < Real.exp 1 / w))] with n hpos
    simp only [Function.comp_apply]
    exact (Real.rpow_def_of_pos hpos _).symm
  have hlow_lim : Tendsto lowSeq atTop (nhds (1 / w)) := by
    have hinv := tendsto_add_one_rpow_inv.inv₀ one_ne_zero
    rw [inv_one] at hinv
    simpa [lowSeq] using hinv.mul hpow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hspec := optK_spec hw hn
    let k := optK w n
    let m := tri k
    let r := n - m
    have hm_le : m ≤ n := hspec.2.1
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : (m : ℝ) ^ r / (r.factorial : ℝ) ≤ (a n : ℝ) / (n.factorial : ℝ) := by
      rw [a_div_fact_eq]
      have hnonneg : ∀ j ∈ Finset.range (n + 1),
          0 ≤ (if tri j ≤ n then (tri j : ℝ) ^ (n - tri j) / ((n - tri j).factorial : ℝ) else 0) := by
        intro j _
        split_ifs <;> positivity
      have hle := Finset.single_le_sum hnonneg hk_mem
      rwa [if_pos hm_le] at hle
    have hst := factorial_le_stirling r
    have hst_inv : (1 / ((r + 1 : ℝ))) * (((m : ℝ) * Real.exp 1 / (r + 1 : ℝ)) ^ r) ≤
        (m : ℝ) ^ r / (r.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hr1_pos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
      have hexp_pos : (0 : ℝ) < Real.exp (r + 1 : ℝ) := Real.exp_pos _
      have h1 : (m : ℝ) ^ r / (Real.exp 1 * (((r + 1 : ℝ) ^ (r + 1)) / Real.exp (r + 1 : ℝ))) ≤
          (m : ℝ) ^ r / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfac_pos hst
      refine le_trans ?_ h1
      have heq : (1 / (r + 1 : ℝ)) * (((m : ℝ) * Real.exp 1 / (r + 1 : ℝ)) ^ r) =
          (m : ℝ) ^ r / (Real.exp 1 * (((r + 1 : ℝ) ^ (r + 1)) / Real.exp (r + 1 : ℝ))) := by
        rw [div_pow, mul_pow, pow_succ, Real.exp_add (r : ℝ) 1, ← Real.exp_nat_mul, mul_one]
        field_simp
      exact le_of_eq heq
    have hterm_ge : (1 / (n + 1 : ℝ)) * (((m : ℝ) * Real.exp 1 / (r + 1 : ℝ)) ^ r) ≤
        (a n : ℝ) / (n.factorial : ℝ) := by
      have hrn : (r + 1 : ℝ) ≤ (n + 1 : ℝ) := by
        have : r ≤ n := Nat.sub_le n m
        exact_mod_cast Nat.add_le_add_right this 1
      have hdiv_le : 1 / (n + 1 : ℝ) ≤ 1 / (r + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hrn
      exact le_trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) (le_trans hst_inv hsingle)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow := Real.rpow_le_rpow (by positivity) hterm_ge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    refine le_trans ?_ hrpow
    rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity), mul_one_div]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact upper_bound hw hwe n hn

end OMA.P_oeis_a357539

theorem OMA.solution : type_of% @OMA.S_oeis_a357539.main :=
  OMA.P_oeis_a357539.main_proof
