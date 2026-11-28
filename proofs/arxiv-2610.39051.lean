import OMAStatements.S_arxiv_2610_39051

open PowerSeries OMA.S_arxiv_2610_39051

namespace Arxiv261039051Disproof

private def QQ : ℕ → ℤ
  | 0 => 423752000
  | 1 => -2966264000
  | 2 => 9076767840
  | 3 => -15745413600
  | 4 => 16729501950
  | 5 => -10891973610
  | 6 => 4025294595
  | 7 => -651714363
  | _ => 0

private def W : ℕ → ℤ
  | 1 => 997989
  | 2 => 3841963
  | 3 => 7438571
  | 4 => 11378453
  | 5 => 15702062
  | 6 => 20682720
  | 7 => 26647628
  | 8 => 33853705
  | 9 => 42418689
  | 10 => 52296234
  | 11 => 63278696
  | 12 => 75012695
  | 13 => 87018367
  | 14 => 98710504
  | 15 => 109425558
  | 16 => 118460694
  | 17 => 125129089
  | 18 => 128830364
  | 19 => 129128400
  | 20 => 125823251
  | 21 => 119001506
  | 22 => 109051366
  | 23 => 96634693
  | 24 => 82616938
  | 25 => 67964952
  | 26 => 53629859
  | 27 => 40435562
  | 28 => 28992205
  | 29 => 19648381
  | 30 => 12487492
  | 31 => 7364531
  | 32 => 3971856
  | 33 => 1917974
  | 34 => 802772
  | 35 => 275800
  | 36 => 70000
  | 37 => 10000
  | _ => 0

private def alpha (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 8, if 1 ≤ r + j ∧ r + j ≤ 37 then W (r + j) * QQ j else 0

private lemma alpha_zero_pos : 0 < alpha 0 := by decide

private lemma alpha_nonneg : ∀ r : Fin 38, 0 ≤ alpha r.1 := by decide

private lemma qPade_coeff_val (j : ℕ) :
    coeff j (qPade 44 7) * (51 : ℚ) ^ j * 423752000 = (QQ j : ℚ) := by
  have hq : coeff j (qPade 44 7) =
      if j < 8 then
        (((Nat.factorial (44 + 7 - j) * Nat.factorial 7 : ℕ) : ℚ) /
          ((Nat.factorial (44 + 7) * Nat.factorial (7 - j) * Nat.factorial j : ℕ) : ℚ)) *
          (-1 : ℚ) ^ j
      else 0 := by
    simp only [qPade, map_sum, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (7 + 1)) j]
    simp only [Finset.mem_range]
  rw [hq]
  have hF44 : ((Nat.factorial 44 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero 44
  have h51 : ((Nat.factorial 51 : ℕ) : ℚ) =
      51 * 50 * 49 * 48 * 47 * 46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 51 = 51 * (50 * (49 * (48 * (47 * (46 * (45 * Nat.factorial 44)))))) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h50 : ((Nat.factorial 50 : ℕ) : ℚ) =
      50 * 49 * 48 * 47 * 46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 50 = 50 * (49 * (48 * (47 * (46 * (45 * Nat.factorial 44))))) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h49 : ((Nat.factorial 49 : ℕ) : ℚ) =
      49 * 48 * 47 * 46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 49 = 49 * (48 * (47 * (46 * (45 * Nat.factorial 44)))) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h48 : ((Nat.factorial 48 : ℕ) : ℚ) =
      48 * 47 * 46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 48 = 48 * (47 * (46 * (45 * Nat.factorial 44))) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h47 : ((Nat.factorial 47 : ℕ) : ℚ) =
      47 * 46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 47 = 47 * (46 * (45 * Nat.factorial 44)) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h46 : ((Nat.factorial 46 : ℕ) : ℚ) =
      46 * 45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 46 = 46 * (45 * Nat.factorial 44) := by
      simp only [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have h45 : ((Nat.factorial 45 : ℕ) : ℚ) =
      45 * ((Nat.factorial 44 : ℕ) : ℚ) := by
    have : Nat.factorial 45 = 45 * Nat.factorial 44 := Nat.factorial_succ 44
    rw [this]; push_cast; ring
  by_cases hj : j < 8
  · interval_cases j <;>
      simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceIte, QQ, Nat.cast_mul, h51, h50, h49, h48,
        h47, h46, h45] <;>
      field_simp [hF44] <;>
      norm_num [Nat.factorial]
  · have hQQ0 : QQ j = 0 := by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
      | n + 8 => rfl
    simp [hj, hQQ0]

private lemma qPade_coeff_zero_of_ge (j : ℕ) (hj : 8 ≤ j) : coeff j (qPade 44 7) = 0 := by
  have h := qPade_coeff_val j
  have hQQ0 : QQ j = 0 := by
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
    | n + 8 => rfl
  rw [hQQ0, Int.cast_zero] at h
  have hne : (51 : ℚ) ^ j * 423752000 ≠ 0 := by positivity
  rw [mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_right hne

private lemma disproof_main : ¬ (∀ (k m : ℕ), Odd m →
    ∀ (c : PowerSeries ℚ), qPade k m * c = 1 →
      ∀ (n : ℕ), 0 < PowerSeries.coeff n c) := by
  intro hmain
  have hcc : constantCoeff (qPade 44 7) = 1 := by
    have h0 := qPade_coeff_val 0
    simp only [QQ, pow_zero, mul_one, coeff_zero_eq_constantCoeff] at h0
    norm_num at h0
    linarith
  have hu : IsUnit (qPade 44 7) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hcc]; exact isUnit_one)
  let c : PowerSeries ℚ := ↑(hu.unit⁻¹)
  have hmul : qPade 44 7 * c = 1 := by
    change (hu.unit : PowerSeries ℚ) * ↑(hu.unit⁻¹) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpos : ∀ n : ℕ, 0 < coeff n c := hmain 44 7 ⟨3, rfl⟩ c hmul
  let C : ℕ → ℚ := fun r => (51 : ℚ) ^ r * coeff r c
  have hC_pos : ∀ r : ℕ, 0 < C r := fun r => mul_pos (by positivity) (hpos r)
  have hrec : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range 8, (if j ≤ n then (QQ j : ℚ) * C (n - j) else 0) = 0 := by
    intro n hn
    have hc_zero : coeff n (qPade 44 7 * c) = 0 := by
      rw [hmul, coeff_one, if_neg (by omega)]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc_zero
    have hsum1 : ∑ j ∈ Finset.range (n + 1), coeff j (qPade 44 7) * coeff (n - j) c =
        ∑ j ∈ Finset.range 8, if j ≤ n then coeff j (qPade 44 7) * coeff (n - j) c else 0 := by
      have hite : ∑ j ∈ Finset.range (n + 1), coeff j (qPade 44 7) * coeff (n - j) c =
          ∑ j ∈ Finset.range (n + 1), if j ≤ n then coeff j (qPade 44 7) * coeff (n - j) c else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hjn]
      rw [hite]
      by_cases hn8 : n + 1 ≤ 8
      · refine Finset.sum_subset (Finset.range_mono hn8) fun j _ hnot => ?_
        have hjn : ¬ j ≤ n := by
          simp only [Finset.mem_range] at hnot
          omega
        simp [hjn]
      · push Not at hn8
        symm
        refine Finset.sum_subset (Finset.range_mono (le_of_lt hn8)) fun j _ hnot => ?_
        have hj8 : 8 ≤ j := by
          simp only [Finset.mem_range] at hnot
          omega
        split_ifs
        · rw [qPade_coeff_zero_of_ge j hj8, zero_mul]
        · rfl
    rw [hsum1] at hc_zero
    have hscale := congrArg (fun x => x * ((51 : ℚ) ^ n * 423752000)) hc_zero
    simp only [zero_mul, Finset.sum_mul] at hscale
    refine Eq.trans ?_ hscale
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte]
      have hpow : (51 : ℚ) ^ n = (51 : ℚ) ^ j * (51 : ℚ) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      have hqv := qPade_coeff_val j
      dsimp only [C]
      rw [hpow]
      calc (QQ j : ℚ) * ((51 : ℚ) ^ (n - j) * coeff (n - j) c)
          = (coeff j (qPade 44 7) * (51 : ℚ) ^ j * 423752000) *
              ((51 : ℚ) ^ (n - j) * coeff (n - j) c) := by rw [hqv]
        _ = coeff j (qPade 44 7) * coeff (n - j) c *
              ((51 : ℚ) ^ j * (51 : ℚ) ^ (n - j) * 423752000) := by ring
    · simp only [hjn, ↓reduceIte, zero_mul]
  have htotal0 : ∑ n ∈ Finset.Icc 1 37, (W n : ℚ) *
      (∑ j ∈ Finset.range 8, if j ≤ n then (QQ j : ℚ) * C (n - j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [hrec n (Finset.mem_Icc.mp hn).1, mul_zero]
  have hrearrange : ∑ n ∈ Finset.Icc 1 37, (W n : ℚ) *
      (∑ j ∈ Finset.range 8, if j ≤ n then (QQ j : ℚ) * C (n - j) else 0) =
      ∑ r ∈ Finset.range 38, (alpha r : ℚ) * C r := by
    have hL : ∑ n ∈ Finset.Icc 1 37, (W n : ℚ) *
        (∑ j ∈ Finset.range 8, if j ≤ n then (QQ j : ℚ) * C (n - j) else 0) =
        ∑ j ∈ Finset.range 8, ∑ n ∈ Finset.Icc 1 37,
          if j ≤ n then (W n : ℚ) * (QQ j : ℚ) * C (n - j) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have hR : ∑ r ∈ Finset.range 38, (alpha r : ℚ) * C r =
        ∑ j ∈ Finset.range 8, ∑ r ∈ Finset.range 38,
          if 1 ≤ r + j ∧ r + j ≤ 37 then (W (r + j) : ℚ) * (QQ j : ℚ) * C r else 0 := by
      have ha_cast : ∀ r, (alpha r : ℚ) =
          ∑ j ∈ Finset.range 8, if 1 ≤ r + j ∧ r + j ≤ 37 then (W (r + j) : ℚ) * (QQ j : ℚ) else 0 := by
        intro r
        simp only [alpha, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      simp_rw [ha_cast, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∑ n ∈ Finset.Icc 1 37, (if j ≤ n then (W n : ℚ) * (QQ j : ℚ) * C (n - j) else 0) =
        ∑ n ∈ (Finset.Icc 1 37).filter (fun n => j ≤ n), (W n : ℚ) * (QQ j : ℚ) * C (n - j) := by
      rw [Finset.sum_filter]
    have h2 : ∑ r ∈ Finset.range 38,
          (if 1 ≤ r + j ∧ r + j ≤ 37 then (W (r + j) : ℚ) * (QQ j : ℚ) * C r else 0) =
        ∑ r ∈ (Finset.range 38).filter (fun r => 1 ≤ r + j ∧ r + j ≤ 37),
          (W (r + j) : ℚ) * (QQ j : ℚ) * C r := by
      rw [Finset.sum_filter]
    rw [h1, h2]
    refine Finset.sum_bij' (fun n _ => n - j) (fun r _ => r + j) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      omega
    · intro r _
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Nat.sub_add_cancel hn.2]
  rw [hrearrange] at htotal0
  have hpos_sum : 0 < ∑ r ∈ Finset.range 38, (alpha r : ℚ) * C r := by
    have h0_pos : 0 < (alpha 0 : ℚ) * C 0 :=
      mul_pos (by exact_mod_cast alpha_zero_pos) (hC_pos 0)
    have hnn : ∀ r ∈ Finset.range 38, 0 ≤ (alpha r : ℚ) * C r := by
      intro r hr
      have hr' : r < 38 := Finset.mem_range.mp hr
      exact mul_nonneg (by exact_mod_cast alpha_nonneg ⟨r, hr'⟩) (le_of_lt (hC_pos r))
    have hle := Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : 0 < 38))
    linarith
  linarith

end Arxiv261039051Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_39051.main) :=
  Arxiv261039051Disproof.disproof_main
