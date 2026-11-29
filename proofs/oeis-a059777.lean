import OMAStatements.S_oeis_a059777

namespace OMA.S_oeis_a059777

private noncomputable abbrev Y : PowerSeries ℚ := -PowerSeries.X

private lemma Y_pow (k : ℕ) : Y ^ k = PowerSeries.C ((-1 : ℚ) ^ k) * PowerSeries.X ^ k := by
  rw [show Y = PowerSeries.C (-1 : ℚ) * PowerSeries.X by simp [Y]]
  rw [mul_pow, ← map_pow]

private lemma coeff_Y_pow (k n : ℕ) :
    PowerSeries.coeff n (Y ^ k) = if n = k then (-1 : ℚ) ^ k else 0 := by
  rw [Y_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma coeff_mul_Y_pow (f : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (Y ^ k * f) =
      if k ≤ n then (-1 : ℚ) ^ k * PowerSeries.coeff (n - k) f else 0 := by
  rw [Y_pow, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_eq_of_sub_eq_zero_le {f g : PowerSeries ℚ} {M : ℕ}
    (h : ∀ m ≤ M, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ m ≤ M, PowerSeries.coeff m (f - g) = 0 := by
  intro m hm
  rw [map_sub, h m hm, sub_self]

private lemma mul_congr_le {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {M : ℕ}
    (hf : ∀ m ≤ M, PowerSeries.coeff m f₁ = PowerSeries.coeff m f₂)
    (hg : ∀ m ≤ M, PowerSeries.coeff m g₁ = PowerSeries.coeff m g₂) :
    ∀ m ≤ M, PowerSeries.coeff m (f₁ * g₁) = PowerSeries.coeff m (f₂ * g₂) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = m := by simpa using hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma inv_congr_le {f g : PowerSeries ℚ} {M : ℕ}
    (hf0 : PowerSeries.constantCoeff f ≠ 0)
    (hfg : ∀ m ≤ M, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ m ≤ M, PowerSeries.coeff m f⁻¹ = PowerSeries.coeff m g⁻¹ := by
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
    have h0 := hfg 0 (Nat.zero_le M)
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    rw [← h0]; exact hf0
  have hinv_f : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf0
  have hinv_g : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have heq : PowerSeries.coeff m (f * f⁻¹) = PowerSeries.coeff m (g * g⁻¹) := by
      rw [hinv_f, hinv_g]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hmem : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := by simp
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
    have hsum :
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
            PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f⁻¹ =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
            PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 g⁻¹ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, m) := Finset.ne_of_mem_erase hp
      have hsum_p : p.1 + p.2 = m := by simpa using Finset.mem_of_mem_erase hp
      have hp2 : p.2 < m := by
        by_contra hge
        have hp2eq : p.2 = m := by omega
        have hp1eq : p.1 = 0 := by omega
        exact hne (Prod.ext hp1eq hp2eq)
      rw [hfg p.1 (by omega), ih p.2 hp2 (by omega)]
    rw [hsum] at heq
    have h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g := hfg 0 (Nat.zero_le M)
    rw [← h0] at heq
    have hf0' : PowerSeries.coeff 0 f ≠ 0 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
    have hmul : PowerSeries.coeff 0 f * PowerSeries.coeff m f⁻¹ =
        PowerSeries.coeff 0 f * PowerSeries.coeff m g⁻¹ := by linarith
    exact mul_left_cancel₀ hf0' hmul

private lemma coeff_prod_one_sub_Y_pow_eq {M : ℕ} (f : ℕ → ℕ) (S : Finset ℕ)
    (hf : ∀ j ∈ S, M < f j) :
    ∀ m ≤ M, PowerSeries.coeff m (∏ j ∈ S, (1 - Y ^ f j)) = PowerSeries.coeff m 1 := by
  induction S using Finset.induction_on with
  | empty => intro m _; simp
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha]
    have h1 : ∀ k ≤ M, PowerSeries.coeff k (1 - Y ^ f a) = PowerSeries.coeff k 1 := by
      intro k hk
      rw [map_sub, coeff_Y_pow]
      have hne : k ≠ f a := by
        have := hf a (Finset.mem_insert_self a s)
        omega
      simp [hne]
    have h2 : ∀ k ≤ M, PowerSeries.coeff k (∏ j ∈ s, (1 - Y ^ f j)) = PowerSeries.coeff k 1 :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hm' := mul_congr_le h1 h2 m hm
    simpa using hm'

private lemma coeff_prod_one_add_Y_pow_eq {M : ℕ} (f : ℕ → ℕ) (S : Finset ℕ)
    (hf : ∀ j ∈ S, M < f j) :
    ∀ m ≤ M, PowerSeries.coeff m (∏ j ∈ S, (1 + Y ^ f j)) = PowerSeries.coeff m 1 := by
  induction S using Finset.induction_on with
  | empty => intro m _; simp
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha]
    have h1 : ∀ k ≤ M, PowerSeries.coeff k (1 + Y ^ f a) = PowerSeries.coeff k 1 := by
      intro k hk
      rw [map_add, coeff_Y_pow]
      have hne : k ≠ f a := by
        have := hf a (Finset.mem_insert_self a s)
        omega
      simp [hne]
    have h2 : ∀ k ≤ M, PowerSeries.coeff k (∏ j ∈ s, (1 + Y ^ f j)) = PowerSeries.coeff k 1 :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hm' := mul_congr_le h1 h2 m hm
    simpa using hm'

/-! ### Part 1: Continued fraction evaluation `q 0 (n+1) - 1 ≡ (1 - Y) * ∑ Y^(m(m+1)/2)` -/

private noncomputable def A (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 2),
      if m * (m - 1) / 2 + k * m = n then (-1 : ℚ) ^ n else 0

private lemma A_zero_eq_one_add_A_one : A 0 = 1 + A 1 := by
  ext n
  unfold A
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [Finset.sum_range_succ']
    have h0 : (0 * (0 - 1) / 2 + 0 * 0 = n + 1) ↔ False := by simp
    simp only [h0, ↓reduceIte, add_zero]
    conv_rhs => rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ]
    have hlast : (n + 2) * (n + 2 - 1) / 2 + 1 * (n + 2) ≠ n + 1 := by omega
    rw [if_neg hlast, add_zero]
    conv_lhs => rw [show n + 1 + 1 = n + 2 by omega]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp : (m + 1) * (m + 1 - 1) / 2 + 0 * (m + 1) = m * (m - 1) / 2 + 1 * m := by
      cases m with
      | zero => simp
      | succ m =>
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega)]
        ring
    rw [hexp]

private lemma A_rec (k : ℕ) : A k = 1 + Y ^ k * A (k + 1) := by
  cases k with
  | zero =>
    simpa using A_zero_eq_one_add_A_one
  | succ k =>
    ext n
    rw [map_add, PowerSeries.coeff_one, coeff_mul_Y_pow]
    unfold A
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, add_zero, pow_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h1 : ¬ (1 * (1 - 1) / 2 + (k + 1) * 1 = 0) := by omega
      simp [h1]
    · simp only [hn, ↓reduceIte, zero_add]
      rw [Finset.sum_range_succ']
      have h0 : 0 * (0 - 1) / 2 + (k + 1) * 0 ≠ n := by
        simp only [zero_mul, mul_zero, Nat.zero_div, add_zero]; omega
      rw [if_neg h0, add_zero]
      by_cases hkn : k + 1 ≤ n
      · simp only [hkn, ↓reduceIte]
        rw [Finset.mul_sum]
        have hsub : n - (k + 1) + 2 ≤ n + 1 := by omega
        have hsubset :
            ∑ m ∈ Finset.range (n - (k + 1) + 2),
              (-1 : ℚ) ^ (k + 1) *
                (if m * (m - 1) / 2 + (k + 2) * m = n - (k + 1) then (-1 : ℚ) ^ (n - (k + 1)) else 0) =
            ∑ m ∈ Finset.range (n + 1),
              (-1 : ℚ) ^ (k + 1) *
                (if m * (m - 1) / 2 + (k + 2) * m = n - (k + 1) then (-1 : ℚ) ^ (n - (k + 1)) else 0) := by
          refine Finset.sum_subset (Finset.range_mono hsub) fun m _ hm => ?_
          rw [Finset.mem_range] at hm
          have hgt : n - (k + 1) < m * (m - 1) / 2 + (k + 2) * m := by
            have h1 : m ≤ (k + 2) * m := Nat.le_mul_of_pos_left m (by omega)
            omega
          simp [Nat.ne_of_gt hgt]
        rw [hsubset]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hexp : (m + 1) * (m + 1 - 1) / 2 + (k + 1) * (m + 1) =
            (k + 1) + (m * (m - 1) / 2 + (k + 2) * m) := by
          cases m with
          | zero => simp
          | succ m =>
            have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega)]
            ring
        have hiff : (m + 1) * (m + 1 - 1) / 2 + (k + 1) * (m + 1) = n ↔
            m * (m - 1) / 2 + (k + 2) * m = n - (k + 1) := by omega
        simp only [hiff]
        split_ifs
        · rw [← pow_add, Nat.add_sub_of_le hkn]
        · ring
      · simp only [hkn, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hgt : n < (m + 1) * (m + 1 - 1) / 2 + (k + 1) * (m + 1) := by
          have : k + 1 ≤ (k + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
          omega
        rw [if_neg (Nat.ne_of_gt hgt)]

private noncomputable def P (k : ℕ) : PowerSeries ℚ :=
  A k - Y * A (k + 1)

private lemma P_one : P 1 = 1 := by
  unfold P
  rw [A_rec 1]
  ring

private lemma P_zero : P 0 = 1 + (1 - Y) * A 1 := by
  unfold P
  rw [A_rec 0]
  ring

private lemma P_rec (k : ℕ) :
    P k = (1 + Y ^ k) * P (k + 1) - Y ^ (k + 2) * P (k + 2) := by
  unfold P
  have h0 := A_rec k
  have h1 := A_rec (k + 1)
  have h2 := A_rec (k + 2)
  have hy1 : Y ^ (k + 1) = Y * Y ^ k := pow_succ' Y k
  have hy2 : Y ^ (k + 2) = Y * Y ^ (k + 1) := pow_succ' Y (k + 1)
  rw [h0, h1, h2, hy2, hy1]
  ring

private lemma constantCoeff_A (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (A k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, A, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : k ≠ 0 := by omega
  simp [h1]

private lemma constantCoeff_P (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (P k) = 1 := by
  unfold P
  simp [Y, constantCoeff_A k hk]

private lemma constantCoeff_P_zero :
    PowerSeries.constantCoeff (P 0) = 2 := by
  rw [P_zero]
  simp [Y, constantCoeff_A 1 (le_refl 1)]
  norm_num

private lemma P_congr_succ (k : ℕ) (hk : 1 ≤ k) :
    ∀ m < k, PowerSeries.coeff m (P k) = PowerSeries.coeff m (P (k + 1)) := by
  intro m hm
  have hdiff : P k - P (k + 1) =
      Y ^ k * (A (k + 1) - Y * A (k + 2) - Y ^ 2 * A (k + 2) + Y ^ 3 * A (k + 3)) := by
    unfold P
    have h0 := A_rec k
    have h1 := A_rec (k + 1)
    have h2 := A_rec (k + 2)
    have hy1 : Y ^ (k + 1) = Y ^ k * Y := pow_succ Y k
    have hy2 : Y ^ (k + 2) = Y ^ k * Y ^ 2 := by rw [pow_add]
    calc A k - Y * A (k + 1) - (A (k + 1) - Y * A (k + 2))
        = (1 + Y ^ k * A (k + 1)) - Y * (1 + Y ^ (k + 1) * A (k + 2)) -
            ((1 + Y ^ (k + 1) * A (k + 2)) - Y * (1 + Y ^ (k + 2) * A (k + 3))) := by
              conv_lhs => rw [h0]
              conv_lhs =>
                arg 1; arg 2; arg 2; rw [h1]
              conv_lhs =>
                arg 2; arg 1; rw [h1]
              conv_lhs =>
                arg 2; arg 2; arg 2; rw [h2]
      _ = Y ^ k * A (k + 1) - Y * (Y ^ k * Y) * A (k + 2) - (Y ^ k * Y) * A (k + 2) +
            Y * (Y ^ k * Y ^ 2) * A (k + 3) := by rw [hy1, hy2]; ring
      _ = Y ^ k * (A (k + 1) - Y * A (k + 2) - Y ^ 2 * A (k + 2) + Y ^ 3 * A (k + 3)) := by ring
  have h0 : PowerSeries.coeff m (P k - P (k + 1)) = 0 := by
    rw [hdiff, coeff_mul_Y_pow]
    have : ¬ (k ≤ m) := by omega
    simp [this]
  rw [map_sub] at h0
  linarith

private lemma coeff_P_mul_P_inv_eq_one (k : ℕ) (hk : 1 ≤ k) :
    ∀ m < k, PowerSeries.coeff m (P k * (P (k + 1))⁻¹) = PowerSeries.coeff m 1 := by
  have h1 : ∀ m ≤ k - 1, PowerSeries.coeff m (P k) = PowerSeries.coeff m (P (k + 1)) :=
    fun m hm => P_congr_succ k hk m (by omega)
  have h2 : ∀ m ≤ k - 1, PowerSeries.coeff m (P (k + 1))⁻¹ = PowerSeries.coeff m (P (k + 1))⁻¹ :=
    fun _ _ => rfl
  intro m hm
  have hmul := mul_congr_le h1 h2 m (by omega)
  rw [PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_P (k + 1) (by omega)]; norm_num)] at hmul
  exact hmul

private lemma q_congr_P_ratio :
    ∀ d k : ℕ, ∀ m < k + d,
      PowerSeries.coeff m (q k d) = PowerSeries.coeff m (P k * (P (k + 1))⁻¹) := by
  intro d
  induction d with
  | zero =>
    intro k m hm
    have hk : 1 ≤ k := by omega
    simp only [q]
    exact (coeff_P_mul_P_inv_eq_one k hk m (by omega)).symm
  | succ d ih =>
    intro k m hm
    have hPk1 : PowerSeries.constantCoeff (P (k + 1)) ≠ 0 := by
      rw [constantCoeff_P (k + 1) (by omega)]
      norm_num
    have hPk2 : PowerSeries.constantCoeff (P (k + 2)) ≠ 0 := by
      rw [constantCoeff_P (k + 2) (by omega)]
      norm_num
    have hPrat : P k * (P (k + 1))⁻¹ =
        1 + Y ^ k - Y ^ (k + 2) * (P (k + 1) * (P (k + 2))⁻¹)⁻¹ := by
      have hinv1 : P (k + 1) * (P (k + 1))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hPk1
      have hinv2 : P (k + 2) * (P (k + 2))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hPk2
      have hinv_prod :
          (P (k + 1) * (P (k + 2))⁻¹)⁻¹ = P (k + 2) * (P (k + 1))⁻¹ := by
        have hprod : (P (k + 1) * (P (k + 2))⁻¹) * (P (k + 2) * (P (k + 1))⁻¹) = 1 := by
          calc (P (k + 1) * (P (k + 2))⁻¹) * (P (k + 2) * (P (k + 1))⁻¹)
              = (P (k + 1) * (P (k + 1))⁻¹) * (P (k + 2) * (P (k + 2))⁻¹) := by ring
            _ = 1 * 1 := by rw [hinv1, hinv2]
            _ = 1 := one_mul 1
        have hconst : PowerSeries.constantCoeff (P (k + 1) * (P (k + 2))⁻¹) ≠ 0 := by
          rw [map_mul, constantCoeff_P (k + 1) (by omega),
            PowerSeries.constantCoeff_inv, constantCoeff_P (k + 2) (by omega)]
          norm_num
        have hcancel := PowerSeries.mul_inv_cancel _ hconst
        calc (P (k + 1) * (P (k + 2))⁻¹)⁻¹
            = (P (k + 1) * (P (k + 2))⁻¹)⁻¹ * 1 := (mul_one _).symm
          _ = (P (k + 1) * (P (k + 2))⁻¹)⁻¹ *
                ((P (k + 1) * (P (k + 2))⁻¹) * (P (k + 2) * (P (k + 1))⁻¹)) := by rw [hprod]
          _ = ((P (k + 1) * (P (k + 2))⁻¹) * (P (k + 1) * (P (k + 2))⁻¹)⁻¹) *
                (P (k + 2) * (P (k + 1))⁻¹) := by ring
          _ = 1 * (P (k + 2) * (P (k + 1))⁻¹) := by rw [hcancel]
          _ = P (k + 2) * (P (k + 1))⁻¹ := one_mul _
      rw [hinv_prod, P_rec k]
      calc ((1 + Y ^ k) * P (k + 1) - Y ^ (k + 2) * P (k + 2)) * (P (k + 1))⁻¹
          = (1 + Y ^ k) * (P (k + 1) * (P (k + 1))⁻¹) -
              Y ^ (k + 2) * (P (k + 2) * (P (k + 1))⁻¹) := by ring
        _ = 1 + Y ^ k - Y ^ (k + 2) * (P (k + 2) * (P (k + 1))⁻¹) := by rw [hinv1, mul_one]
    rw [hPrat]
    change PowerSeries.coeff m (1 + Y ^ k - Y ^ (k + 2) * (q (k + 1) d)⁻¹) =
      PowerSeries.coeff m (1 + Y ^ k - Y ^ (k + 2) * (P (k + 1) * (P (k + 2))⁻¹)⁻¹)
    rw [map_sub, map_sub, coeff_mul_Y_pow, coeff_mul_Y_pow]
    congr 1
    by_cases hkm : k + 2 ≤ m
    · simp only [hkm, ↓reduceIte]
      congr 1
      have hcongr_sub : ∀ j ≤ m - (k + 2),
          PowerSeries.coeff j (q (k + 1) d) =
          PowerSeries.coeff j (P (k + 1) * (P (k + 2))⁻¹) :=
        fun j hj => ih (k + 1) j (by omega)
      have hq0 : PowerSeries.constantCoeff (q (k + 1) d) ≠ 0 := by
        have h0 := ih (k + 1) 0 (by omega)
        rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
        rw [h0, map_mul, constantCoeff_P (k + 1) (by omega),
          PowerSeries.constantCoeff_inv, constantCoeff_P (k + 2) (by omega)]
        norm_num
      exact inv_congr_le hq0 hcongr_sub (m - (k + 2)) (le_refl _)
    · simp [hkm]

private lemma q0_sub_one_congr (n : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (q 0 (n + 1) - 1) = PowerSeries.coeff m ((1 - Y) * A 1) := by
  intro m hm
  rw [map_sub, q_congr_P_ratio (n + 1) 0 m (by omega), P_one, inv_one, mul_one, P_zero]
  rw [map_add, add_sub_cancel_left]

/-! ### Part 2: Finite Jacobi Triple Product → Gauss's triangular identity -/

private noncomputable def F (N : ℕ) : Polynomial (PowerSeries ℚ) :=
  (∏ j ∈ Finset.range N, (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X)) *
  (∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j)))

private lemma F_comp_Y_X (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C (Y ^ (N - 1))) *
      (F N).comp (Polynomial.C Y * Polynomial.X) =
    Polynomial.C (Y ^ (N - 1)) *
      (1 + Polynomial.C (Y ^ (N + 1)) * Polynomial.X) * F N := by
  cases N with
  | zero =>
    omega
  | succ N =>
    simp only [Nat.add_sub_cancel, F]
    rw [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    have h1 :
        (∏ j ∈ Finset.range (N + 1),
          (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X).comp (Polynomial.C Y * Polynomial.X)) =
        ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 2)) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, ← pow_succ]
    have h2 :
        (∏ j ∈ Finset.range (N + 1),
          (Polynomial.X + Polynomial.C (Y ^ j)).comp (Polynomial.C Y * Polynomial.X)) =
        (1 + Polynomial.C Y * Polynomial.X) *
        (Polynomial.C (Y ^ N) *
          ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j))) := by
      rw [Finset.prod_range_succ']
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
        pow_zero, map_one]
      rw [mul_comm _ (Polynomial.C Y * Polynomial.X + 1)]
      have hcomm : Polynomial.C Y * Polynomial.X + 1 = 1 + Polynomial.C Y * Polynomial.X := by ring
      rw [hcomm]
      congr 1
      have hfac : ∀ j ∈ Finset.range N,
          Polynomial.C Y * Polynomial.X + Polynomial.C (Y ^ (j + 1)) =
          Polynomial.C Y * (Polynomial.X + Polynomial.C (Y ^ j)) := by
        intro j _
        rw [pow_succ', map_mul]
        ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow]
    rw [h1, h2]
    have hprod1 :
        (1 + Polynomial.C Y * Polynomial.X) *
          ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 2)) * Polynomial.X) =
        (1 + Polynomial.C (Y ^ (N + 2)) * Polynomial.X) *
          ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X) := by
      have hL :
          ∏ j ∈ Finset.range (N + 2), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X) =
          (1 + Polynomial.C Y * Polynomial.X) *
            ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 2)) * Polynomial.X) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp
      have hR :
          ∏ j ∈ Finset.range (N + 2), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X) =
          (1 + Polynomial.C (Y ^ (N + 2)) * Polynomial.X) *
            ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X) := by
        rw [Finset.prod_range_succ, mul_comm]
      rw [← hL, hR]
    have hprod2 :
        (Polynomial.X + Polynomial.C (Y ^ N)) *
          ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j)) =
        ∏ j ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (Y ^ j)) := by
      rw [Finset.prod_range_succ, mul_comm]
    calc (Polynomial.X + Polynomial.C (Y ^ N)) *
          ((∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 2)) * Polynomial.X)) *
            ((1 + Polynomial.C Y * Polynomial.X) *
              (Polynomial.C (Y ^ N) *
                ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j)))))
        = Polynomial.C (Y ^ N) *
          ((1 + Polynomial.C Y * Polynomial.X) *
            ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 2)) * Polynomial.X)) *
          ((Polynomial.X + Polynomial.C (Y ^ N)) *
            ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j))) := by ring
      _ = Polynomial.C (Y ^ N) *
          ((1 + Polynomial.C (Y ^ (N + 2)) * Polynomial.X) *
            ∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X)) *
          ∏ j ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (Y ^ j)) := by
            rw [hprod1, hprod2]
      _ = Polynomial.C (Y ^ N) * (1 + Polynomial.C (Y ^ (N + 2)) * Polynomial.X) *
          ((∏ j ∈ Finset.range (N + 1), (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X)) *
            ∏ j ∈ Finset.range (N + 1), (Polynomial.X + Polynomial.C (Y ^ j))) := by ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : Polynomial R) (a : R) (r : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff r = a ^ r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

private lemma F_coeff_rec (N r : ℕ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * N) :
    Y ^ (N - 1) * (1 - Y ^ r) * (F N).coeff r =
    Y ^ (r - 1) * (1 - Y ^ (2 * N + 1 - r)) * (F N).coeff (r - 1) := by
  have hEq := congrArg (fun p => p.coeff r) (F_comp_Y_X N hN)
  have hL' :
      ((Polynomial.X + Polynomial.C (Y ^ (N - 1))) *
        (F N).comp (Polynomial.C Y * Polynomial.X)).coeff r =
      Y ^ (r - 1) * (F N).coeff (r - 1) + Y ^ (N - 1) * (Y ^ r * (F N).coeff r) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X]
    simp
  have hR' :
      (Polynomial.C (Y ^ (N - 1)) *
        (1 + Polynomial.C (Y ^ (N + 1)) * Polynomial.X) * F N).coeff r =
      Y ^ (N - 1) * (F N).coeff r + Y ^ (2 * N) * (F N).coeff (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hmul : Polynomial.C (Y ^ (N - 1)) * (1 + Polynomial.C (Y ^ (N + 1)) * Polynomial.X) * F N =
        Polynomial.C (Y ^ (N - 1)) * F N +
        Polynomial.C (Y ^ (2 * N)) * (Polynomial.X * F N) := by
      have hexp : Y ^ (N - 1) * Y ^ (N + 1) = Y ^ (2 * N) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hexp, map_mul]
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
    simp
  rw [hL', hR'] at hEq
  have hpow : Y ^ (2 * N) = Y ^ (r - 1) * Y ^ (2 * N + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hEq
  linear_combination -hEq

private lemma F_coeff_zero (N : ℕ) : (F N).coeff 0 = Y ^ (N * (N - 1) / 2) := by
  unfold F
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, zero_add,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

private def triExp (N r : ℕ) : ℕ :=
  if N ≤ r then (r - N) * (r - N + 1) / 2 else (N - r) * (N - r - 1) / 2

private lemma triExp_step (N r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    triExp N r + (N - 1) = triExp N (r - 1) + (r - 1) := by
  unfold triExp
  split_ifs with h1 h2 h2
  · have hsub : r - N = (r - 1 - N) + 1 := by omega
    set k := r - 1 - N
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hsub, show k + 1 + 1 = k + 2 by omega, hmul, Nat.add_mul_div_left _ _ (by omega)]
    omega
  · have hrN : r = N := by omega
    subst hrN
    rw [show r - (r - 1) = 1 by omega]
    simp
  · omega
  · have hsub : N - (r - 1) = (N - r) + 1 := by omega
    set k := N - r
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      have aux : ∀ t : ℕ, (t + 1) * t = t * (t - 1) + 2 * t := fun t => by
        cases t with
        | zero => simp
        | succ t => rw [Nat.add_sub_cancel]; ring
      exact aux k
    rw [hsub, Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by omega)]
    omega

private lemma Y_pow_mul_cancel {k : ℕ} {f g : PowerSeries ℚ}
    (h : Y ^ k * f = Y ^ k * g) : f = g := by
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + k)) h
  rw [coeff_mul_Y_pow, coeff_mul_Y_pow] at h1
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h1
  have hne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact mul_left_cancel₀ hne h1

private noncomputable def qFac (m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range m, (1 - Y ^ (j + 1))

private lemma qFac_succ (m : ℕ) : qFac (m + 1) = qFac m * (1 - Y ^ (m + 1)) := by
  unfold qFac
  rw [Finset.prod_range_succ]

private lemma F_coeff_closed (N : ℕ) (hN : 1 ≤ N) :
    ∀ r ≤ 2 * N,
      qFac r * qFac (2 * N - r) * (F N).coeff r =
      Y ^ (triExp N r) * qFac (2 * N) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [qFac, Finset.range_zero, Finset.prod_empty, one_mul, Nat.sub_zero]
    rw [F_coeff_zero]
    have h0 : triExp N 0 = N * (N - 1) / 2 := by
      unfold triExp
      have : ¬ (N ≤ 0) := by omega
      simp [this]
    rw [h0]
    ring
  | succ r ih =>
    intro hr
    have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hrec := F_coeff_rec N (r + 1) hN hr1 hr
    simp only [Nat.add_sub_cancel] at hrec
    have hsub_eq : 2 * N - r = (2 * N - (r + 1)) + 1 := by omega
    have h2N : 2 * N + 1 - (r + 1) = 2 * N - r := by omega
    rw [h2N] at hrec
    have hih := ih (by omega)
    have hmul :
        Y ^ (N - 1) * (qFac (r + 1) * qFac (2 * N - (r + 1)) * (F N).coeff (r + 1)) =
        Y ^ (N - 1) * (Y ^ (triExp N (r + 1)) * qFac (2 * N)) := by
      have hL :
          Y ^ (N - 1) * (qFac (r + 1) * qFac (2 * N - (r + 1)) * (F N).coeff (r + 1)) =
          qFac r * qFac (2 * N - (r + 1)) *
            (Y ^ (N - 1) * (1 - Y ^ (r + 1)) * (F N).coeff (r + 1)) := by
        rw [qFac_succ]; ring
      rw [hL, hrec]
      have hM :
          qFac r * qFac (2 * N - (r + 1)) *
            (Y ^ r * (1 - Y ^ (2 * N - r)) * (F N).coeff r) =
          Y ^ r * (qFac r * qFac (2 * N - r) * (F N).coeff r) := by
        conv_rhs => rw [hsub_eq, qFac_succ]
        rw [show (2 * N - (r + 1)) + 1 = 2 * N - r by omega]
        ring
      rw [hM, hih]
      have hexp := triExp_step N (r + 1) hN hr1
      simp only [Nat.add_sub_cancel] at hexp
      calc Y ^ r * (Y ^ triExp N r * qFac (2 * N))
          = Y ^ (triExp N r + r) * qFac (2 * N) := by rw [pow_add]; ring
        _ = Y ^ (triExp N (r + 1) + (N - 1)) * qFac (2 * N) := by rw [← hexp]
        _ = Y ^ (N - 1) * (Y ^ triExp N (r + 1) * qFac (2 * N)) := by rw [pow_add]; ring
    exact Y_pow_mul_cancel hmul

private lemma F_natDegree_le (N : ℕ) : (F N).natDegree ≤ 2 * N := by
  unfold F
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (∏ j ∈ Finset.range N, (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X)).natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ Finset.range N, (1 + Polynomial.C (Y ^ (j + 1)) * Polynomial.X).natDegree
        ≤ ∑ _j ∈ Finset.range N, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = N := by simp
  have h2 : (∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j))).natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (Y ^ j)).natDegree
        ≤ ∑ _j ∈ Finset.range N, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
      _ = N := by simp
  omega

private lemma F_eval_one (N : ℕ) :
    (F N).eval 1 =
      (∏ j ∈ Finset.range N, (1 + Y ^ (j + 1))) *
      (∏ j ∈ Finset.range N, (1 + Y ^ j)) := by
  unfold F
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp

private lemma qFac_congr {M a b : ℕ} (ha : M ≤ a) (hb : M ≤ b) :
    ∀ m ≤ M, PowerSeries.coeff m (qFac a) = PowerSeries.coeff m (qFac b) := by
  have haux : ∀ k ≥ M, ∀ m ≤ M, PowerSeries.coeff m (qFac k) = PowerSeries.coeff m (qFac M) := by
    intro k hk
    have hsplit : qFac k = qFac M * ∏ j ∈ Finset.Ico M k, (1 - Y ^ (j + 1)) := by
      unfold qFac
      rw [← Finset.prod_range_mul_prod_Ico _ hk]
    rw [hsplit]
    intro m hm
    have htail : ∀ t ≤ M, PowerSeries.coeff t (∏ j ∈ Finset.Ico M k, (1 - Y ^ (j + 1))) =
        PowerSeries.coeff t 1 :=
      coeff_prod_one_sub_Y_pow_eq (fun j => j + 1) (Finset.Ico M k)
        (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
    have := mul_congr_le (f₁ := qFac M) (f₂ := qFac M) (fun _ _ => rfl) htail m hm
    simpa using this
  intro m hm
  rw [haux a ha m hm, haux b hb m hm]

private lemma constantCoeff_qFac (k : ℕ) : PowerSeries.constantCoeff (qFac k) = 1 := by
  unfold qFac
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [Y]

private lemma gauss_identity_mod (M : ℕ) :
    ∀ m ≤ M,
      PowerSeries.coeff m (A 1 * ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) =
      PowerSeries.coeff m (∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) := by
  set N := 2 * M + 2
  have hN : 1 ≤ N := by omega
  -- Step 1: F(N).eval 1 * qFac M ≡ 2 * A 1 (mod Y^(M+1))
  have hF_sum : (F N).eval 1 = ∑ r ∈ Finset.range (2 * N + 1), (F N).coeff r := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (F_natDegree_le N) (Nat.lt_succ_self _))]
    simp
  have hterm : ∀ r ∈ Finset.range (2 * N + 1), ∀ m ≤ M,
      PowerSeries.coeff m (qFac M * (F N).coeff r) =
      PowerSeries.coeff m (Y ^ (triExp N r)) := by
    intro r hr m hm
    rw [Finset.mem_range] at hr
    by_cases hbig : M < triExp N r
    · -- Both sides have coeff m = 0!
      have hclosed := F_coeff_closed N hN r (by omega)
      -- Wait: qFac r * qFac (2N - r) is a unit, so F(N).coeff r = Y^(triExp N r) * unit
      have hunit_q : ∀ k, PowerSeries.constantCoeff (qFac k) ≠ 0 := by
        intro k; rw [constantCoeff_qFac]; norm_num
      have hmul_inv : (F N).coeff r =
          Y ^ (triExp N r) * (qFac (2 * N) * (qFac r)⁻¹ * (qFac (2 * N - r))⁻¹) := by
        have hi1 := PowerSeries.mul_inv_cancel (qFac r) (hunit_q r)
        have hi2 := PowerSeries.mul_inv_cancel (qFac (2 * N - r)) (hunit_q (2 * N - r))
        calc (F N).coeff r
            = 1 * 1 * (F N).coeff r := by ring
          _ = (qFac r * (qFac r)⁻¹) * (qFac (2 * N - r) * (qFac (2 * N - r))⁻¹) *
                (F N).coeff r := by rw [hi1, hi2]
          _ = (qFac r * qFac (2 * N - r) * (F N).coeff r) *
                ((qFac r)⁻¹ * (qFac (2 * N - r))⁻¹) := by ring
          _ = (Y ^ (triExp N r) * qFac (2 * N)) *
                ((qFac r)⁻¹ * (qFac (2 * N - r))⁻¹) := by rw [hclosed]
          _ = Y ^ (triExp N r) * (qFac (2 * N) * (qFac r)⁻¹ * (qFac (2 * N - r))⁻¹) := by ring
      rw [hmul_inv, ← mul_assoc, mul_comm (qFac M) (Y ^ triExp N r), mul_assoc]
      rw [coeff_mul_Y_pow, coeff_Y_pow]
      have h1 : ¬ (triExp N r ≤ m) := by omega
      have h2 : m ≠ triExp N r := by omega
      simp [h1, h2]
    · -- triExp N r ≤ M implies M ≤ r and M ≤ 2*N - r!
      have hM_le_r : M ≤ r := by
        by_contra hlt
        unfold triExp at hbig
        have hnot : ¬ (N ≤ r) := by omega
        simp only [hnot, ↓reduceIte] at hbig
        have hd : M + 2 ≤ N - r := by omega
        have htri : (M + 2) * (M + 1) ≤ (N - r) * (N - r - 1) := by
          exact Nat.mul_le_mul hd (by omega)
        have : M < (M + 2) * (M + 1) / 2 := by
          have : 2 * M + 2 ≤ (M + 2) * (M + 1) := by nlinarith
          omega
        omega
      have hM_le_sub : M ≤ 2 * N - r := by
        by_contra hlt
        unfold triExp at hbig
        have hle : N ≤ r := by omega
        simp only [hle, ↓reduceIte] at hbig
        have hd : M + 2 ≤ r - N := by omega
        have htri : (M + 2) * (M + 3) ≤ (r - N) * (r - N + 1) :=
          Nat.mul_le_mul hd (by omega)
        have : M < (M + 2) * (M + 3) / 2 := by
          have : 2 * M + 2 ≤ (M + 2) * (M + 3) := by nlinarith
          omega
        omega
      have hclosed := F_coeff_closed N hN r (by omega)
      have hq1 : ∀ t ≤ M, PowerSeries.coeff t (qFac r) = PowerSeries.coeff t (qFac M) :=
        qFac_congr hM_le_r (le_refl M)
      have hq2 : ∀ t ≤ M, PowerSeries.coeff t (qFac (2 * N - r)) = PowerSeries.coeff t (qFac M) :=
        qFac_congr hM_le_sub (le_refl M)
      have hq3 : ∀ t ≤ M, PowerSeries.coeff t (qFac (2 * N)) = PowerSeries.coeff t (qFac M) :=
        qFac_congr (by omega) (le_refl M)
      have hprod_eq : ∀ t ≤ M,
          PowerSeries.coeff t (qFac M * (qFac M * (F N).coeff r)) =
          PowerSeries.coeff t (qFac M * Y ^ triExp N r) := by
        intro t ht
        have hL2 := mul_congr_le (g₁ := (F N).coeff r) (g₂ := (F N).coeff r)
          (fun k hk => (mul_congr_le hq1 hq2 k hk).symm) (fun _ _ => rfl) t ht
        have hR := mul_congr_le (f₁ := Y ^ triExp N r) (f₂ := Y ^ triExp N r)
          (fun _ _ => rfl) hq3 t ht
        calc PowerSeries.coeff t (qFac M * (qFac M * (F N).coeff r))
            = PowerSeries.coeff t ((qFac M * qFac M) * (F N).coeff r) := by rw [mul_assoc]
          _ = PowerSeries.coeff t ((qFac r * qFac (2 * N - r)) * (F N).coeff r) := hL2
          _ = PowerSeries.coeff t (Y ^ triExp N r * qFac (2 * N)) := by rw [hclosed]
          _ = PowerSeries.coeff t (Y ^ triExp N r * qFac M) := hR
          _ = PowerSeries.coeff t (qFac M * Y ^ triExp N r) := by rw [mul_comm]
      have hinv := PowerSeries.mul_inv_cancel (qFac M) (by rw [constantCoeff_qFac]; norm_num)
      have hcancel := mul_congr_le (f₁ := (qFac M)⁻¹) (f₂ := (qFac M)⁻¹)
        (fun _ _ => rfl) hprod_eq m hm
      have hL_simp : (qFac M)⁻¹ * (qFac M * (qFac M * (F N).coeff r)) = qFac M * (F N).coeff r := by
        calc (qFac M)⁻¹ * (qFac M * (qFac M * (F N).coeff r))
            = (qFac M * (qFac M)⁻¹) * (qFac M * (F N).coeff r) := by ring
          _ = qFac M * (F N).coeff r := by rw [hinv, one_mul]
      have hR_simp : (qFac M)⁻¹ * (qFac M * Y ^ triExp N r) = Y ^ triExp N r := by
        calc (qFac M)⁻¹ * (qFac M * Y ^ triExp N r)
            = (qFac M * (qFac M)⁻¹) * Y ^ triExp N r := by ring
          _ = Y ^ triExp N r := by rw [hinv, one_mul]
      rw [hL_simp, hR_simp] at hcancel
      exact hcancel
  -- Step 2: ∑_{r=0}^{2N} coeff m (Y^(triExp N r)) = 2 * coeff m (A 1) for m ≤ M
  have hsum_tri : ∀ m ≤ M,
      PowerSeries.coeff m (qFac M * (F N).eval 1) =
      PowerSeries.coeff m (2 * A 1) := by
    intro m hm
    rw [hF_sum, Finset.mul_sum, map_sum]
    have hstep1 :
        ∑ r ∈ Finset.range (2 * N + 1), PowerSeries.coeff m (qFac M * (F N).coeff r) =
        ∑ r ∈ Finset.range (2 * N + 1), PowerSeries.coeff m (Y ^ triExp N r) :=
      Finset.sum_congr rfl fun r hr => hterm r hr m hm
    rw [hstep1]
    -- Split range (2N+1) into [0..N-1], [N..2N-1], and 2N
    have h2N1 : 2 * N + 1 = (N + N) + 1 := by omega
    rw [h2N1, Finset.sum_range_succ, Finset.sum_range_add]
    have hlast : PowerSeries.coeff m (Y ^ triExp N (N + N)) = 0 := by
      rw [coeff_Y_pow]
      have hgt : M < triExp N (N + N) := by
        unfold triExp
        simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
        have : 2 * M + 2 ≤ N * (N + 1) := by dsimp [N]; nlinarith
        omega
      have : m ≠ triExp N (N + N) := by omega
      simp [this]
    rw [hlast, add_zero]
    have hleft :
        ∑ i ∈ Finset.range N, PowerSeries.coeff m (Y ^ triExp N i) =
        ∑ k ∈ Finset.range N, PowerSeries.coeff m (Y ^ (k * (k + 1) / 2)) := by
      rw [← Finset.sum_range_reflect (fun k => PowerSeries.coeff m (Y ^ (k * (k + 1) / 2))) N]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hexp : triExp N i = (N - 1 - i) * (N - 1 - i + 1) / 2 := by
        unfold triExp
        have hnot : ¬ (N ≤ i) := by omega
        simp only [hnot, ↓reduceIte]
        have h1 : N - 1 - i + 1 = N - i := by omega
        have h2 : N - i - 1 = N - 1 - i := by omega
        rw [h1, h2, mul_comm]
      rw [hexp]
    have hright :
        ∑ k ∈ Finset.range N, PowerSeries.coeff m (Y ^ triExp N (N + k)) =
        ∑ k ∈ Finset.range N, PowerSeries.coeff m (Y ^ (k * (k + 1) / 2)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : triExp N (N + k) = k * (k + 1) / 2 := by
        unfold triExp; simp
      rw [hexp]
    rw [hleft, hright, ← two_mul]
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul]
    congr 1
    rw [A, PowerSeries.coeff_mk]
    have hleN : m + 2 ≤ N := by omega
    have hterm_eq : ∀ k : ℕ,
        PowerSeries.coeff m (Y ^ (k * (k + 1) / 2)) =
        if k * (k - 1) / 2 + 1 * k = m then (-1 : ℚ) ^ m else 0 := by
      intro k
      rw [coeff_Y_pow]
      have hexp : k * (k - 1) / 2 + 1 * k = k * (k + 1) / 2 := by
        cases k with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel]
          have h1 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by omega)]
          ring
      by_cases h : m = k * (k + 1) / 2
      · rw [if_pos h, if_pos (by omega), h]
      · rw [if_neg h, if_neg (by omega)]
    simp_rw [hterm_eq]
    symm
    refine Finset.sum_subset (Finset.range_mono hleN) fun k hk hnot => ?_
    rw [Finset.mem_range] at hk hnot
    have hge : m + 2 ≤ k := by omega
    have hbig : m < k * (k - 1) / 2 + 1 * k := by omega
    rw [if_neg (by omega)]
  -- Step 3: Simplify qFac M * (F N).eval 1 ≡ 2 * ∏_{j<M} (1 - Y^(2j+2)) * (1 + Y^(j+1))
  have hF_eval_mod : ∀ m ≤ M,
      PowerSeries.coeff m ((F N).eval 1) =
      PowerSeries.coeff m (2 * (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
        (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1)))) := by
    intro m hm
    rw [F_eval_one]
    have hsplit1 :
        ∏ j ∈ Finset.range N, (1 + Y ^ (j + 1)) =
        (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
          ∏ j ∈ Finset.Ico M N, (1 + Y ^ (j + 1)) := by
      rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ N)]
    have hsplit2 :
        ∏ j ∈ Finset.range N, (1 + Y ^ j) =
        2 * ((∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
          ∏ j ∈ Finset.Ico M (N - 1), (1 + Y ^ (j + 1))) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.prod_range_succ']
      rw [pow_zero, show (1 : PowerSeries ℚ) + 1 = 2 by norm_num, mul_comm _ (2 : PowerSeries ℚ)]
      congr 1
      rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ N - 1)]
    rw [hsplit1, hsplit2]
    have ht1 : ∀ t ≤ M,
        PowerSeries.coeff t (∏ j ∈ Finset.Ico M N, (1 + Y ^ (j + 1))) =
        PowerSeries.coeff t 1 :=
      coeff_prod_one_add_Y_pow_eq (fun j => j + 1) (Finset.Ico M N)
        (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
    have ht2 : ∀ t ≤ M,
        PowerSeries.coeff t (∏ j ∈ Finset.Ico M (N - 1), (1 + Y ^ (j + 1))) =
        PowerSeries.coeff t 1 :=
      coeff_prod_one_add_Y_pow_eq (fun j => j + 1) (Finset.Ico M (N - 1))
        (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
    set P := ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))
    have hp1 : ∀ t ≤ M,
        PowerSeries.coeff t (P * ∏ j ∈ Finset.Ico M N, (1 + Y ^ (j + 1))) =
        PowerSeries.coeff t P := by
      intro t ht
      simpa using mul_congr_le (f₁ := P) (f₂ := P) (fun _ _ => rfl) ht1 t ht
    have hp2 : ∀ t ≤ M,
        PowerSeries.coeff t (2 * (P * ∏ j ∈ Finset.Ico M (N - 1), (1 + Y ^ (j + 1)))) =
        PowerSeries.coeff t (2 * P) := by
      intro t ht
      refine mul_congr_le (f₁ := 2) (f₂ := 2) (fun _ _ => rfl) (fun k hk => ?_) t ht
      simpa using mul_congr_le (f₁ := P) (f₂ := P) (fun _ _ => rfl) ht2 k hk
    have hres := mul_congr_le hp1 hp2 m hm
    rw [hres]
    congr 1
    ring
  -- Step 4: Euler odd-distinct finite congruence:
  -- (∏_{j<M} (1 + Y^(j+1))) * (∏_{j<M+1} (1 - Y^(2j+1))) ≡ 1 (mod Y^(M+1))
  have heuler : ∀ m ≤ M,
      PowerSeries.coeff m ((∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
        (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))) =
      PowerSeries.coeff m 1 := by
    have hq2M : qFac (2 * M + 2) =
        (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 2))) := by
      have hgen : ∀ n : ℕ, qFac (2 * n + 2) =
          (∏ j ∈ Finset.range (n + 1), (1 - Y ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range (n + 1), (1 - Y ^ (2 * j + 2))) := by
        intro n
        unfold qFac
        induction n with
        | zero =>
          simp [Finset.prod_range_succ]
        | succ k ih =>
          have hL : ∏ j ∈ Finset.range (2 * (k + 1) + 2), (1 - Y ^ (j + 1)) =
              (∏ j ∈ Finset.range (2 * k + 2), (1 - Y ^ (j + 1))) *
              (1 - Y ^ (2 * k + 3)) * (1 - Y ^ (2 * k + 4)) := by
            rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
              Finset.prod_range_succ, Finset.prod_range_succ]
          have hR1 : ∏ j ∈ Finset.range (k + 1 + 1), (1 - Y ^ (2 * j + 1)) =
              (∏ j ∈ Finset.range (k + 1), (1 - Y ^ (2 * j + 1))) * (1 - Y ^ (2 * k + 3)) := by
            rw [Finset.prod_range_succ]; rfl
          have hR2 : ∏ j ∈ Finset.range (k + 1 + 1), (1 - Y ^ (2 * j + 2)) =
              (∏ j ∈ Finset.range (k + 1), (1 - Y ^ (2 * j + 2))) * (1 - Y ^ (2 * k + 4)) := by
            rw [Finset.prod_range_succ]; rfl
          rw [hL, ih, hR1, hR2]
          ring
      exact hgen M
    have hsq :
        qFac (M + 1) * (∏ j ∈ Finset.range (M + 1), (1 + Y ^ (j + 1))) =
        ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 2)) := by
      unfold qFac
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show 2 * j + 2 = (j + 1) + (j + 1) by omega, pow_add]
      ring
    -- So qFac (M+1) * (∏_{j<M+1} (1+Y^(j+1))) * (∏_{j<M+1} (1-Y^(2j+1))) = qFac (2M+2)
    have hprod_id :
        qFac (M + 1) * ((∏ j ∈ Finset.range (M + 1), (1 + Y ^ (j + 1))) *
          (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))) =
        qFac (2 * M + 2) := by
      rw [← mul_assoc, hsq, hq2M, mul_comm]
    -- Reduce M+1 to M on the + product and qFac
    have hred1 : ∀ t ≤ M,
        PowerSeries.coeff t (∏ j ∈ Finset.range (M + 1), (1 + Y ^ (j + 1))) =
        PowerSeries.coeff t (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) := by
      intro t ht
      rw [Finset.prod_range_succ]
      have hlast : ∀ k ≤ M, PowerSeries.coeff k (1 + Y ^ (M + 1)) = PowerSeries.coeff k 1 := by
        intro k hk
        rw [map_add, coeff_Y_pow]
        have : k ≠ M + 1 := by omega
        simp [this]
      simpa using mul_congr_le (f₁ := ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1)))
        (f₂ := ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) (fun _ _ => rfl) hlast t ht
    have hmul_eq : ∀ t ≤ M,
        PowerSeries.coeff t (qFac (M + 1) *
          ((∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
            (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))))) =
        PowerSeries.coeff t (qFac (M + 1) * 1) := by
      intro t ht
      set Qodd := ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))
      have h1 := mul_congr_le (f₁ := qFac (M + 1)) (f₂ := qFac (M + 1)) (fun _ _ => rfl)
        (fun k hk => mul_congr_le (g₁ := Qodd) (g₂ := Qodd)
          (fun u hu => (hred1 u hu).symm) (fun _ _ => rfl) k hk) t ht
      rw [h1, hprod_id, mul_one]
      exact qFac_congr (by omega) (by omega) t ht
    have hinv := PowerSeries.mul_inv_cancel (qFac (M + 1))
      (by rw [constantCoeff_qFac]; norm_num)
    intro m hm
    have hcancel := mul_congr_le (f₁ := (qFac (M + 1))⁻¹) (f₂ := (qFac (M + 1))⁻¹)
      (fun _ _ => rfl) hmul_eq m hm
    set P := (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
      (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))
    have hL : (qFac (M + 1))⁻¹ * (qFac (M + 1) * P) = P := by
      calc (qFac (M + 1))⁻¹ * (qFac (M + 1) * P)
          = (qFac (M + 1) * (qFac (M + 1))⁻¹) * P := by ring
        _ = P := by rw [hinv, one_mul]
    have hR : (qFac (M + 1))⁻¹ * (qFac (M + 1) * 1) = 1 := by
      calc (qFac (M + 1))⁻¹ * (qFac (M + 1) * 1)
          = (qFac (M + 1) * (qFac (M + 1))⁻¹) * 1 := by ring
        _ = 1 := by rw [hinv, one_mul]
    rw [hL, hR] at hcancel
    exact hcancel
  -- Step 5: Combine everything!
  have hsqM :
      qFac M * (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) =
      ∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2)) := by
    unfold qFac
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show 2 * j + 2 = (j + 1) + (j + 1) by omega, pow_add]
    ring
  -- From hsum_tri and hF_eval_mod:
  -- 2 * A 1 ≡ 2 * (∏ (1 - Y^(2j+2))) * (∏ (1 + Y^(j+1)))
  have h2A : ∀ t ≤ M,
      PowerSeries.coeff t (2 * A 1) =
      PowerSeries.coeff t (2 * ((∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
        (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))))) := by
    intro t ht
    rw [← hsum_tri t ht]
    have h1 := mul_congr_le (f₁ := qFac M) (f₂ := qFac M) (fun _ _ => rfl) hF_eval_mod t ht
    rw [h1]
    congr 1
    calc qFac M * (2 * (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
            (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))))
        = 2 * ((qFac M * ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) *
            ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) := by ring
      _ = 2 * ((∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
            ∏ j ∈ Finset.range M, (1 + Y ^ (j + 1))) := by rw [hsqM]
  have hA : ∀ t ≤ M,
      PowerSeries.coeff t (A 1) =
      PowerSeries.coeff t ((∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
        (∏ j ∈ Finset.range M, (1 + Y ^ (j + 1)))) := by
    intro t ht
    have h := h2A t ht
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 by rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h
    linarith
  intro m hm
  set Qodd := ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))
  set Qeven := ∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))
  have hmul := mul_congr_le (g₁ := Qodd) (g₂ := Qodd) hA (fun _ _ => rfl) m hm
  rw [hmul, mul_assoc]
  have hfin := mul_congr_le (f₁ := Qeven) (f₂ := Qeven) (fun _ _ => rfl) heuler m hm
  simpa using hfin

/-! ### Part 3: Connect `ways` to the product generating function -/

private noncomputable def W (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (ways k n : ℚ)

private lemma W_zero : W 0 = 1 := by
  ext n
  rw [W, PowerSeries.coeff_mk, PowerSeries.coeff_one, ways]
  split_ifs <;> simp

private lemma W_one : W 1 = 1 := by
  ext n
  rw [W, PowerSeries.coeff_mk, PowerSeries.coeff_one, ways, ways]
  simp

private lemma W_succ_even (k : ℕ) (hk : 2 ≤ k + 1) (heven : (k + 1) % 2 = 0) :
    W (k + 1) * (1 - PowerSeries.X ^ (k + 1)) = W k := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [W, PowerSeries.coeff_mk]
  have hne1 : k + 1 ≠ 1 := by omega
  have hways : ∀ m, (ways (k + 1) m : ℚ) =
      ∑ j ∈ Finset.range (m / (k + 1) + 1), (ways k (m - j * (k + 1)) : ℚ) := by
    intro m
    rw [ways]
    simp only [hne1, ↓reduceIte, heven, Nat.cast_sum]
  rw [hways n]
  by_cases hkn : k + 1 ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [hways (n - (k + 1))]
    have hdiv : n / (k + 1) = (n - (k + 1)) / (k + 1) + 1 := by
      have hpos : 0 < k + 1 := Nat.succ_pos k
      rw [Nat.div_eq_sub_div hpos hkn]
    rw [hdiv, Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero]
    have hshift :
        ∑ j ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (j + 1) * (k + 1)) : ℚ) =
        ∑ j ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (k + 1) - j * (k + 1)) : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      rw [add_mul, one_mul, Nat.sub_sub, add_comm]
    rw [hshift]
    ring
  · simp only [hkn, ↓reduceIte, sub_zero]
    have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private lemma W_succ_odd (k : ℕ) (hk : 2 ≤ k + 1) (hodd : (k + 1) % 2 ≠ 0) :
    W (k + 1) = W k * (1 + PowerSeries.X ^ (k + 1)) := by
  ext n
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow']
  simp only [W, PowerSeries.coeff_mk]
  have hne1 : k + 1 ≠ 1 := by omega
  rw [ways]
  simp only [hne1, ↓reduceIte, hodd, Nat.cast_add]
  split_ifs <;> simp

private lemma W_prod_identity (M : ℕ) :
    W (2 * M + 1) * (1 - Y) * (∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) =
    ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)) := by
  induction M with
  | zero =>
    simp [W_one]
  | succ M ih =>
    have h2M2 : W (2 * M + 2) * (1 - PowerSeries.X ^ (2 * M + 2)) = W (2 * M + 1) :=
      W_succ_even (2 * M + 1) (by omega) (by omega)
    have h2M3 : W (2 * M + 3) = W (2 * M + 2) * (1 + PowerSeries.X ^ (2 * M + 3)) :=
      W_succ_odd (2 * M + 2) (by omega) (by omega)
    have hYeven : 1 - Y ^ (2 * M + 2) = 1 - PowerSeries.X ^ (2 * M + 2) := by
      rw [Y_pow, show (-1 : ℚ) ^ (2 * M + 2) = 1 by
        rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]; norm_num]
      simp
    have hYodd : 1 - Y ^ (2 * (M + 1) + 1) = 1 + PowerSeries.X ^ (2 * M + 3) := by
      rw [Y_pow, show 2 * (M + 1) + 1 = 2 * M + 3 by omega,
        show (-1 : ℚ) ^ (2 * M + 3) = -1 by
          rw [show 2 * M + 3 = 2 * (M + 1) + 1 by omega, pow_succ, pow_mul]; norm_num]
      simp [sub_eq_add_neg]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    rw [hYodd, show 2 * (M + 1) + 1 = 2 * M + 3 by omega, h2M3, hYeven]
    calc W (2 * M + 2) * (1 + PowerSeries.X ^ (2 * M + 3)) * (1 - Y) *
          ((∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
            (1 - PowerSeries.X ^ (2 * M + 2)))
        = (W (2 * M + 2) * (1 - PowerSeries.X ^ (2 * M + 2))) * (1 - Y) *
          (∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
          (1 + PowerSeries.X ^ (2 * M + 3)) := by ring
      _ = W (2 * M + 1) * (1 - Y) * (∏ j ∈ Finset.range M, (1 - Y ^ (2 * j + 2))) *
          (1 + PowerSeries.X ^ (2 * M + 3)) := by rw [h2M2]

private lemma ways_stable (n : ℕ) : ∀ k, n ≤ k → ways k n = ways n n := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hgt : n < n + d + 1 := by omega
    rw [ways]
    split_ifs with h1 h2 h3
    · exact ih (by omega)
    · have hdiv : n / (n + d + 1) = 0 := Nat.div_eq_of_lt hgt
      simp [hdiv, ih (by omega)]
    · omega
    · simp [ih (by omega)]

private lemma main_proof : ∀ n : ℕ, (a n : ℚ) =
    PowerSeries.coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  intro n
  set M := n
  have hodd_const : PowerSeries.constantCoeff
      (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [Y]
  have hodd_inv := PowerSeries.mul_inv_cancel
    (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) (by rw [hodd_const]; norm_num)
  -- Show W (2M+1) * ((1 - Y) * A 1) ≡ 1 (mod X^(M+1))
  have hWA : ∀ m ≤ M,
      PowerSeries.coeff m (W (2 * M + 1) * ((1 - Y) * A 1)) =
      PowerSeries.coeff m 1 := by
    have h1 : ∀ t ≤ M,
        PowerSeries.coeff t
          ((W (2 * M + 1) * ((1 - Y) * A 1)) *
            ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) =
        PowerSeries.coeff t
          (1 * ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) := by
      intro t ht
      rw [show (W (2 * M + 1) * ((1 - Y) * A 1)) *
            ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)) =
          (W (2 * M + 1) * (1 - Y)) *
            (A 1 * ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) by ring]
      rw [mul_congr_le (fun _ _ => rfl) (gauss_identity_mod M) t ht, W_prod_identity M, one_mul]
    intro m hm
    set Qinv := (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))⁻¹
    have hcancel := mul_congr_le (g₁ := Qinv) (g₂ := Qinv) h1 (fun _ _ => rfl) m hm
    have hL : ((W (2 * M + 1) * ((1 - Y) * A 1)) *
          ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))⁻¹ =
        W (2 * M + 1) * ((1 - Y) * A 1) := by
      rw [mul_assoc, hodd_inv, mul_one]
    have hR : (1 * ∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range (M + 1), (1 - Y ^ (2 * j + 1)))⁻¹ = 1 := by
      rw [mul_assoc, hodd_inv, mul_one]
    rw [hL, hR] at hcancel
    exact hcancel
  -- Replace (1 - Y) * A 1 by (q 0 (n+1) - 1)
  have hWq : ∀ m ≤ M,
      PowerSeries.coeff m (W (2 * M + 1) * (q 0 (n + 1) - 1)) =
      PowerSeries.coeff m 1 := by
    intro m hm
    rw [mul_congr_le (f₁ := W (2 * M + 1)) (f₂ := W (2 * M + 1))
      (fun _ _ => rfl) (q0_sub_one_congr n) m hm]
    exact hWA m hm
  have hq_const : PowerSeries.constantCoeff (q 0 (n + 1) - 1) = 1 := by
    have h0 := q0_sub_one_congr n 0 (Nat.zero_le n)
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    rw [h0, map_mul, map_sub, map_one, constantCoeff_A 1 (le_refl 1)]
    simp [Y]
  have hq_inv := PowerSeries.mul_inv_cancel (q 0 (n + 1) - 1) (by rw [hq_const]; norm_num)
  have hfinal := mul_congr_le (g₁ := (q 0 (n + 1) - 1)⁻¹) (g₂ := (q 0 (n + 1) - 1)⁻¹)
    hWq (fun _ _ => rfl) n (le_refl n)
  rw [mul_assoc, hq_inv, mul_one, one_mul] at hfinal
  have hWn : PowerSeries.coeff n (W (2 * n + 1)) = (a n : ℚ) := by
    rw [W, PowerSeries.coeff_mk, ways_stable n (2 * n + 1) (by omega), a]
  rw [← hWn]
  exact hfinal

end OMA.S_oeis_a059777

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main :=
  OMA.S_oeis_a059777.main_proof
