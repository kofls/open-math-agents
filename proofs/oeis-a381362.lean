import OMAStatements.S_oeis_a381362

namespace OMA.P_oeis_a381362

open PowerSeries

private lemma dvd_coeff_mul_of_dvd {M : ℤ} {P Q : PowerSeries ℤ}
    (hP : ∀ k : ℕ, M ∣ coeff k P) (r : ℕ) : M ∣ coeff r (P * Q) := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_of_dvd_left (hP x.1) _

private lemma main_proof :
    ∀ (A : PowerSeries ℤ),
      PowerSeries.constantCoeff A = 1 →
      (∀ r : ℕ,
        PowerSeries.coeff r ((1 + PowerSeries.X) * (A + 1)) =
          (if r = 0 then 2 else 0) +
          2 * ∑ n ∈ Finset.Icc 1 r,
            PowerSeries.coeff r
              ((1 + PowerSeries.X) * (A + 1) *
                (PowerSeries.X ^ n * A ^ n * (A ^ n + PowerSeries.X) ^ (2 * n - 1) *
                    (A + PowerSeries.X ^ n) ^ (2 * n - 1) +
                  PowerSeries.X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                    (Ring.inverse (1 + PowerSeries.X * A ^ n)) ^ (2 * n + 1) *
                    (Ring.inverse (1 + PowerSeries.X ^ n * A)) ^ (2 * n + 1)))) →
      ∀ r : ℕ, 0 < r → PowerSeries.coeff r A % 4 = 2 := by
  intro A hA0 hEq
  have hprod2 : ∀ r : ℕ, (2 : ℤ) ∣ coeff r ((1 + X) * (A + 1)) := by
    intro r
    rw [hEq r]
    apply dvd_add
    · split_ifs <;> norm_num
    · exact dvd_mul_right 2 _
  have hA1_even : ∀ r : ℕ, (2 : ℤ) ∣ coeff r (A + 1) := by
    intro r
    induction r with
    | zero =>
      rw [map_add, coeff_zero_eq_constantCoeff, hA0, constantCoeff_one]
      norm_num
    | succ r ih =>
      have h1 := hprod2 (r + 1)
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul] at h1
      have heq : coeff (r + 1) (A + 1) = (coeff (r + 1) (A + 1) + coeff r (A + 1)) - coeff r (A + 1) := by
        ring
      rw [heq]
      exact dvd_sub h1 ih
  have hprod4 : ∀ r : ℕ, 0 < r → (4 : ℤ) ∣ coeff r ((1 + X) * (A + 1)) := by
    intro r hr
    rw [hEq r, if_neg (by omega), zero_add]
    have hsum2 : (2 : ℤ) ∣ ∑ n ∈ Finset.Icc 1 r,
        coeff r
          ((1 + X) * (A + 1) *
            (X ^ n * A ^ n * (A ^ n + X) ^ (2 * n - 1) * (A + X ^ n) ^ (2 * n - 1) +
              X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                (Ring.inverse (1 + X * A ^ n)) ^ (2 * n + 1) *
                (Ring.inverse (1 + X ^ n * A)) ^ (2 * n + 1))) := by
      apply Finset.dvd_sum
      intro n _
      have hrew : (1 + X) * (A + 1) *
            (X ^ n * A ^ n * (A ^ n + X) ^ (2 * n - 1) * (A + X ^ n) ^ (2 * n - 1) +
              X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                (Ring.inverse (1 + X * A ^ n)) ^ (2 * n + 1) *
                (Ring.inverse (1 + X ^ n * A)) ^ (2 * n + 1)) =
          (A + 1) * ((1 + X) *
            (X ^ n * A ^ n * (A ^ n + X) ^ (2 * n - 1) * (A + X ^ n) ^ (2 * n - 1) +
              X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                (Ring.inverse (1 + X * A ^ n)) ^ (2 * n + 1) *
                (Ring.inverse (1 + X ^ n * A)) ^ (2 * n + 1))) := by ring
      rw [hrew]
      exact dvd_coeff_mul_of_dvd hA1_even r
    rcases hsum2 with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩
  have hmod4 : ∀ r : ℕ, coeff r (A + 1) % 4 = 2 := by
    intro r
    induction r with
    | zero =>
      rw [map_add, coeff_zero_eq_constantCoeff, hA0, constantCoeff_one]
      norm_num
    | succ r ih =>
      have h4 := hprod4 (r + 1) (Nat.succ_pos r)
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul] at h4
      rcases h4 with ⟨q, hq⟩
      omega
  intro r hr
  have h := hmod4 r
  rw [map_add, coeff_one, if_neg (by omega), add_zero] at h
  exact h

end OMA.P_oeis_a381362

theorem OMA.solution : type_of% @OMA.S_oeis_a381362.main :=
  OMA.P_oeis_a381362.main_proof
