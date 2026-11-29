import OMAStatements.S_oeis_a294973

namespace OMA.P_oeis_a294973

open PowerSeries
open OMA.S_oeis_a294973

private lemma q_rec_step (n : ℕ) :
    (q (n + 2) : ℤ) = (tailCoeff (n + 2) : ℤ) * (q (n + 1) : ℤ) + (q n : ℤ) := by
  simp only [q, Nat.cast_add, Nat.cast_mul]

private lemma q_rec_eight (n : ℕ) :
    (q (n + 8) : ℤ) = 254 * (q (n + 4) : ℤ) - (q n : ℤ) := by
  have h2 := q_rec_step n
  have h3 := q_rec_step (n + 1)
  have h4 := q_rec_step (n + 2)
  have h5 := q_rec_step (n + 3)
  have h6 := q_rec_step (n + 4)
  have h7 := q_rec_step (n + 5)
  have h8 := q_rec_step (n + 6)
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2m | h3m
  · have t2 : tailCoeff (n + 2) = 10 := by unfold tailCoeff; rw [show (n + 2) % 4 = 2 by omega]; rfl
    have t3 : tailCoeff (n + 3) = 3 := by unfold tailCoeff; rw [show (n + 3) % 4 = 3 by omega]; rfl
    have t4 : tailCoeff (n + 4) = 2 := by unfold tailCoeff; rw [show (n + 4) % 4 = 0 by omega]; rfl
    have t5 : tailCoeff (n + 5) = 3 := by unfold tailCoeff; rw [show (n + 5) % 4 = 1 by omega]; rfl
    have t6 : tailCoeff (n + 6) = 10 := by unfold tailCoeff; rw [show (n + 6) % 4 = 2 by omega]; rfl
    have t7 : tailCoeff (n + 7) = 3 := by unfold tailCoeff; rw [show (n + 7) % 4 = 3 by omega]; rfl
    have t8 : tailCoeff (n + 8) = 2 := by unfold tailCoeff; rw [show (n + 8) % 4 = 0 by omega]; rfl
    have e3 : n + 1 + 2 = n + 3 := by omega
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e5 : n + 3 + 2 = n + 5 := by omega
    have e6 : n + 4 + 2 = n + 6 := by omega
    have e7 : n + 5 + 2 = n + 7 := by omega
    have e8 : n + 6 + 2 = n + 8 := by omega
    simp only [e3, e4, e5, e6, e7, e8, show n + 1 + 1 = n + 2 by omega,
      show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega,
      show n + 4 + 1 = n + 5 by omega, show n + 5 + 1 = n + 6 by omega,
      show n + 6 + 1 = n + 7 by omega, t2, t3, t4, t5, t6, t7, t8] at h2 h3 h4 h5 h6 h7 h8
    norm_num at h2 h3 h4 h5 h6 h7 h8
    linarith
  · have t2 : tailCoeff (n + 2) = 3 := by unfold tailCoeff; rw [show (n + 2) % 4 = 3 by omega]; rfl
    have t3 : tailCoeff (n + 3) = 2 := by unfold tailCoeff; rw [show (n + 3) % 4 = 0 by omega]; rfl
    have t4 : tailCoeff (n + 4) = 3 := by unfold tailCoeff; rw [show (n + 4) % 4 = 1 by omega]; rfl
    have t5 : tailCoeff (n + 5) = 10 := by unfold tailCoeff; rw [show (n + 5) % 4 = 2 by omega]; rfl
    have t6 : tailCoeff (n + 6) = 3 := by unfold tailCoeff; rw [show (n + 6) % 4 = 3 by omega]; rfl
    have t7 : tailCoeff (n + 7) = 2 := by unfold tailCoeff; rw [show (n + 7) % 4 = 0 by omega]; rfl
    have t8 : tailCoeff (n + 8) = 3 := by unfold tailCoeff; rw [show (n + 8) % 4 = 1 by omega]; rfl
    have e3 : n + 1 + 2 = n + 3 := by omega
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e5 : n + 3 + 2 = n + 5 := by omega
    have e6 : n + 4 + 2 = n + 6 := by omega
    have e7 : n + 5 + 2 = n + 7 := by omega
    have e8 : n + 6 + 2 = n + 8 := by omega
    simp only [e3, e4, e5, e6, e7, e8, show n + 1 + 1 = n + 2 by omega,
      show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega,
      show n + 4 + 1 = n + 5 by omega, show n + 5 + 1 = n + 6 by omega,
      show n + 6 + 1 = n + 7 by omega, t2, t3, t4, t5, t6, t7, t8] at h2 h3 h4 h5 h6 h7 h8
    norm_num at h2 h3 h4 h5 h6 h7 h8
    linarith
  · have t2 : tailCoeff (n + 2) = 2 := by unfold tailCoeff; rw [show (n + 2) % 4 = 0 by omega]; rfl
    have t3 : tailCoeff (n + 3) = 3 := by unfold tailCoeff; rw [show (n + 3) % 4 = 1 by omega]; rfl
    have t4 : tailCoeff (n + 4) = 10 := by unfold tailCoeff; rw [show (n + 4) % 4 = 2 by omega]; rfl
    have t5 : tailCoeff (n + 5) = 3 := by unfold tailCoeff; rw [show (n + 5) % 4 = 3 by omega]; rfl
    have t6 : tailCoeff (n + 6) = 2 := by unfold tailCoeff; rw [show (n + 6) % 4 = 0 by omega]; rfl
    have t7 : tailCoeff (n + 7) = 3 := by unfold tailCoeff; rw [show (n + 7) % 4 = 1 by omega]; rfl
    have t8 : tailCoeff (n + 8) = 10 := by unfold tailCoeff; rw [show (n + 8) % 4 = 2 by omega]; rfl
    have e3 : n + 1 + 2 = n + 3 := by omega
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e5 : n + 3 + 2 = n + 5 := by omega
    have e6 : n + 4 + 2 = n + 6 := by omega
    have e7 : n + 5 + 2 = n + 7 := by omega
    have e8 : n + 6 + 2 = n + 8 := by omega
    simp only [e3, e4, e5, e6, e7, e8, show n + 1 + 1 = n + 2 by omega,
      show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega,
      show n + 4 + 1 = n + 5 by omega, show n + 5 + 1 = n + 6 by omega,
      show n + 6 + 1 = n + 7 by omega, t2, t3, t4, t5, t6, t7, t8] at h2 h3 h4 h5 h6 h7 h8
    norm_num at h2 h3 h4 h5 h6 h7 h8
    linarith
  · have t2 : tailCoeff (n + 2) = 3 := by unfold tailCoeff; rw [show (n + 2) % 4 = 1 by omega]; rfl
    have t3 : tailCoeff (n + 3) = 10 := by unfold tailCoeff; rw [show (n + 3) % 4 = 2 by omega]; rfl
    have t4 : tailCoeff (n + 4) = 3 := by unfold tailCoeff; rw [show (n + 4) % 4 = 3 by omega]; rfl
    have t5 : tailCoeff (n + 5) = 2 := by unfold tailCoeff; rw [show (n + 5) % 4 = 0 by omega]; rfl
    have t6 : tailCoeff (n + 6) = 3 := by unfold tailCoeff; rw [show (n + 6) % 4 = 1 by omega]; rfl
    have t7 : tailCoeff (n + 7) = 10 := by unfold tailCoeff; rw [show (n + 7) % 4 = 2 by omega]; rfl
    have t8 : tailCoeff (n + 8) = 3 := by unfold tailCoeff; rw [show (n + 8) % 4 = 3 by omega]; rfl
    have e3 : n + 1 + 2 = n + 3 := by omega
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e5 : n + 3 + 2 = n + 5 := by omega
    have e6 : n + 4 + 2 = n + 6 := by omega
    have e7 : n + 5 + 2 = n + 7 := by omega
    have e8 : n + 6 + 2 = n + 8 := by omega
    simp only [e3, e4, e5, e6, e7, e8, show n + 1 + 1 = n + 2 by omega,
      show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega,
      show n + 4 + 1 = n + 5 by omega, show n + 5 + 1 = n + 6 by omega,
      show n + 6 + 1 = n + 7 by omega, t2, t3, t4, t5, t6, t7, t8] at h2 h3 h4 h5 h6 h7 h8
    norm_num at h2 h3 h4 h5 h6 h7 h8
    linarith

private lemma main_proof :
    (∀ n : ℕ, 8 ≤ n → (q n : ℤ) = 254 * (q (n - 4) : ℤ) - (q (n - 8) : ℤ)) ∧
    (mk (fun n => (q n : ℤ)) *
      ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4)) =
      (1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4)) := by
  have hrec : ∀ n : ℕ, 8 ≤ n → (q n : ℤ) = 254 * (q (n - 4) : ℤ) - (q (n - 8) : ℤ) := by
    intro n hn
    have h := q_rec_eight (n - 8)
    have h1 : n - 8 + 8 = n := by omega
    have h2 : n - 8 + 4 = n - 4 := by omega
    rw [h1, h2] at h
    exact h
  refine ⟨hrec, ?_⟩
  set Q : PowerSeries ℤ := mk (fun n => (q n : ℤ))
  have hden : (1 - 16 * (X : PowerSeries ℤ) ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4) =
      1 - PowerSeries.C (254 : ℤ) * X ^ 4 + X ^ 8 := by
    have hC : PowerSeries.C (254 : ℤ) = 254 := rfl
    rw [hC]; ring
  have hnum : (1 + 3 * (X : PowerSeries ℤ) - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) =
      1 + PowerSeries.C (3 : ℤ) * X + PowerSeries.C (31 : ℤ) * X ^ 2 +
        PowerSeries.C (96 : ℤ) * X ^ 3 - PowerSeries.C (31 : ℤ) * X ^ 4 +
        PowerSeries.C (3 : ℤ) * X ^ 5 - X ^ 6 := by
    have h3 : PowerSeries.C (3 : ℤ) = 3 := rfl
    have h31 : PowerSeries.C (31 : ℤ) = 31 := rfl
    have h96 : PowerSeries.C (96 : ℤ) = 96 := rfl
    rw [h3, h31, h96]; ring
  rw [hden, hnum]
  ext n
  have hL : coeff n (Q * (1 - PowerSeries.C (254 : ℤ) * X ^ 4 + X ^ 8)) =
      (q n : ℤ) - 254 * (if 4 ≤ n then (q (n - 4) : ℤ) else 0) +
        (if 8 ≤ n then (q (n - 8) : ℤ) else 0) := by
    have heq : Q * (1 - PowerSeries.C (254 : ℤ) * X ^ 4 + X ^ 8) =
        Q - PowerSeries.C (254 : ℤ) * (X ^ 4 * Q) + X ^ 8 * Q := by ring
    rw [heq, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [Q, coeff_mk]
  rw [hL]
  have hR : coeff n (1 + PowerSeries.C (3 : ℤ) * X + PowerSeries.C (31 : ℤ) * X ^ 2 +
        PowerSeries.C (96 : ℤ) * X ^ 3 - PowerSeries.C (31 : ℤ) * X ^ 4 +
        PowerSeries.C (3 : ℤ) * X ^ 5 - X ^ 6) =
      (if n = 0 then 1 else 0) + 3 * (if n = 1 then 1 else 0) +
      31 * (if n = 2 then 1 else 0) + 96 * (if n = 3 then 1 else 0) -
      31 * (if n = 4 then 1 else 0) + 3 * (if n = 5 then 1 else 0) -
      (if n = 6 then 1 else 0) := by
    simp only [map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  rw [hR]
  by_cases hn8 : 8 ≤ n
  · rw [if_pos (by omega : 4 ≤ n), if_pos hn8]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have := hrec n hn8
    linarith
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OMA.P_oeis_a294973

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main :=
  OMA.P_oeis_a294973.main_proof
