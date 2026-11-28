import OMAStatements.S_oeis_a111093

namespace OMA.P_oeis_a111093

open OMA.S_oeis_a111093

private lemma position_add_20_mod_10 (n : ℕ) : position (n + 20) % 10 = position n % 10 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : position (n + 1 + 20) = position (n + 20) + (n + 21) ^ 2 := rfl
    have h2 : position (n + 1) = position n + (n + 1) ^ 2 := rfl
    rw [h1, h2, Nat.add_mod, Nat.add_mod (position n), ih]
    have hsq : (n + 21) ^ 2 % 10 = (n + 1) ^ 2 % 10 := by
      have heq : (n + 21) ^ 2 = (n + 1) ^ 2 + 10 * (4 * n + 44) := by ring
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hsq]

private def step (n : ℕ) : ℤ := ((position n % 10 : ℕ) : ℤ)

private lemma step_add_20 (n : ℕ) : step (n + 20) = step n := by
  simp [step, position_add_20_mod_10]

private lemma step_mod_20 (n : ℕ) : step n = step (n % 20) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 20
    · rw [Nat.mod_eq_of_lt hlt]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 20 := ⟨n - 20, by omega⟩
      rw [step_add_20, Nat.add_mod_right]
      exact ih m (by omega)

private lemma step_rec (n : ℕ) (hn : 16 ≤ n) :
    step n - step (n - 5) + step (n - 10) - step (n - 15) = 0 := by
  have h1 : (n - 5) % 20 = (n % 20 + 15) % 20 := by omega
  have h2 : (n - 10) % 20 = (n % 20 + 10) % 20 := by omega
  have h3 : (n - 15) % 20 = (n % 20 + 5) % 20 := by omega
  rw [step_mod_20 n, step_mod_20 (n - 5), step_mod_20 (n - 10), step_mod_20 (n - 15), h1, h2, h3]
  set r := n % 20
  have hr : r < 20 := Nat.mod_lt n (by norm_num)
  interval_cases r <;> decide

private lemma a_sub_pred (n : ℕ) (hn : 1 ≤ n) : a n - a (n - 1) = step n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [a, step]

private lemma a_rec (n : ℕ) (hn : 15 < n) :
    a n = a (n - 1) + a (n - 5) - a (n - 6) - a (n - 10) + a (n - 11) + a (n - 15) - a (n - 16) := by
  have h0 := a_sub_pred n (by omega)
  have h1 := a_sub_pred (n - 5) (by omega)
  have h2 := a_sub_pred (n - 10) (by omega)
  have h3 := a_sub_pred (n - 15) (by omega)
  have hs1 : n - 5 - 1 = n - 6 := by omega
  have hs2 : n - 10 - 1 = n - 11 := by omega
  have hs3 : n - 15 - 1 = n - 16 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  rw [hs3] at h3
  have hr := step_rec n (by omega)
  linarith

private lemma a_small :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 6 ∧ a 3 = 10 ∧ a 4 = 10 ∧ a 5 = 15 ∧
    a 6 = 16 ∧ a 7 = 16 ∧ a 8 = 20 ∧ a 9 = 25 ∧ a 10 = 30 ∧
    a 11 = 36 ∧ a 12 = 36 ∧ a 13 = 45 ∧ a 14 = 50 ∧ a 15 = 50 ∧ a 16 = 56 := by
  decide

private theorem proof :
    (∀ n : ℕ, 15 < n →
      a n = a (n - 1) + a (n - 5) - a (n - 6) - a (n - 10) + a (n - 11) + a (n - 15) - a (n - 16)) ∧
    (let X : PowerSeries ℤ := PowerSeries.X
     (X ^ 16 - X ^ 15 - X ^ 11 + X ^ 10 + X ^ 6 - X ^ 5 - X + 1) * PowerSeries.mk a =
       X * (9 * X ^ 12 + 5 * X ^ 11 + 6 * X ^ 10 + 5 * X ^ 8 - 5 * X ^ 6 + 5 * X ^ 4 + 4 * X ^ 2 + 5 * X + 1)) := by
  refine ⟨a_rec, ?_⟩
  dsimp only
  have hcoeff_pow : ∀ (k n : ℕ) (f : PowerSeries ℤ),
      PowerSeries.coeff n (PowerSeries.X ^ k * f) =
        if k ≤ n then PowerSeries.coeff (n - k) f else 0 :=
    fun k n f => PowerSeries.coeff_X_pow_mul' f k n
  have hcoeff_X_pow : ∀ (k n : ℕ),
      PowerSeries.coeff n (PowerSeries.X ^ k : PowerSeries ℤ) = if n = k then 1 else 0 := by
    intro k n
    simp [PowerSeries.coeff_X_pow, eq_comm]
  ext n
  have hlhs :
      PowerSeries.coeff n
        ((PowerSeries.X ^ 16 - PowerSeries.X ^ 15 - PowerSeries.X ^ 11 + PowerSeries.X ^ 10 +
          PowerSeries.X ^ 6 - PowerSeries.X ^ 5 - PowerSeries.X + 1) * PowerSeries.mk a) =
      (if 16 ≤ n then a (n - 16) else 0) - (if 15 ≤ n then a (n - 15) else 0) -
        (if 11 ≤ n then a (n - 11) else 0) + (if 10 ≤ n then a (n - 10) else 0) +
        (if 6 ≤ n then a (n - 6) else 0) - (if 5 ≤ n then a (n - 5) else 0) -
        (if 1 ≤ n then a (n - 1) else 0) + a n := by
    have hexp :
        ((PowerSeries.X ^ 16 - PowerSeries.X ^ 15 - PowerSeries.X ^ 11 + PowerSeries.X ^ 10 +
          PowerSeries.X ^ 6 - PowerSeries.X ^ 5 - PowerSeries.X + 1) * PowerSeries.mk a : PowerSeries ℤ) =
        PowerSeries.X ^ 16 * PowerSeries.mk a - PowerSeries.X ^ 15 * PowerSeries.mk a -
          PowerSeries.X ^ 11 * PowerSeries.mk a + PowerSeries.X ^ 10 * PowerSeries.mk a +
          PowerSeries.X ^ 6 * PowerSeries.mk a - PowerSeries.X ^ 5 * PowerSeries.mk a -
          PowerSeries.X ^ 1 * PowerSeries.mk a + PowerSeries.mk a := by
      ring
    rw [hexp]
    simp only [map_add, map_sub, hcoeff_pow, PowerSeries.coeff_mk]
  have hrhs :
      PowerSeries.coeff n
        (PowerSeries.X * (9 * PowerSeries.X ^ 12 + 5 * PowerSeries.X ^ 11 + 6 * PowerSeries.X ^ 10 +
          5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 6 + 5 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 2 +
          5 * PowerSeries.X + 1) : PowerSeries ℤ) =
      9 * (if n = 13 then 1 else 0) + 5 * (if n = 12 then 1 else 0) +
        6 * (if n = 11 then 1 else 0) + 5 * (if n = 9 then 1 else 0) -
        5 * (if n = 7 then 1 else 0) + 5 * (if n = 5 then 1 else 0) +
        4 * (if n = 3 then 1 else 0) + 5 * (if n = 2 then 1 else 0) +
        (if n = 1 then 1 else 0) := by
    have hexp :
        (PowerSeries.X * (9 * PowerSeries.X ^ 12 + 5 * PowerSeries.X ^ 11 + 6 * PowerSeries.X ^ 10 +
          5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 6 + 5 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 2 +
          5 * PowerSeries.X + 1) : PowerSeries ℤ) =
        PowerSeries.C 9 * PowerSeries.X ^ 13 + PowerSeries.C 5 * PowerSeries.X ^ 12 +
          PowerSeries.C 6 * PowerSeries.X ^ 11 + PowerSeries.C 5 * PowerSeries.X ^ 9 -
          PowerSeries.C 5 * PowerSeries.X ^ 7 + PowerSeries.C 5 * PowerSeries.X ^ 5 +
          PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.C 5 * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 1 := by
      simp only [map_ofNat]
      ring
    rw [hexp]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hcoeff_X_pow]
  rw [hlhs, hrhs]
  by_cases h16 : 16 ≤ n
  · have hrec := a_rec n (by omega)
    simp only [show 16 ≤ n by omega, show 15 ≤ n by omega, show 11 ≤ n by omega,
      show 10 ≤ n by omega, show 6 ≤ n by omega, show 5 ≤ n by omega, show 1 ≤ n by omega,
      show ¬ n = 13 by omega, show ¬ n = 12 by omega, show ¬ n = 11 by omega,
      show ¬ n = 9 by omega, show ¬ n = 7 by omega, show ¬ n = 5 by omega,
      show ¬ n = 3 by omega, show ¬ n = 2 by omega, show ¬ n = 1 by omega,
      ↓reduceIte]
    linarith
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := a_small
    interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

end OMA.P_oeis_a111093

theorem OMA.solution : type_of% @OMA.S_oeis_a111093.main := OMA.P_oeis_a111093.proof
