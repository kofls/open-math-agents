import OMAStatements.S_oeis_a177781

namespace OMA.S_oeis_a177781

open PowerSeries Finset
open scoped PowerSeries

private lemma constantCoeff_E {K : Type*} [Field K] [CharZero K] (q : K) :
    constantCoeff (E q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, E, coeff_mk]
  simp

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, choose_two_succ, ih, choose_two_succ]
    ring

private lemma derivative_E {K : Type*} [Field K] [CharZero K] (q : K) :
    derivative K (E q) = rescale q (E q) := by
  ext m
  rw [coeff_derivative, coeff_rescale, E, coeff_mk, coeff_mk]
  rw [choose_two_succ, pow_add, Nat.factorial_succ]
  push_cast
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hmf : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

private lemma L_mul_E {K : Type*} [Field K] [CharZero K] (q : K) :
    L q * E q = X * rescale q (E q) := by
  unfold L
  have hinv := PowerSeries.mul_inv_cancel (E q) (by rw [constantCoeff_E]; exact one_ne_zero)
  calc X * derivative K (E q) * (E q)⁻¹ * E q
      = X * derivative K (E q) * (E q * (E q)⁻¹) := by ring
    _ = X * derivative K (E q) * 1 := by rw [hinv]
    _ = X * rescale q (E q) := by rw [mul_one, derivative_E]

private lemma E_mul_prod_L {K : Type*} [Field K] [CharZero K] (q : K) (n : ℕ) :
    E q * ∏ j ∈ range n, rescale (q ^ j) (L q) =
    C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q) := by
  induction n with
  | zero =>
    simp [rescale_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hstep : rescale (q ^ n) (E q) * rescale (q ^ n) (L q) =
        C (q ^ n) * X * rescale (q ^ (n + 1)) (E q) := by
      rw [← map_mul, mul_comm (E q), L_mul_E, map_mul, rescale_X, rescale_rescale, ← pow_succ']
    calc C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q) * rescale (q ^ n) (L q)
        = C (q ^ n.choose 2) * X ^ n * (rescale (q ^ n) (E q) * rescale (q ^ n) (L q)) := by ring
      _ = C (q ^ n.choose 2) * X ^ n * (C (q ^ n) * X * rescale (q ^ (n + 1)) (E q)) := by rw [hstep]
      _ = (C (q ^ n.choose 2) * C (q ^ n)) * (X ^ n * X) * rescale (q ^ (n + 1)) (E q) := by ring
      _ = C (q ^ (n + 1).choose 2) * X ^ (n + 1) * rescale (q ^ (n + 1)) (E q) := by
          rw [← map_mul, ← pow_add, ← choose_two_succ, ← pow_succ]

private lemma coeff_summand_eq_zero_of_lt {K : Type*} [Field K] [CharZero K]
    (q c : K) {n k : ℕ} (hkn : k < n) :
    coeff k (summand q c n) = 0 := by
  have hinv := PowerSeries.mul_inv_cancel (E q) (by rw [constantCoeff_E]; exact one_ne_zero)
  have hmul : summand q c n =
      X ^ n * (C (c ^ n / (n.factorial : K)) * C (q ^ n.choose 2) * rescale (q ^ n) (E q) * (E q)⁻¹) := by
    unfold summand
    calc C (c ^ n / (n.factorial : K)) * ∏ j ∈ range n, rescale (q ^ j) (L q)
        = C (c ^ n / (n.factorial : K)) * (E q * ∏ j ∈ range n, rescale (q ^ j) (L q)) * (E q)⁻¹ := by
            calc C (c ^ n / (n.factorial : K)) * ∏ j ∈ range n, rescale (q ^ j) (L q)
                = C (c ^ n / (n.factorial : K)) * ((E q * (E q)⁻¹) * ∏ j ∈ range n, rescale (q ^ j) (L q)) := by
                    rw [hinv, one_mul]
              _ = _ := by ring
      _ = C (c ^ n / (n.factorial : K)) * (C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q)) * (E q)⁻¹ := by
            rw [E_mul_prod_L]
      _ = _ := by ring
  rw [hmul, coeff_X_pow_mul']
  have hnot : ¬ (n ≤ k) := by omega
  simp [hnot]

private lemma E_mul_seriesSum {K : Type*} [Field K] [CharZero K] (q c : K) :
    E q * seriesSum q c = rescale (1 + c) (E q) := by
  ext m
  have htrunc : ∀ k ≤ m, coeff k (seriesSum q c) =
      coeff k (∑ n ∈ range (m + 1), summand q c n) := by
    intro k hk
    unfold seriesSum
    rw [coeff_mk, map_sum, map_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ m + 1)) fun n _ hn => ?_
    rw [Finset.mem_range] at hn
    exact coeff_summand_eq_zero_of_lt q c (by omega)
  have hmul_eq : coeff m (E q * seriesSum q c) =
      coeff m (E q * ∑ n ∈ range (m + 1), summand q c n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = m := by simpa using hp
    rw [htrunc p.2 (by omega)]
  rw [hmul_eq, Finset.mul_sum, map_sum]
  have hterm : ∀ n ∈ range (m + 1),
      coeff m (E q * summand q c n) =
      q ^ m.choose 2 / (m.factorial : K) * ((m.choose n : K) * c ^ n) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hE_sum : E q * summand q c n =
        C (c ^ n / (n.factorial : K) * q ^ n.choose 2) * (X ^ n * rescale (q ^ n) (E q)) := by
      unfold summand
      calc E q * (C (c ^ n / (n.factorial : K)) * ∏ j ∈ range n, rescale (q ^ j) (L q))
          = C (c ^ n / (n.factorial : K)) * (E q * ∏ j ∈ range n, rescale (q ^ j) (L q)) := by ring
        _ = C (c ^ n / (n.factorial : K)) * (C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q)) := by
              rw [E_mul_prod_L]
        _ = _ := by rw [map_mul]; ring
    rw [hE_sum, coeff_C_mul, coeff_X_pow_mul']
    have hnm : n ≤ m := by omega
    simp only [hnm, ↓reduceIte, coeff_rescale, E, coeff_mk]
    have hch := Nat.choose_mul_factorial_mul_factorial hnm
    have hchK : (m.choose n : K) * (n.factorial : K) * ((m - n).factorial : K) = (m.factorial : K) := by
      exact_mod_cast hch
    have hnf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hmnf : ((m - n).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - n)
    have hmf : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hqexp : q ^ n.choose 2 * ((q ^ n) ^ (m - n) * q ^ (m - n).choose 2) = q ^ m.choose 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← Nat.add_assoc, ← choose_two_add n (m - n),
        Nat.add_sub_cancel' hnm]
    field_simp
    calc c ^ n * q ^ n.choose 2 * (q ^ n) ^ (m - n) * q ^ (m - n).choose 2 * (m.factorial : K)
        = c ^ n * (q ^ n.choose 2 * ((q ^ n) ^ (m - n) * q ^ (m - n).choose 2)) *
            ((m.choose n : K) * (n.factorial : K) * ((m - n).factorial : K)) := by rw [hchK]; ring
      _ = _ := by rw [hqexp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom : ∑ n ∈ range (m + 1), (m.choose n : K) * c ^ n = (1 + c) ^ m := by
    rw [show (1 + c : K) = c + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [mul_comm]
  rw [hbinom, coeff_rescale, E, coeff_mk]
  ring

private lemma general_proof (K : Type) [Field K] [CharZero K] (q : K) :
    L q = X * seriesSum q (q - 1) ∧ (E q)⁻¹ = seriesSum q (-1) := by
  have hinv := PowerSeries.mul_inv_cancel (E q) (by rw [constantCoeff_E]; exact one_ne_zero)
  constructor
  · have h := E_mul_seriesSum q (q - 1)
    rw [show (1 : K) + (q - 1) = q by ring] at h
    unfold L
    rw [derivative_E, ← h]
    calc X * (E q * seriesSum q (q - 1)) * (E q)⁻¹
        = X * seriesSum q (q - 1) * (E q * (E q)⁻¹) := by ring
      _ = X * seriesSum q (q - 1) := by rw [hinv, mul_one]
  · have h := E_mul_seriesSum q (-1)
    rw [add_neg_cancel] at h
    have hr0 : rescale (0 : K) (E q) = 1 := by
      ext m
      cases m with
      | zero => simp [E]
      | succ m => simp
    rw [hr0] at h
    calc (E q)⁻¹ = (E q)⁻¹ * 1 := (mul_one _).symm
      _ = (E q)⁻¹ * (E q * seriesSum q (-1)) := by rw [h]
      _ = (E q * (E q)⁻¹) * seriesSum q (-1) := by ring
      _ = seriesSum q (-1) := by rw [hinv, one_mul]

private lemma main_proof :
    (L (4 : ℚ) = X * seriesSum 4 3 ∧ (E (4 : ℚ))⁻¹ = seriesSum 4 (-1)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (q : K),
      L q = X * seriesSum q (q - 1) ∧ (E q)⁻¹ = seriesSum q (-1) := by
  refine ⟨?_, general_proof⟩
  have h := general_proof ℚ 4
  norm_num at h
  exact h

end OMA.S_oeis_a177781

theorem OMA.solution : type_of% @OMA.S_oeis_a177781.main :=
  OMA.S_oeis_a177781.main_proof
