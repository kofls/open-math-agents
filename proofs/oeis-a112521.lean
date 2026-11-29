import OMAStatements.S_oeis_a112521

namespace OMA.S_oeis_a112521

open Polynomial

private noncomputable def h (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    C ((Nat.choose (d - j) j : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * j)

private lemma h_zero : h 0 = 1 := by
  simp [h]

private lemma h_one : h 1 = X + 1 := by
  simp [h, add_comm]

private lemma h_rec (d : ℕ) :
    h (d + 2) = (X + 1) * h (d + 1) + (X - 1) ^ 2 * h d := by
  unfold h
  rw [Finset.mul_sum, Finset.mul_sum]
  have hL :
      (∑ j ∈ Finset.range ((d + 2) / 2 + 1),
        C ((Nat.choose (d + 2 - j) j : ℤ)) * (1 + X) ^ (d + 2 - 2 * j) * (X - 1) ^ (2 * j)) =
      (1 + X : Polynomial ℤ) ^ (d + 2) +
      ∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d + 1 - j) (j + 1) : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul,
      mul_zero, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : d + 2 - (j + 1) = d + 1 - j := by omega
    have h2 : d + 2 - 2 * (j + 1) = d - 2 * j := by omega
    rw [h1, h2]
  have hsplit :
      (∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d + 1 - j) (j + 1) : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1))) =
      (∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d - j) (j + 1) : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1))) +
      (∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d - j) j : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hge : j ≤ d := by omega
    have hpas : (d + 1 - j).choose (j + 1) = (d - j).choose j + (d - j).choose (j + 1) := by
      rw [show d + 1 - j = (d - j) + 1 by omega, Nat.choose_succ_succ]
    rw [hpas, Nat.cast_add, map_add]
    ring
  have hterm2 :
      (∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d - j) j : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1))) =
      ∑ j ∈ Finset.range (d / 2 + 1),
        (X - 1) ^ 2 * (C ((Nat.choose (d - j) j : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * j)) := by
    rw [show (d + 2) / 2 = d / 2 + 1 by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring
  have hterm1 :
      (1 + X : Polynomial ℤ) ^ (d + 2) +
      (∑ j ∈ Finset.range ((d + 2) / 2),
        C ((Nat.choose (d - j) (j + 1) : ℤ)) * (1 + X) ^ (d - 2 * j) * (X - 1) ^ (2 * (j + 1))) =
      ∑ j ∈ Finset.range ((d + 1) / 2 + 1),
        (X + 1) * (C ((Nat.choose (d + 1 - j) j : ℤ)) * (1 + X) ^ (d + 1 - 2 * j) * (X - 1) ^ (2 * j)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul,
      mul_zero, pow_zero, mul_one]
    rw [show (X + 1 : Polynomial ℤ) * (1 + X) ^ (d + 1) = (1 + X) ^ (d + 2) by
      rw [pow_succ']; ring]
    rw [add_comm ((1 + X : Polynomial ℤ) ^ (d + 2))]
    congr 1
    by_cases heven : d % 2 = 0
    · have hdiv1 : (d + 2) / 2 = d / 2 + 1 := by omega
      have hdiv2 : (d + 1) / 2 = d / 2 := by omega
      rw [hdiv1, hdiv2, Finset.sum_range_succ]
      have hlast : (d - d / 2).choose (d / 2 + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp only [hlast, Nat.cast_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : d + 1 - (j + 1) = d - j := by omega
      have h2 : d + 1 - 2 * (j + 1) = d - 2 * j - 1 := by omega
      have h3 : d - 2 * j = (d - 2 * j - 1) + 1 := by omega
      rw [h1, h2]
      conv_lhs => rw [h3, pow_succ']
      ring
    · have hdiv1 : (d + 2) / 2 = (d + 1) / 2 := by omega
      rw [hdiv1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : d + 1 - (j + 1) = d - j := by omega
      have h2 : d + 1 - 2 * (j + 1) = d - 2 * j - 1 := by omega
      have h3 : d - 2 * j = (d - 2 * j - 1) + 1 := by omega
      rw [h1, h2]
      conv_lhs => rw [h3, pow_succ']
      ring
  rw [hL, hsplit, ← add_assoc, hterm1, hterm2]

private lemma h_natDegree_le (d : ℕ) : (h d).natDegree ≤ d := by
  unfold h
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (C ((Nat.choose (d - j) j : ℤ)) * (1 + X) ^ (d - 2 * j)).natDegree ≤ d - 2 * j := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (1 + X : Polynomial ℤ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp [Polynomial.natDegree_one, Polynomial.natDegree_X]
    nlinarith
  have h2 : ((X - 1 : Polynomial ℤ) ^ (2 * j)).natDegree ≤ 2 * j := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp [Polynomial.natDegree_one, Polynomial.natDegree_X]
    nlinarith
  omega

private lemma h_coeff_of_gt {d n : ℕ} (hgt : d < n) : (h d).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_natDegree_le d) hgt)

private lemma h_coeff_zero (d : ℕ) :
    (h (d + 2)).coeff 0 = (h (d + 1)).coeff 0 + (h d).coeff 0 := by
  rw [h_rec d]
  have hmul : (X + 1) * h (d + 1) + (X - 1) ^ 2 * h d =
      X * h (d + 1) + h (d + 1) + X * (X * h d) - 2 * (X * h d) + h d := by ring
  rw [hmul]
  simp [Polynomial.coeff_X_mul_zero]

private lemma h_coeff_top (d : ℕ) :
    (h (d + 2)).coeff (d + 2) = (h (d + 1)).coeff (d + 1) + (h d).coeff d := by
  rw [h_rec d]
  have hmul : (X + 1) * h (d + 1) + (X - 1) ^ 2 * h d =
      X * h (d + 1) + h (d + 1) + X ^ 2 * h d - 2 * (X * h d) + h d := by ring
  rw [hmul]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_ofNat_mul]
  rw [h_coeff_of_gt (by omega : d + 1 < d + 2),
    h_coeff_of_gt (by omega : d < d + 1),
    h_coeff_of_gt (by omega : d < d + 2)]
  ring

private lemma T_eq_h_coeff : ∀ s n k : ℕ, n + k = s →
    T (n + 1) (k + 1) = (h (n + k)).coeff n := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n k hnk
    cases n with
    | zero =>
      cases k with
      | zero =>
        simp [T, h_zero]
      | succ k =>
        cases k with
        | zero =>
          rw [show T 1 2 = 1 by simp [T], h_one]
          simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
        | succ k =>
          have hT : T 1 (k + 2 + 1) = T 1 (k + 1) + T 1 (k + 2) := by
            rw [show k + 2 + 1 = (k + 1) + 2 by omega, T]
          rw [hT, ih k (by omega) 0 k (by omega), ih (k + 1) (by omega) 0 (k + 1) (by omega)]
          simp only [zero_add]
          rw [h_coeff_zero k]
          ring
    | succ n =>
      cases k with
      | zero =>
        cases n with
        | zero =>
          rw [show T 2 1 = 1 by simp [T], h_one]
          simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
        | succ n =>
          have hT : T (n + 2 + 1) 1 = T (n + 2) 1 + T (n + 1) 1 := by
            rw [show n + 2 + 1 = (n + 1) + 2 by omega, T]
          rw [hT, ih (n + 1) (by omega) (n + 1) 0 (by omega), ih n (by omega) n 0 (by omega)]
          simp only [add_zero]
          exact (h_coeff_top n).symm
      | succ k =>
        have hT : T (n + 2) (k + 2) =
            T (n + 2) k + T (n + 2) (k + 1) - 2 * T (n + 1) (k + 1) +
              T (n + 1) (k + 2) + T n (k + 2) := by
          simp only [T]
        rw [hT]
        have h1 : T (n + 2) (k + 1) = (h (n + 1 + k)).coeff (n + 1) :=
          ih (n + 1 + k) (by omega) (n + 1) k (by omega)
        have h2 : T (n + 1) (k + 1) = (h (n + k)).coeff n :=
          ih (n + k) (by omega) n k (by omega)
        have h3 : T (n + 1) (k + 2) = (h (n + k + 1)).coeff n :=
          ih (n + (k + 1)) (by omega) n (k + 1) (by omega)
        have h4 : T (n + 2) k = if k = 0 then 0 else (h (n + k)).coeff (n + 1) := by
          cases k with
          | zero => simp [T]
          | succ k' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rw [ih (n + 1 + k') (by omega) (n + 1) k' (by omega)]
            congr 2; omega
        have h5 : T n (k + 2) = if n = 0 then 0 else (h (n + k)).coeff (n - 1) := by
          cases n with
          | zero => simp [T]
          | succ n' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [ih (n' + (k + 1)) (by omega) n' (k + 1) (by omega)]
            congr 2; omega
        have h4' : T (n + 2) k = (h (n + k)).coeff (n + 1) := by
          rw [h4]
          split_ifs with hk0
          · subst hk0
            exact (h_coeff_of_gt (by omega : n + 0 < n + 1)).symm
          · rfl
        have h5' : T n (k + 2) = ((X ^ 2 * h (n + k)).coeff (n + 1)) := by
          rw [h5]
          cases n with
          | zero =>
            simp [Polynomial.coeff_X_pow_mul']
          | succ n' =>
            simp [Polynomial.coeff_X_pow_mul']
        have hdeg : n + 1 + (k + 1) = (n + k) + 2 := by omega
        rw [hdeg, h_rec (n + k)]
        have hmul : (X + 1) * h (n + k + 1) + (X - 1) ^ 2 * h (n + k) =
            X * h (n + k + 1) + h (n + k + 1) + X ^ 2 * h (n + k) -
              2 * (X * h (n + k)) + h (n + k) := by ring
        rw [hmul]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_ofNat_mul]
        rw [h1, h2, h3, h4', h5']
        have hnk1 : n + 1 + k = n + k + 1 := by omega
        rw [hnk1]
        ring

/-! ### Part 2: Closed form for `[t^(r+j)] ((1 + t)^(2r) * (t - 1)^(2j))` -/

private noncomputable def P (r j : ℕ) : Polynomial ℤ :=
  (1 + X) ^ (2 * r) * (X - 1) ^ (2 * j)

private lemma P_palindromic (r j : ℕ) (k : ℕ) (hk : k ≤ 2 * (r + j)) :
    (P r j).coeff (2 * (r + j) - k) = (P r j).coeff k := by
  have h1 : ∀ a b : ℕ, (1 + X : Polynomial ℤ) ^ a * (X - 1) ^ b =
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        C ((a.choose p : ℤ) * (b.choose q : ℤ) * (-1) ^ (b - q)) * X ^ (p + q) := by
    intro a b
    have hA : (1 + X : Polynomial ℤ) ^ a =
        ∑ p ∈ Finset.range (a + 1), C (a.choose p : ℤ) * X ^ p := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mul_comm]
    have hB : (X - 1 : Polynomial ℤ) ^ b =
        ∑ q ∈ Finset.range (b + 1), C ((b.choose q : ℤ) * (-1) ^ (b - q)) * X ^ q := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [show (-1 : Polynomial ℤ) = C (-1 : ℤ) by simp,
        show (↑(b.choose q) : Polynomial ℤ) = C (b.choose q : ℤ) by simp,
        ← map_pow, map_mul]
      ring
    rw [hA, hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_mul, pow_add]
    ring
  unfold P
  rw [h1 (2 * r) (2 * j)]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_range_reflect _ (2 * r + 1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [← Finset.sum_range_reflect _ (2 * j + 1)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have hp_le : p ≤ 2 * r := by omega
  have hq_le : q ≤ 2 * j := by omega
  have hcp : (2 * r).choose (2 * r + 1 - 1 - p) = (2 * r).choose p := by
    rw [Nat.add_sub_cancel]
    exact Nat.choose_symm hp_le
  have hcq : (2 * j).choose (2 * j + 1 - 1 - q) = (2 * j).choose q := by
    rw [Nat.add_sub_cancel]
    exact Nat.choose_symm hq_le
  have hsign : (-1 : ℤ) ^ (2 * j - (2 * j + 1 - 1 - q)) = (-1 : ℤ) ^ (2 * j - q) := by
    have h1' : 2 * j - (2 * j + 1 - 1 - q) = q := by omega
    rw [h1']
    have heven : 2 * j - q + q = 2 * j := Nat.sub_add_cancel hq_le
    have hmul : (-1 : ℤ) ^ (2 * j - q) * (-1 : ℤ) ^ q = 1 := by
      rw [← pow_add, heven, pow_mul]
      norm_num
    have hsq : (-1 : ℤ) ^ q * (-1 : ℤ) ^ q = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℤ) ^ q = 1 * (-1 : ℤ) ^ q := (one_mul _).symm
      _ = ((-1 : ℤ) ^ (2 * j - q) * (-1 : ℤ) ^ q) * (-1 : ℤ) ^ q := by rw [hmul]
      _ = (-1 : ℤ) ^ (2 * j - q) * ((-1 : ℤ) ^ q * (-1 : ℤ) ^ q) := by ring
      _ = (-1 : ℤ) ^ (2 * j - q) := by rw [hsq, mul_one]
  have hiff : 2 * (r + j) - k = (2 * r + 1 - 1 - p) + (2 * j + 1 - 1 - q) ↔ k = p + q := by
    omega
  simp only [hcp, hcq, hsign, hiff]

private lemma P_diff_eq (r j : ℕ) :
    (1 - X ^ 2) * Polynomial.derivative (P r j) =
    (C (2 * ((r : ℤ) - j)) - C (2 * ((r : ℤ) + j)) * X) * P r j := by
  unfold P
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
  have hd1 : Polynomial.derivative (1 + X : Polynomial ℤ) = 1 := by simp
  have hd2 : Polynomial.derivative (X - 1 : Polynomial ℤ) = 1 := by simp
  rw [hd1, hd2, mul_one, mul_one]
  cases r with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      have hB : (1 - X ^ 2) * (C ((2 * (j + 1) : ℕ) : ℤ) * (X - 1) ^ (2 * (j + 1) - 1)) =
          -C (2 * ((j : ℤ) + 1)) * (1 + X) * (X - 1) ^ (2 * (j + 1)) := by
        rw [show C ((2 * (j + 1) : ℕ) : ℤ) = C (2 * ((j : ℤ) + 1)) by push_cast; rfl]
        conv_rhs => rw [show 2 * (j + 1) = (2 * (j + 1) - 1) + 1 by omega, pow_succ]
        ring
      simp only [Nat.cast_zero, mul_zero, Nat.zero_sub, pow_zero, one_mul, zero_mul, zero_add,
        zero_sub, map_zero]
      rw [hB]
      have hC : C (2 * -((j : ℤ) + 1)) - C (2 * ((j : ℤ) + 1)) * X =
          -C (2 * ((j : ℤ) + 1)) * (1 + X) := by
        rw [mul_neg, map_neg]; ring
      push_cast
      rw [hC]
  | succ r =>
    cases j with
    | zero =>
      have hA : (1 - X ^ 2) * (C ((2 * (r + 1) : ℕ) : ℤ) * (1 + X) ^ (2 * (r + 1) - 1)) =
          C (2 * ((r : ℤ) + 1)) * (1 - X) * (1 + X) ^ (2 * (r + 1)) := by
        rw [show C ((2 * (r + 1) : ℕ) : ℤ) = C (2 * ((r : ℤ) + 1)) by push_cast; rfl]
        conv_rhs => rw [show 2 * (r + 1) = (2 * (r + 1) - 1) + 1 by omega, pow_succ]
        ring
      simp only [Nat.cast_zero, mul_zero, Nat.zero_sub, pow_zero, mul_one, zero_mul, add_zero,
        sub_zero, map_zero]
      rw [hA]
      have hC : C (2 * ((r : ℤ) + 1)) - C (2 * ((r : ℤ) + 1)) * X =
          C (2 * ((r : ℤ) + 1)) * (1 - X) := by ring
      push_cast
      rw [hC]
    | succ j =>
      have hA : (1 - X ^ 2) * (C ((2 * (r + 1) : ℕ) : ℤ) * (1 + X) ^ (2 * (r + 1) - 1) * (X - 1) ^ (2 * (j + 1))) =
          C (2 * ((r : ℤ) + 1)) * (1 - X) * ((1 + X) ^ (2 * (r + 1)) * (X - 1) ^ (2 * (j + 1))) := by
        rw [show C ((2 * (r + 1) : ℕ) : ℤ) = C (2 * ((r : ℤ) + 1)) by push_cast; rfl]
        conv_rhs => rw [show 2 * (r + 1) = (2 * (r + 1) - 1) + 1 by omega, pow_succ]
        ring
      have hB : (1 - X ^ 2) * ((1 + X) ^ (2 * (r + 1)) * (C ((2 * (j + 1) : ℕ) : ℤ) * (X - 1) ^ (2 * (j + 1) - 1))) =
          -C (2 * ((j : ℤ) + 1)) * (1 + X) * ((1 + X) ^ (2 * (r + 1)) * (X - 1) ^ (2 * (j + 1))) := by
        rw [show C ((2 * (j + 1) : ℕ) : ℤ) = C (2 * ((j : ℤ) + 1)) by push_cast; rfl]
        conv_rhs => rw [show 2 * (j + 1) = (2 * (j + 1) - 1) + 1 by omega, pow_succ]
        ring
      rw [mul_add, hA, hB]
      have hC : C (2 * ((r : ℤ) + 1)) * (1 - X) + -C (2 * ((j : ℤ) + 1)) * (1 + X) =
          C (2 * (((r + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) -
            C (2 * (((r + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) * X := by
        push_cast
        rw [show 2 * ((r : ℤ) + 1 - ((j : ℤ) + 1)) = 2 * ((r : ℤ) + 1) - 2 * ((j : ℤ) + 1) by ring,
          show 2 * ((r : ℤ) + 1 + ((j : ℤ) + 1)) = 2 * ((r : ℤ) + 1) + 2 * ((j : ℤ) + 1) by ring,
          map_sub, map_add]
        ring
      calc C (2 * ((r : ℤ) + 1)) * (1 - X) * ((1 + X) ^ (2 * (r + 1)) * (X - 1) ^ (2 * (j + 1))) +
            -C (2 * ((j : ℤ) + 1)) * (1 + X) * ((1 + X) ^ (2 * (r + 1)) * (X - 1) ^ (2 * (j + 1)))
          = (C (2 * ((r : ℤ) + 1)) * (1 - X) + -C (2 * ((j : ℤ) + 1)) * (1 + X)) *
              ((1 + X) ^ (2 * (r + 1)) * (X - 1) ^ (2 * (j + 1))) := by ring
        _ = _ := by rw [hC]

private lemma P_middle_rec (r j : ℕ) :
    ((r + j + 1 : ℕ) : ℤ) * (P (r + 1) j).coeff (r + j + 1) =
    (2 * (2 * r + 1 : ℕ) : ℤ) * (P r j).coeff (r + j) := by
  set m := r + j
  have hstep : P (r + 1) j = (1 + 2 * X + X ^ 2) * P r j := by
    unfold P
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    ring
  have hcoeff_step : (P (r + 1) j).coeff (m + 1) =
      (P r j).coeff (m + 1) + 2 * (P r j).coeff m + (if m = 0 then 0 else (P r j).coeff (m - 1)) := by
    rw [hstep]
    have hmul : (1 + 2 * X + X ^ 2) * P r j = P r j + 2 * (X * P r j) + X ^ 2 * P r j := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_mul]
    congr 1
    cases m with
    | zero =>
      simp [Polynomial.coeff_X_pow_mul']
    | succ m' =>
      simp [Polynomial.coeff_X_pow_mul']
  -- Extract coeff m from P_diff_eq r j
  have hdiff := congrArg (fun p => p.coeff m) (P_diff_eq r j)
  have hL : ((1 - X ^ 2) * Polynomial.derivative (P r j)).coeff m =
      (m + 1 : ℤ) * (P r j).coeff (m + 1) -
        (if m = 0 then 0 else (m - 1 : ℤ) * (P r j).coeff (m - 1)) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative]
    congr 1
    · push_cast; ring
    · cases m with
      | zero =>
        simp [Polynomial.coeff_X_pow_mul']
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_X_pow_mul',
          show ¬ (2 ≤ m' + 1) ↔ m' = 0 by omega]
        cases m' with
        | zero => simp
        | succ m'' =>
          simp only [show 2 ≤ m'' + 1 + 1 by omega, ↓reduceIte,
            show m'' + 1 + 1 - 2 = m'' by omega, Polynomial.coeff_derivative]
          push_cast
          ring
  have hR : ((C (2 * ((r : ℤ) - j)) - C (2 * ((r : ℤ) + j)) * X) * P r j).coeff m =
      2 * ((r : ℤ) - j) * (P r j).coeff m -
        2 * ((r : ℤ) + j) * (if m = 0 then 0 else (P r j).coeff (m - 1)) := by
    have hmul : (C (2 * ((r : ℤ) - j)) - C (2 * ((r : ℤ) + j)) * X) * P r j =
        C (2 * ((r : ℤ) - j)) * P r j - C (2 * ((r : ℤ) + j)) * (X * P r j) := by ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 1
    cases m with
    | zero => simp [Polynomial.coeff_X_mul_zero]
    | succ m' => simp [Polynomial.coeff_X_mul]
  rw [hL, hR] at hdiff
  by_cases hm0 : m = 0
  · have hr0 : r = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hr0; subst hj0
    have hP1 : P 1 0 = 1 + 2 * X + X ^ 2 := by unfold P; ring
    have hP0 : P 0 0 = 1 := by unfold P; ring
    rw [hP1, hP0]
    simp [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · have hpal : (P r j).coeff (m + 1) = (P r j).coeff (m - 1) := by
      have h := P_palindromic r j (m - 1) (by omega)
      rw [show 2 * (r + j) - (m - 1) = m + 1 by omega] at h
      exact h
    simp only [hm0, ↓reduceIte] at hcoeff_step hdiff
    rw [hpal] at hcoeff_step hdiff
    have hm_eq : (m : ℤ) = (r : ℤ) + (j : ℤ) := by omega
    rw [hm_eq] at hdiff
    change ((m + 1 : ℕ) : ℤ) * (P (r + 1) j).coeff (m + 1) =
      (2 * (2 * r + 1 : ℕ) : ℤ) * (P r j).coeff m
    push_cast
    rw [hm_eq]
    linear_combination ((r : ℤ) + (j : ℤ) + 1) * hcoeff_step + hdiff

private lemma P_middle_closed (r j : ℕ) :
    ((r.factorial * j.factorial * (r + j).factorial : ℕ) : ℤ) * (P r j).coeff (r + j) =
    (-1 : ℤ) ^ j * (((2 * r).factorial * (2 * j).factorial : ℕ) : ℤ) := by
  induction r with
  | zero =>
    simp only [Nat.factorial_zero, one_mul, zero_add, mul_zero]
    unfold P
    simp only [mul_zero, pow_zero, one_mul]
    rw [sub_eq_add_neg, add_pow, Polynomial.finset_sum_coeff]
    have hcoeff : ∀ k ∈ Finset.range (2 * j + 1),
        (X ^ k * (-1 : Polynomial ℤ) ^ (2 * j - k) * (((2 * j).choose k : ℕ) : Polynomial ℤ)).coeff j =
        if k = j then (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) else 0 := by
      intro k _
      rw [show (-1 : Polynomial ℤ) = C (-1 : ℤ) by simp, ← map_pow,
        show (((2 * j).choose k : ℕ) : Polynomial ℤ) = C (((2 * j).choose k) : ℤ) by simp,
        show X ^ k * C ((-1 : ℤ) ^ (2 * j - k)) * C (((2 * j).choose k) : ℤ) =
          C ((-1 : ℤ) ^ (2 * j - k) * ((2 * j).choose k : ℤ)) * X ^ k by
            rw [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow]
      by_cases hkj : k = j
      · subst hkj
        simp [show 2 * k - k = k by omega]
      · simp [hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
    have hj_mem : j ∈ Finset.range (2 * j + 1) := Finset.mem_range.mpr (by omega)
    simp only [hj_mem, ↓reduceIte]
    have hch := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at hch
    have hchZ : ((2 * j).choose j : ℤ) * (j.factorial : ℤ) * (j.factorial : ℤ) =
        ((2 * j).factorial : ℤ) := by exact_mod_cast hch
    push_cast
    linear_combination (-1 : ℤ) ^ j * hchZ
  | succ r ih =>
    have hrec := P_middle_rec r j
    have hfac1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
    have hfac2 : (r + 1 + j).factorial = (r + j + 1) * (r + j).factorial := by
      rw [show r + 1 + j = (r + j) + 1 by omega, Nat.factorial_succ]
    have hfac3 : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    rw [show r + 1 + j = r + j + 1 by omega]
    rw [hfac1, show (r + j + 1).factorial = (r + j + 1) * (r + j).factorial from
      Nat.factorial_succ (r + j), hfac3]
    push_cast
    calc ((r : ℤ) + 1) * (r.factorial : ℤ) * (j.factorial : ℤ) *
          (((r : ℤ) + j + 1) * ((r + j).factorial : ℤ)) * (P (r + 1) j).coeff (r + j + 1)
        = ((r : ℤ) + 1) * ((r.factorial : ℤ) * (j.factorial : ℤ) * ((r + j).factorial : ℤ)) *
            (((r + j + 1 : ℕ) : ℤ) * (P (r + 1) j).coeff (r + j + 1)) := by push_cast; ring
      _ = ((r : ℤ) + 1) * ((r.factorial : ℤ) * (j.factorial : ℤ) * ((r + j).factorial : ℤ)) *
            ((2 * (2 * r + 1 : ℕ) : ℤ) * (P r j).coeff (r + j)) := by rw [hrec]
      _ = (2 * ((r : ℤ) + 1)) * (2 * (r : ℤ) + 1) *
            (((r.factorial * j.factorial * (r + j).factorial : ℕ) : ℤ) *
              (P r j).coeff (r + j)) := by push_cast; ring
      _ = (2 * ((r : ℤ) + 1)) * (2 * (r : ℤ) + 1) *
            ((-1 : ℤ) ^ j * (((2 * r).factorial * (2 * j).factorial : ℕ) : ℤ)) := by rw [ih]
      _ = (-1 : ℤ) ^ j * ((2 * (r : ℤ) + 2) * (2 * (r : ℤ) + 1) * ((2 * r).factorial : ℤ) *
            ((2 * j).factorial : ℤ)) := by push_cast; ring

private lemma term_eq (n j : ℕ) (hj : j ≤ n) :
    ((2 * n - j).choose j : ℤ) * ((1 + X : Polynomial ℤ) ^ (2 * n - 2 * j) * (X - 1) ^ (2 * j)).coeff n =
    (-1 : ℤ) ^ j * (((2 * j).choose j : ℤ) * ((2 * n - j).choose (n - j) : ℤ)) := by
  set r := n - j
  have hn : r + j = n := Nat.sub_add_cancel hj
  have h2r : 2 * n - 2 * j = 2 * r := by omega
  have h2nj : 2 * n - j = 2 * r + j := by omega
  rw [h2r, h2nj, ← hn]
  change ((2 * r + j).choose j : ℤ) * (P r j).coeff (r + j) =
    (-1 : ℤ) ^ j * (((2 * j).choose j : ℤ) * ((2 * r + j).choose r : ℤ))
  have hpos : (0 : ℤ) < (r.factorial * j.factorial * (r + j).factorial *
      (2 * r).factorial * j.factorial : ℤ) := by
    positivity
  apply mul_left_cancel₀ (ne_of_gt hpos)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * r + j by omega)
  rw [show 2 * r + j - j = 2 * r by omega] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r + j by omega)
  rw [show 2 * r + j - r = r + j by omega] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  rw [show 2 * j - j = j by omega] at hc3
  have hc1Z : ((2 * r + j).choose j : ℤ) * (j.factorial : ℤ) * ((2 * r).factorial : ℤ) =
      ((2 * r + j).factorial : ℤ) := by exact_mod_cast hc1
  have hc2Z : ((2 * r + j).choose r : ℤ) * (r.factorial : ℤ) * ((r + j).factorial : ℤ) =
      ((2 * r + j).factorial : ℤ) := by exact_mod_cast hc2
  have hc3Z : ((2 * j).choose j : ℤ) * (j.factorial : ℤ) * (j.factorial : ℤ) =
      ((2 * j).factorial : ℤ) := by exact_mod_cast hc3
  have hP := P_middle_closed r j
  push_cast at hP ⊢
  calc (r.factorial : ℤ) * (j.factorial : ℤ) * ((r + j).factorial : ℤ) *
        ((2 * r).factorial : ℤ) * (j.factorial : ℤ) *
        (((2 * r + j).choose j : ℤ) * (P r j).coeff (r + j))
      = (((2 * r + j).choose j : ℤ) * (j.factorial : ℤ) * ((2 * r).factorial : ℤ)) *
          ((r.factorial : ℤ) * (j.factorial : ℤ) * ((r + j).factorial : ℤ) *
            (P r j).coeff (r + j)) := by ring
    _ = ((2 * r + j).factorial : ℤ) *
          ((-1 : ℤ) ^ j * (((2 * r).factorial : ℤ) * ((2 * j).factorial : ℤ))) := by
            rw [hc1Z, hP]
    _ = (-1 : ℤ) ^ j * ((2 * r).factorial : ℤ) *
          (((2 * j).choose j : ℤ) * (j.factorial : ℤ) * (j.factorial : ℤ)) *
          (((2 * r + j).choose r : ℤ) * (r.factorial : ℤ) * ((r + j).factorial : ℤ)) := by
            rw [hc2Z, hc3Z]; ring
    _ = (r.factorial : ℤ) * (j.factorial : ℤ) * ((r + j).factorial : ℤ) *
          ((2 * r).factorial : ℤ) * (j.factorial : ℤ) *
          ((-1 : ℤ) ^ j * (((2 * j).choose j : ℤ) * ((2 * r + j).choose r : ℤ))) := by ring

private lemma main_proof : ∀ n : ℕ, 1 ≤ n → a n = T n n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [T_eq_h_coeff (m + m) m m rfl]
  unfold a h
  rw [Polynomial.finset_sum_coeff, show m + m = 2 * m by omega,
    show 2 * m / 2 = m by omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : 2 * (m + 1) - j - 2 = 2 * m - j := by omega
  have h2 : m + 1 - j - 1 = m - j := by omega
  rw [h1, h2, mul_assoc, Polynomial.coeff_C_mul]
  exact (term_eq m j (by omega)).symm

end OMA.S_oeis_a112521

theorem OMA.solution : type_of% @OMA.S_oeis_a112521.main :=
  OMA.S_oeis_a112521.main_proof
