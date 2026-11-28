import OMAStatements.S_oeis_a188474
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Combinatorics.Enumerative.Catalan

namespace OMA.P_oeis_a188474

open OMA.S_oeis_a188474 PowerSeries

private lemma catalan_eq_mathlib (k : ℕ) : OMA.S_oeis_a188474.catalan k = _root_.catalan k := by
  unfold OMA.S_oeis_a188474.catalan
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

private noncomputable def C_ps : PowerSeries ℚ :=
  PowerSeries.mk fun k => (OMA.S_oeis_a188474.catalan k : ℚ)

private lemma C_ps_eq : C_ps = 1 + PowerSeries.X * C_ps ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [C_ps, OMA.S_oeis_a188474.catalan]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i C_ps * PowerSeries.coeff j C_ps)]
    simp only [C_ps, PowerSeries.coeff_mk, catalan_eq_mathlib]
    rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => _root_.catalan i * _root_.catalan j)]
    simp [Nat.cast_sum, Nat.cast_mul]

private noncomputable def ballotPS : ℕ → PowerSeries ℚ
  | 0 => 1
  | r + 1 =>
      PowerSeries.mk fun k =>
        (((r + 1 : ℕ) : ℚ) / ((2 * k + r + 1 : ℕ) : ℚ)) *
          (((2 * k + r + 1).choose k : ℕ) : ℚ)

private lemma ballotPS_one : ballotPS 1 = C_ps := by
  ext k
  simp only [ballotPS, C_ps, PowerSeries.coeff_mk, OMA.S_oeis_a188474.catalan]
  have hrel : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have h := Nat.add_one_mul_choose_eq (2 * k) k
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
      congr 1; omega
    rw [hsym] at h
    linarith
  have hdiv : (k + 1) ∣ (2 * k).choose k := by
    have hcop : Nat.Coprime (k + 1) (2 * k + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (k + 1) (2 * k + 1) ∣ 2 * (k + 1) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      have h2 : Nat.gcd (k + 1) (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (k + 1) (2 * k + 1) ∣ 2 * (k + 1) - (2 * k + 1) := Nat.dvd_sub h1 h2
      rw [show 2 * (k + 1) - (2 * k + 1) = 1 by omega] at h3
      exact Nat.eq_one_of_dvd_one h3
    exact hcop.dvd_of_dvd_mul_left ⟨(2 * k + 1).choose k, by linarith⟩
  have hcast : (((2 * k).choose k / (k + 1) : ℕ) : ℚ) =
      (((2 * k).choose k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_div hdiv (by positivity)]
  rw [hcast]
  have hrelQ : (((2 * k + 1).choose k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((2 * k + 1 : ℕ) : ℚ) * (((2 * k).choose k : ℕ) : ℚ) := by
    exact_mod_cast hrel
  have hne1 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show 2 * k + 0 + 1 = 2 * k + 1 by omega]
  field_simp [hne1, hne2]
  push_cast at hrelQ ⊢
  linarith

private lemma ballotPS_rec (r : ℕ) (hr : 1 ≤ r) :
    ballotPS r = ballotPS (r - 1) + PowerSeries.X * ballotPS (r + 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ext k
  cases k with
  | zero =>
    cases r' with
    | zero => simp [ballotPS]
    | succ r'' =>
      simp only [ballotPS, map_add, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_mk,
        mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [div_self (by positivity), div_self (by positivity)]
  | succ k =>
    rw [map_add, PowerSeries.coeff_succ_X_mul]
    cases r' with
    | zero =>
      simp only [ballotPS, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
        PowerSeries.coeff_mk]
      have h1 : 2 * (k + 1) + 0 + 1 = 2 * k + 3 := by omega
      have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [h1, h2]
      have hch : (2 * k + 3).choose (k + 1) * (k + 1) = (2 * k + 3) * (2 * k + 2).choose k := by
        have h := Nat.add_one_mul_choose_eq (2 * k + 2) k
        linarith
      have hchQ : (((2 * k + 3).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          ((2 * k + 3 : ℕ) : ℚ) * (((2 * k + 2).choose k : ℕ) : ℚ) := by
        exact_mod_cast hch
      have hne1 : ((2 * k + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((2 * k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      push_cast at hchQ ⊢
      linarith
    | succ r'' =>
      simp only [ballotPS, PowerSeries.coeff_mk]
      set N := 2 * k + r'' + 3
      have hN1 : 2 * (k + 1) + (r'' + 1) + 1 = N + 1 := by dsimp only [N]; omega
      have hN2 : 2 * (k + 1) + r'' + 1 = N := by dsimp only [N]; omega
      have hN3 : 2 * k + (r'' + 1 + 1) + 1 = N := by dsimp only [N]; omega
      rw [hN1, hN2, hN3]
      have hch1 : (N + 1).choose (k + 1) * (k + 1) = (N + 1) * N.choose k := by
        have h := Nat.add_one_mul_choose_eq N k
        linarith
      have hch2 : N.choose (k + 1) * (k + 1) = (N - k) * N.choose k := by
        have h := Nat.choose_succ_right_eq N k
        linarith
      have hN_ge : k ≤ N := by dsimp only [N]; omega
      have hch1Q : (((N + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          ((N + 1 : ℕ) : ℚ) * ((N.choose k : ℕ) : ℚ) := by exact_mod_cast hch1
      have hch2Q : ((N.choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          ((N - k : ℕ) : ℚ) * ((N.choose k : ℕ) : ℚ) := by exact_mod_cast hch2
      have hNsub : ((N - k : ℕ) : ℚ) = (N : ℚ) - (k : ℚ) := by
        rw [Nat.cast_sub hN_ge]
      rw [hNsub] at hch2Q
      have hne1 : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((N : ℕ) : ℚ) ≠ 0 := by positivity
      have hne3 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hNval : (N : ℚ) = 2 * (k : ℚ) + (r'' : ℚ) + 3 := by dsimp only [N]; push_cast; ring
      field_simp [hne1, hne2]
      apply mul_right_cancel₀ hne3
      push_cast at hch1Q hch2Q ⊢
      linear_combination (r'' + 2 : ℚ) * N * hch1Q - (r'' + 1 : ℚ) * (N + 1) * hch2Q +
        ((N.choose k : ℕ) : ℚ) * ((N : ℚ) + 1) * hNval

private lemma X_mul_cancel {f g : PowerSeries ℚ} (h : PowerSeries.X * f = PowerSeries.X * g) :
    f = g := by
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using h1

private lemma ballotPS_eq_C_pow (r : ℕ) : ballotPS r = C_ps ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [ballotPS]
    | 1 => simpa using ballotPS_one
    | r' + 2 =>
      have h1 := ballotPS_rec (r' + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have h2 : C_ps ^ (r' + 1) = C_ps ^ r' + PowerSeries.X * C_ps ^ (r' + 2) := by
        calc
          C_ps ^ (r' + 1) = C_ps ^ r' * C_ps := by rw [pow_succ]
          _ = C_ps ^ r' * (1 + PowerSeries.X * C_ps ^ 2) := by rw [← C_ps_eq]
          _ = C_ps ^ r' + PowerSeries.X * C_ps ^ (r' + 2) := by rw [mul_add, mul_one]; ring
      rw [ih (r' + 1) (by omega), ih r' (by omega)] at h1
      have hX : PowerSeries.X * ballotPS (r' + 2) = PowerSeries.X * C_ps ^ (r' + 2) := by
        linear_combination -h1 + h2
      exact X_mul_cancel hX

private lemma row_sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T n k =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
          ((Nat.choose (2 * (n + 2 - j)) (n + 2) : ℕ) : ℚ) *
          (2 : ℚ) ^ (j - 1) := by
  unfold T
  have hext : ∀ k ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc 1 (n - k + 1),
        ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
          ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
          ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) *
          (2 : ℚ) ^ (j - 1) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
          ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
          ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) *
          (2 : ℚ) ^ (j - 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
    intro j hj hjnot
    rw [Finset.mem_Icc] at hj hjnot
    have hlt : n + 2 - j < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  set m := n + 2 - j
  have hm_lt : m < n + 2 := by dsimp only [m]; omega
  have hfactor :
      ∑ k ∈ Finset.range (n + 1),
        ((j : ℚ) / (m : ℚ)) * ((m.choose (n - k + 1) : ℕ) : ℚ) *
          ((m.choose (k + 1) : ℕ) : ℚ) * (2 : ℚ) ^ (j - 1) =
      ((j : ℚ) / (m : ℚ)) * (2 : ℚ) ^ (j - 1) *
        ((∑ k ∈ Finset.range (n + 1), m.choose (n - k + 1) * m.choose (k + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul]; ring
  rw [hfactor]
  have hvan : ∑ k ∈ Finset.range (n + 1), m.choose (n - k + 1) * m.choose (k + 1) =
      (2 * m).choose (n + 2) := by
    have h := Nat.add_choose_eq m m (n + 2)
    rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => m.choose a * m.choose b)] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, mul_one, one_mul] at h
    rw [Nat.choose_eq_zero_of_lt hm_lt, add_zero, add_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 2 - (k + 1) = n - k + 1 by omega, mul_comm]
  rw [hvan]
  ring

private lemma row_sum_eq_ballot_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T n k =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (2 : ℚ) ^ j * PowerSeries.coeff (n - 2 * j) (C_ps ^ (2 * (j + 1))) := by
  rw [row_sum_eq]
  have hshift :
      ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
          ((Nat.choose (2 * (n + 2 - j)) (n + 2) : ℕ) : ℚ) *
          (2 : ℚ) ^ (j - 1) =
      ∑ j ∈ Finset.range (n + 1),
        (((j + 1 : ℕ) : ℚ) / ((n + 1 - j : ℕ) : ℚ)) *
          ((Nat.choose (2 * (n + 1 - j)) (n + 2) : ℕ) : ℚ) *
          (2 : ℚ) ^ j := by
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp only at h; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 : j - 1 + 1 = j := by omega
      have h2 : n + 1 - (j - 1) = n + 2 - j := by omega
      rw [h1, h2]
  rw [hshift]
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [← ballotPS_eq_C_pow (2 * (j + 1))]
    have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2j, ballotPS, PowerSeries.coeff_mk]
    have hidx : 2 * (n - 2 * j) + (2 * j + 1) + 1 = 2 * (n + 1 - j) := by omega
    rw [hidx]
    have hsym : (2 * (n + 1 - j)).choose (n - 2 * j) = (2 * (n + 1 - j)).choose (n + 2) := by
      have h1 : n + 2 ≤ 2 * (n + 1 - j) := by omega
      rw [← Nat.choose_symm h1]
      congr 1; omega
    rw [hsym]
    have hfrac : (((2 * j + 1 + 1 : ℕ) : ℚ) / ((2 * (n + 1 - j) : ℕ) : ℚ)) =
        (((j + 1 : ℕ) : ℚ) / ((n + 1 - j : ℕ) : ℚ)) := by
      have hpos : 0 < n + 1 - j := by omega
      have hne : ((n + 1 - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
      push_cast; field_simp [hne]; ring
    rw [hfrac]; ring
  · intro j hj hjnot
    rw [Finset.mem_range] at hj hjnot
    have hlt : 2 * (n + 1 - j) < n + 2 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private theorem proof : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), T n k = (A137398 (n + 2) : ℚ) := by
  set R_ps : PowerSeries ℚ := PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), T n k
  set B_ps : PowerSeries ℚ := PowerSeries.mk fun n => (A137398 (n + 2) : ℚ)
  have hR_eq : R_ps * (1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2) = C_ps ^ 2 := by
    ext n
    rw [mul_sub, mul_one, map_sub]
    have hcoeff_R : PowerSeries.coeff n R_ps =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (2 : ℚ) ^ j * PowerSeries.coeff (n - 2 * j) (C_ps ^ (2 * (j + 1))) := by
      simp only [R_ps, PowerSeries.coeff_mk, row_sum_eq_ballot_sum]
    have hcoeff_shift : PowerSeries.coeff n (R_ps * (2 * PowerSeries.X ^ 2 * C_ps ^ 2)) =
        if 2 ≤ n then
          2 * PowerSeries.coeff (n - 2) (R_ps * C_ps ^ 2)
        else 0 := by
      rw [show R_ps * (2 * PowerSeries.X ^ 2 * C_ps ^ 2) =
          PowerSeries.C (2 : ℚ) * (PowerSeries.X ^ 2 * (R_ps * C_ps ^ 2)) by
            simp [map_ofNat]; ring]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hcoeff_shift]
    cases n with
    | zero =>
      simp [hcoeff_R]
    | succ n' =>
      cases n' with
      | zero =>
        simp [hcoeff_R]
      | succ m =>
        rw [if_pos (by omega), show m + 2 - 2 = m by omega]
        have hconv : PowerSeries.coeff m (R_ps * C_ps ^ 2) =
            ∑ j ∈ Finset.range (m / 2 + 1),
              (2 : ℚ) ^ j * PowerSeries.coeff (m - 2 * j) (C_ps ^ (2 * (j + 2))) := by
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => PowerSeries.coeff a R_ps * PowerSeries.coeff b (C_ps ^ 2))]
          have hsub : ∀ a ∈ Finset.range (m + 1),
              PowerSeries.coeff a R_ps * PowerSeries.coeff (m - a) (C_ps ^ 2) =
              ∑ j ∈ Finset.range (m / 2 + 1),
                (if 2 * j ≤ a then (2 : ℚ) ^ j * PowerSeries.coeff (a - 2 * j) (C_ps ^ (2 * (j + 1)))
                  else 0) * PowerSeries.coeff (m - a) (C_ps ^ 2) := by
            intro a ha
            have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [← Finset.sum_mul]
            congr 1
            simp only [R_ps, PowerSeries.coeff_mk, row_sum_eq_ballot_sum]
            rw [← Finset.sum_filter]
            have hf : (Finset.range (m / 2 + 1)).filter (fun j => 2 * j ≤ a) =
                Finset.range (a / 2 + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf]
          rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : 2 * j ≤ m := by have := Finset.mem_range.mp hj; omega
          have hfilt : ∑ a ∈ Finset.range (m + 1),
              (if 2 * j ≤ a then (2 : ℚ) ^ j * PowerSeries.coeff (a - 2 * j) (C_ps ^ (2 * (j + 1)))
                else 0) * PowerSeries.coeff (m - a) (C_ps ^ 2) =
              (2 : ℚ) ^ j * ∑ a ∈ Finset.Icc (2 * j) m,
                PowerSeries.coeff (a - 2 * j) (C_ps ^ (2 * (j + 1))) *
                  PowerSeries.coeff (m - a) (C_ps ^ 2) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_filter_of_ne (p := fun a => 2 * j ≤ a) (fun a _ hne => by
              by_contra h; rw [if_neg h, zero_mul] at hne; exact hne rfl)]
            have hI : (Finset.range (m + 1)).filter (fun a => 2 * j ≤ a) = Finset.Icc (2 * j) m := by
              ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hI]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_Icc] at ha
            rw [if_pos ha.1]; ring
          rw [hfilt]
          congr 1
          have hpow : C_ps ^ (2 * (j + 2)) = C_ps ^ (2 * (j + 1)) * C_ps ^ 2 := by
            rw [show 2 * (j + 2) = 2 * (j + 1) + 2 by omega, pow_add]
          rw [hpow, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun u v => PowerSeries.coeff u (C_ps ^ (2 * (j + 1))) * PowerSeries.coeff v (C_ps ^ 2))]
          refine Finset.sum_nbij (fun a => a - 2 * j) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂; dsimp only at h; omega
          · intro u hu; rw [Finset.mem_coe, Finset.mem_range] at hu
            refine ⟨u + 2 * j, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro a ha
            rw [Finset.mem_Icc] at ha
            rw [show m - 2 * j - (a - 2 * j) = m - a by omega]
        rw [hconv, hcoeff_R]
        have hdiv : (m + 2) / 2 + 1 = (m / 2 + 1) + 1 := by omega
        rw [hdiv, Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, zero_add]
        have htail : ∑ x ∈ Finset.range (m / 2 + 1),
            (2 : ℚ) ^ (x + 1) * PowerSeries.coeff (m + 2 - 2 * (x + 1)) (C_ps ^ (2 * (x + 1 + 1))) =
            ∑ j ∈ Finset.range (m / 2 + 1),
              2 * ((2 : ℚ) ^ j * PowerSeries.coeff (m - 2 * j) (C_ps ^ (2 * (j + 2)))) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show m + 2 - 2 * (x + 1) = m - 2 * x by omega, pow_succ]
          ring
        rw [htail]; ring
  have hQ_ident : (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) * C_ps ^ 2 =
      1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2 := by
    have hXC : PowerSeries.X * C_ps ^ 2 = C_ps - 1 := by
      linear_combination -C_ps_eq
    calc
      (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) * C_ps ^ 2
          = C_ps ^ 2 - (PowerSeries.X * C_ps ^ 2) - 2 * PowerSeries.X ^ 2 * C_ps ^ 2 -
              C_ps * (PowerSeries.X * C_ps ^ 2) := by ring
      _ = C_ps ^ 2 - (C_ps - 1) - 2 * PowerSeries.X ^ 2 * C_ps ^ 2 - C_ps * (C_ps - 1) := by
            rw [hXC]
      _ = 1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2 := by ring
  have hunit1 : IsUnit (1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2 : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]
  have hR_inv : R_ps * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) = 1 := by
    apply hunit1.mul_right_cancel
    calc
      R_ps * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) *
          (1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2)
          = (R_ps * (1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2)) *
              (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) := by ring
      _ = C_ps ^ 2 * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) := by
            rw [hR_eq]
      _ = 1 * (1 - 2 * PowerSeries.X ^ 2 * C_ps ^ 2) := by
            rw [mul_comm, hQ_ident, one_mul]
  have hB_inv : B_ps * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) = 1 := by
    ext n
    rw [show B_ps * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps) =
        B_ps - PowerSeries.X * B_ps - PowerSeries.C (2 : ℚ) * (PowerSeries.X ^ 2 * B_ps) -
          PowerSeries.X * (C_ps * B_ps) by simp [map_ofNat]; ring]
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero =>
      simp [B_ps, A137398]
    | succ n' =>
      cases n' with
      | zero =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k j => PowerSeries.coeff k C_ps * PowerSeries.coeff j B_ps),
          PowerSeries.coeff_one, if_neg (by omega), if_neg (by omega)]
        simp [B_ps, C_ps, A137398, OMA.S_oeis_a188474.catalan]
        norm_num
      | succ m =>
        rw [if_pos (by omega : 2 ≤ m + 2), show m + 2 - 2 = m by omega,
          PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul]
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k j => PowerSeries.coeff k C_ps * PowerSeries.coeff j B_ps)]
        rw [Finset.sum_range_succ']
        have hc0 : OMA.S_oeis_a188474.catalan 0 = 1 := by simp [OMA.S_oeis_a188474.catalan]
        simp only [B_ps, C_ps, PowerSeries.coeff_mk, hc0,
          Nat.cast_one, one_mul, Nat.sub_zero]
        have hrec : A137398 (m + 4) =
            2 * A137398 (m + 3) + 2 * A137398 (m + 2) +
              ∑ k ∈ Finset.Icc 1 (m + 1), OMA.S_oeis_a188474.catalan k * A137398 (m + 3 - k) := by
          conv_lhs => rw [A137398]
        have hsum_eq : ∑ x ∈ Finset.range (m + 1),
            (OMA.S_oeis_a188474.catalan (x + 1) : ℚ) * (A137398 (m + 1 - (x + 1) + 2) : ℚ) =
            ((∑ k ∈ Finset.Icc 1 (m + 1), OMA.S_oeis_a188474.catalan k * A137398 (m + 3 - k) : ℕ) : ℚ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_nbij (fun x => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
          · intro x₁ _ x₂ _ h; dsimp only at h; omega
          · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
            refine ⟨k - 1, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_range]; omega
          · intro x hx
            rw [Finset.mem_range] at hx
            rw [Nat.cast_mul, show m + 1 - (x + 1) + 2 = m + 3 - (x + 1) by omega]
        have hrecQ : (A137398 (m + 4) : ℚ) =
            2 * (A137398 (m + 3) : ℚ) + 2 * (A137398 (m + 2) : ℚ) +
              ((∑ k ∈ Finset.Icc 1 (m + 1), OMA.S_oeis_a188474.catalan k * A137398 (m + 3 - k) : ℕ) : ℚ) := by
          exact_mod_cast hrec
        rw [hsum_eq]
        simp only [Nat.add_assoc] at hrecQ ⊢
        linarith
  have hunit2 : IsUnit (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X * C_ps : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]
  have hRB : R_ps = B_ps := hunit2.mul_right_cancel (hR_inv.trans hB_inv.symm)
  intro n
  have h := congrArg (PowerSeries.coeff n) hRB
  simpa [R_ps, B_ps] using h

end OMA.P_oeis_a188474

theorem OMA.solution : type_of% @OMA.S_oeis_a188474.main := OMA.P_oeis_a188474.proof
