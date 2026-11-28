import OMAStatements.S_oeis_a010049

namespace OMA.P_oeis_a010049

open Polynomial OMA.S_oeis_a010049

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

private theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem phi_add_psi : phi + psi = 1 := by unfold phi psi; ring
private theorem phi_sub_psi : phi - psi = Real.sqrt 5 := by unfold phi psi; ring
private theorem phi_mul_psi : phi * psi = -1 := by unfold phi psi; nlinarith [sqrt5_sq]
private theorem phi_sq : phi ^ 2 = phi + 1 := by unfold phi; nlinarith [sqrt5_sq]
private theorem psi_sq : psi ^ 2 = psi + 1 := by unfold psi; nlinarith [sqrt5_sq]

private theorem fib_binet (n : ℕ) :
    (Nat.fib n : ℝ) * Real.sqrt 5 = phi ^ n - psi ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp [phi_sub_psi]
    | k + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih k (by omega), ih (k + 1) (by omega)]
      have h1 : phi ^ (k + 2) = phi ^ k * phi ^ 2 := pow_add phi k 2
      have h2 : psi ^ (k + 2) = psi ^ k * psi ^ 2 := pow_add psi k 2
      rw [h1, h2, phi_sq, psi_sq, pow_succ, pow_succ]
      ring

private theorem a_binet (n : ℕ) :
    5 * (a n : ℝ) * Real.sqrt 5 =
      (n : ℝ) * (phi ^ n - psi ^ n) * (1 - 0) * 0 +
      (n : ℝ) * Real.sqrt 5 * (if n = 0 then 0 else phi ^ (n - 1) + psi ^ (n - 1)) +
      3 * (phi ^ n - psi ^ n) := by
  simp only [sub_zero, mul_zero, zero_add]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a]
    | 1 => simp [a, phi_sub_psi]; ring
    | 2 =>
      simp only [a, Nat.cast_one, Nat.cast_ofNat, OfNat.ofNat_ne_zero, if_false,
        show 2 - 1 = 1 by norm_num, pow_one, phi_add_psi, phi_sq, psi_sq]
      have hsub : phi + 1 - (psi + 1) = Real.sqrt 5 := by linarith [phi_sub_psi]
      rw [hsub]; ring
    | k + 3 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have hf := fib_binet (k + 1)
      simp only [a, Nat.cast_add]
      have hrec : 5 * ((a (k + 2) : ℝ) + (a (k + 1) : ℝ) + (Nat.fib (k + 1) : ℝ)) * Real.sqrt 5 =
          5 * (a (k + 2) : ℝ) * Real.sqrt 5 + 5 * (a (k + 1) : ℝ) * Real.sqrt 5 +
            5 * ((Nat.fib (k + 1) : ℝ) * Real.sqrt 5) := by ring
      rw [hrec, h2, h1, hf]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, OfNat.ofNat_ne_zero, if_false,
        show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        show k + 1 - 1 = k by omega]
      have hp1 : phi ^ (k + 1) = phi ^ k * phi := pow_succ phi k
      have hp2 : phi ^ (k + 2) = phi ^ k * phi ^ 2 := pow_add phi k 2
      have hp3 : phi ^ (k + 3) = phi ^ k * phi ^ 3 := pow_add phi k 3
      have hq1 : psi ^ (k + 1) = psi ^ k * psi := pow_succ psi k
      have hq2 : psi ^ (k + 2) = psi ^ k * psi ^ 2 := pow_add psi k 2
      have hq3 : psi ^ (k + 3) = psi ^ k * psi ^ 3 := pow_add psi k 3
      have hp3' : phi ^ 3 = 2 * phi + 1 := by nlinarith [phi_sq]
      have hq3' : psi ^ 3 = 2 * psi + 1 := by nlinarith [psi_sq]
      rw [hp1, hp2, hp3, hq1, hq2, hq3, hp3', hq3', phi_sq, psi_sq]
      push_cast
      have h1_phi : (-phi - 2) * Real.sqrt 5 + 5 * phi = 0 := by
        unfold phi; linear_combination -(1 / 2 : ℝ) * sqrt5_sq
      have h2_psi : (-psi - 2) * Real.sqrt 5 - 5 * psi = 0 := by
        unfold psi; linear_combination (1 / 2 : ℝ) * sqrt5_sq
      linear_combination phi ^ k * h1_phi + psi ^ k * h2_psi

private theorem a_binet_C (n : ℕ) :
    5 * (Real.sqrt 5 : ℂ) * (a n : ℂ) =
      (n : ℂ) * (Real.sqrt 5 : ℂ) * (if n = 0 then 0 else (phi : ℂ) ^ (n - 1) + (psi : ℂ) ^ (n - 1)) +
      3 * ((phi : ℂ) ^ n - (psi : ℂ) ^ n) := by
  have hR := a_binet n
  simp only [sub_zero, mul_zero, zero_add] at hR
  have hC := congr_arg (fun x : ℝ => (x : ℂ)) hR
  split_ifs at hC ⊢ with h0
  · subst h0; simp [a]
  · push_cast at hC
    linear_combination hC

private theorem sum_choose_mul_pow (n : ℕ) (r z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * r ^ (n - k) * (-z) ^ k = (r - z) ^ n := by
  rw [sub_eq_add_neg, add_comm r (-z), add_pow]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem sum_choose_sub_mul_pow (n : ℕ) (hn : 1 ≤ n) (r z : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) * ((n - k : ℕ) : ℂ) *
        (if n - k = 0 then 0 else r ^ (n - k - 1)) * (-z) ^ k =
      (n : ℂ) * (r - z) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose (m + 1) k : ℂ) * ((m + 1 - k : ℕ) : ℂ) *
        (if m + 1 - k = 0 then 0 else r ^ (m + 1 - k - 1)) * (-z) ^ k =
      ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * r ^ (m - k) * (-z) ^ k) := by
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    rw [if_neg (by omega), show m + 1 - k - 1 = m - k by omega]
    have hch : Nat.choose (m + 1) k * (m + 1 - k) = (m + 1) * Nat.choose m k := by
      have h1 := Nat.add_one_mul_choose_eq m (m - k)
      have hs1 : m.choose (m - k) = m.choose k := Nat.choose_symm hkm
      have hs2 : (m + 1).choose (m - k + 1) = (m + 1).choose k := by
        rw [← Nat.choose_symm (show k ≤ m + 1 by omega)]
        congr 1; omega
      rw [hs1, hs2, show m - k + 1 = m + 1 - k by omega] at h1
      linarith
    have hchC : (Nat.choose (m + 1) k : ℂ) * ((m + 1 - k : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) := by exact_mod_cast hch
    calc (Nat.choose (m + 1) k : ℂ) * ((m + 1 - k : ℕ) : ℂ) * r ^ (m - k) * (-z) ^ k
        = (((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ)) * r ^ (m - k) * (-z) ^ k := by rw [hchC]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow]

private theorem F2neg_eval_formula (n : ℕ) (hn : 1 ≤ n) (z : ℂ) :
    5 * (Real.sqrt 5 : ℂ) * (F2neg n).eval z =
      ((n : ℂ) + 3) * ((phi : ℂ) - z) ^ n - (n : ℂ) * ((psi : ℂ) - z) * ((phi : ℂ) - z) ^ (n - 1) +
      (n : ℂ) * ((phi : ℂ) - z) * ((psi : ℂ) - z) ^ (n - 1) - ((n : ℂ) + 3) * ((psi : ℂ) - z) ^ n := by
  unfold F2neg
  rw [Polynomial.eval_finset_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      5 * (Real.sqrt 5 : ℂ) *
        (C ((Nat.choose n k : ℂ) * (a (n - k) : ℂ)) * (-X) ^ k).eval z =
      (Real.sqrt 5 : ℂ) *
        ((Nat.choose n k : ℂ) * ((n - k : ℕ) : ℂ) *
          (if n - k = 0 then 0 else (phi : ℂ) ^ (n - k - 1)) * (-z) ^ k) +
      (Real.sqrt 5 : ℂ) *
        ((Nat.choose n k : ℂ) * ((n - k : ℕ) : ℂ) *
          (if n - k = 0 then 0 else (psi : ℂ) ^ (n - k - 1)) * (-z) ^ k) +
      3 * ((Nat.choose n k : ℂ) * (phi : ℂ) ^ (n - k) * (-z) ^ k) -
      3 * ((Nat.choose n k : ℂ) * (psi : ℂ) ^ (n - k) * (-z) ^ k) := by
    intro k _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_X]
    have hb := a_binet_C (n - k)
    have hsplit : (if n - k = 0 then (0 : ℂ) else (phi : ℂ) ^ (n - k - 1) + (psi : ℂ) ^ (n - k - 1)) =
        (if n - k = 0 then 0 else (phi : ℂ) ^ (n - k - 1)) +
        (if n - k = 0 then 0 else (psi : ℂ) ^ (n - k - 1)) := by
      split_ifs <;> ring
    rw [hsplit] at hb
    linear_combination (Nat.choose n k : ℂ) * (-z) ^ k * hb
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_choose_sub_mul_pow n hn (phi : ℂ) z, sum_choose_sub_mul_pow n hn (psi : ℂ) z,
    sum_choose_mul_pow n (phi : ℂ) z, sum_choose_mul_pow n (psi : ℂ) z]
  have hdiff : (Real.sqrt 5 : ℂ) = ((phi : ℂ) - z) - ((psi : ℂ) - z) := by
    have h := congr_arg (fun x : ℝ => (x : ℂ)) phi_sub_psi
    push_cast at h
    linear_combination -h
  rw [hdiff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

private theorem normSq_mobius_diff (n : ℕ) (w : ℂ) :
    Complex.normSq (((n : ℂ) + 3) - (n : ℂ) * w) -
      Complex.normSq (((n : ℂ) + 3) * w - (n : ℂ)) =
    (6 * (n : ℝ) + 9) * (1 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem proof : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (F2neg n).eval z = 0 → z.re = 1 / 2 := by
  intro n hn z hz
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      exfalso
      have h1 : (F2neg 1).eval z = 1 := by
        simp [F2neg, Finset.sum_range_succ, a]
      rw [h1] at hz
      exact one_ne_zero hz
    | succ m' =>
      set N : ℕ := m' + 2
      have hform := F2neg_eval_formula N (by omega) z
      rw [hz, mul_zero] at hform
      set u : ℂ := (phi : ℂ) - z
      set v : ℂ := (psi : ℂ) - z
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hu_eq : u = (Real.sqrt 5 : ℂ) := by
          have h := congr_arg (fun x : ℝ => (x : ℂ)) phi_sub_psi
          push_cast at h
          have : u - v = (Real.sqrt 5 : ℂ) := by dsimp only [u, v]; linear_combination h
          rw [hv0, sub_zero] at this
          exact this
        rw [hv0] at hform
        have hpow1 : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
        have hpow2 : (0 : ℂ) ^ (N - 1) = 0 := zero_pow (by omega)
        rw [hpow1, hpow2] at hform
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at hform
        have hN3 : ((N : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : N + 3 ≠ 0)
        have hu_ne : u ≠ 0 := by
          rw [hu_eq]
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
        exact mul_ne_zero hN3 (pow_ne_zero N hu_ne) hform.symm
      set w : ℂ := u / v
      have hu_eq : u = w * v := (div_mul_cancel₀ u hv_ne).symm
      have hw_eq : w ^ (N - 1) * (((N : ℂ) + 3) * w - (N : ℂ)) = ((N : ℂ) + 3) - (N : ℂ) * w := by
        have hpowN : u ^ N = w ^ (N - 1) * w * v ^ N := by
          rw [hu_eq, mul_pow]
          conv_lhs => arg 1; rw [show N = (N - 1) + 1 by omega, pow_succ]
        have hpowN1 : u ^ (N - 1) = w ^ (N - 1) * v ^ (N - 1) := by
          rw [hu_eq, mul_pow]
        have hvN : v ^ N = v * v ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
        have hfact : (w ^ (N - 1) * (((N : ℂ) + 3) * w - (N : ℂ)) - (((N : ℂ) + 3) - (N : ℂ) * w)) *
            v ^ N = 0 := by
          have h1 : (w ^ (N - 1) * (((N : ℂ) + 3) * w - (N : ℂ)) - (((N : ℂ) + 3) - (N : ℂ) * w)) *
              v ^ N =
              ((N : ℂ) + 3) * u ^ N - (N : ℂ) * v * u ^ (N - 1) +
                (N : ℂ) * u * v ^ (N - 1) - ((N : ℂ) + 3) * v ^ N := by
            rw [hpowN, hpowN1, hu_eq, hvN]; ring
          rw [h1, ← hform]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right (pow_ne_zero N hv_ne))
      have hnorm_eq : Complex.normSq w ^ (N - 1) * Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) =
          Complex.normSq (((N : ℂ) + 3) - (N : ℂ) * w) := by
        have h := congr_arg Complex.normSq hw_eq
        simpa [map_mul, map_pow] using h
      have hmob := normSq_mobius_diff N w
      have hnorm_w_eq_one : Complex.normSq w = 1 := by
        by_contra hne
        have hN1 : 1 ≤ N - 1 := by omega
        have hpos_coeff : (0 : ℝ) < 6 * (N : ℝ) + 9 := by positivity
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow_le : Complex.normSq w ^ (N - 1) ≤ 1 :=
            pow_le_one₀ (Complex.normSq_nonneg w) hlt.le
          have hmob_pos : Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) <
              Complex.normSq (((N : ℂ) + 3) - (N : ℂ) * w) := by nlinarith
          have hle1 : Complex.normSq w ^ (N - 1) * Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) ≤
              Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) := by
            nlinarith [Complex.normSq_nonneg (((N : ℂ) + 3) * w - (N : ℂ))]
          linarith
        · have hpow_ge : 1 ≤ Complex.normSq w ^ (N - 1) :=
            one_le_pow₀ hgt.le
          have hmob_neg : Complex.normSq (((N : ℂ) + 3) - (N : ℂ) * w) <
              Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) := by nlinarith
          have hge1 : Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) ≤
              Complex.normSq w ^ (N - 1) * Complex.normSq (((N : ℂ) + 3) * w - (N : ℂ)) := by
            nlinarith [Complex.normSq_nonneg (((N : ℂ) + 3) * w - (N : ℂ))]
          linarith
      have huv_norm : Complex.normSq u = Complex.normSq v := by
        rw [hu_eq, map_mul, hnorm_w_eq_one, one_mul]
      dsimp only [u, v] at huv_norm
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im] at huv_norm
      have hdiff_eq : (phi - psi) * (phi + psi - 2 * z.re) = 0 := by linarith
      rw [phi_sub_psi, phi_add_psi] at hdiff_eq
      have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h12 : 1 - 2 * z.re = 0 := (mul_eq_zero.mp hdiff_eq).resolve_left hs5
      linarith

end OMA.P_oeis_a010049

theorem OMA.solution : type_of% @OMA.S_oeis_a010049.main := OMA.P_oeis_a010049.proof
