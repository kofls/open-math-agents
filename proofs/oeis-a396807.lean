import OMAStatements.S_oeis_a396807

namespace OMA.P_oeis_a396807

open PowerSeries
open OMA.S_oeis_a396807

private def B (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else c ^ (n - 1)

private lemma coeff_B_zero (c : ℤ) : coeff 0 (B c) = 0 := by
  simp [B]

private lemma coeff_B_pos (c : ℤ) {n : ℕ} (hn : 1 ≤ n) : coeff n (B c) = c ^ (n - 1) := by
  simp [B, show n ≠ 0 by omega]

private lemma one_sub_cX_mul_B (c : ℤ) :
    (1 - PowerSeries.C c * X) * B c = X := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_B_zero, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, mul_zero,
      sub_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_X]
    cases n with
    | zero =>
      simp [coeff_B_zero, coeff_B_pos]
    | succ m =>
      rw [if_neg (by omega), coeff_B_pos c (by omega), coeff_B_pos c (by omega)]
      simp only [Nat.add_sub_cancel, pow_succ']
      ring

private lemma coeff_pow_eq_zero_of_lt {G : PowerSeries ℤ} (hG0 : coeff 0 G = 0) :
    ∀ k n : ℕ, n < k → coeff n (G ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hG0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private lemma coeff_psComp_zero {F G : PowerSeries ℤ} :
    coeff 0 (psComp F G) = coeff 0 F := by
  simp [psComp]

private lemma psComp_B1_Bc (c : ℤ) : psComp (B 1) (B c) = B (c + 1) := by
  have h1 : (1 - B c) * psComp (B 1) (B c) = B c := by
    ext n
    have hps_trunc : ∀ m ≤ n, coeff m (psComp (B 1) (B c)) =
        coeff m (∑ k ∈ Finset.range (n + 1), PowerSeries.C (coeff k (B 1)) * (B c) ^ k) := by
      intro m hm
      rw [psComp, coeff_mk, map_sum]
      simp only [coeff_C_mul]
      refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1)) fun k hk hnot => ?_
      rw [Finset.mem_range] at hk hnot
      rw [coeff_pow_eq_zero_of_lt (coeff_B_zero c) k m (by omega), mul_zero]
    have hmul_eq : coeff n ((1 - B c) * psComp (B 1) (B c)) =
        coeff n ((1 - B c) * ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (coeff k (B 1)) * (B c) ^ k) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≤ n := by
        have := Finset.mem_antidiagonal.mp hx
        omega
      rw [hps_trunc x.2 hx2]
    rw [hmul_eq]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), PowerSeries.C (coeff k (B 1)) * (B c) ^ k =
        ∑ k ∈ Finset.range n, (B c) ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      rw [coeff_B_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_B_pos 1 (by omega), one_pow, map_one, one_mul]
    rw [hsum_eq]
    have htelescope : ∀ k : ℕ, (1 - B c) * ∑ i ∈ Finset.range k, (B c) ^ (i + 1) =
        B c - (B c) ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]
        have : (1 - B c) * (B c) ^ (m + 1) = (B c) ^ (m + 1) - (B c) ^ (m + 2) := by
          rw [pow_succ]; ring
        rw [this]; ring
    rw [htelescope n, map_sub, coeff_pow_eq_zero_of_lt (coeff_B_zero c) (n + 1) n (by omega), sub_zero]
  have h2 : (1 - PowerSeries.C (c + 1) * X) * psComp (B 1) (B c) =
      (1 - PowerSeries.C (c + 1) * X) * B (c + 1) := by
    rw [one_sub_cX_mul_B (c + 1)]
    have hfac : 1 - PowerSeries.C (c + 1) * X = (1 - PowerSeries.C c * X) * (1 - B c) := by
      rw [mul_sub, mul_one, one_sub_cX_mul_B c, map_add, map_one]
      ring
    rw [hfac, mul_assoc, h1, one_sub_cX_mul_B c]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hstep := congrArg (coeff n) h2
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at hstep
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul] at hstep
    cases n with
    | zero =>
      have hz1 : coeff 0 (X * psComp (B 1) (B c)) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      have hz2 : coeff 0 (X * B (c + 1)) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [hz1, hz2, mul_zero, sub_zero, sub_zero] at hstep
      exact hstep
    | succ m =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, ih m (by omega)] at hstep
      linarith

private lemma psIter_B1 (k : ℕ) : psIter (B 1) k = B (k : ℤ) := by
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp [psIter, coeff_B_zero]
    | succ n =>
      cases n with
      | zero => simp [psIter, coeff_B_pos]
      | succ n => simp [psIter, coeff_B_pos, coeff_X]
  | succ k ih =>
    rw [psIter, ih, psComp_B1_Bc]
    push_cast; rfl

private lemma dvd_coeff_mul_of_dvd {M : ℤ} {N : ℕ} {P Q : PowerSeries ℤ}
    (hP : ∀ j < N, M ∣ coeff j P) :
    ∀ j < N, M ∣ coeff j (P * Q) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have h1 : x.1 ≤ j := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  exact dvd_mul_of_dvd_left (hP x.1 (by omega)) _

private lemma dvd_coeff_pow_sub {M : ℤ} {N : ℕ} {U V : PowerSeries ℤ}
    (h : ∀ j < N, M ∣ coeff j (U - V)) (t : ℕ) :
    ∀ j < N, M ∣ coeff j (U ^ t - V ^ t) := by
  induction t with
  | zero => intro j _; simp
  | succ t ih =>
    intro j hj
    have heq : U ^ (t + 1) - V ^ (t + 1) = (U - V) * U ^ t + (U ^ t - V ^ t) * V := by ring
    rw [heq, map_add]
    exact dvd_add (dvd_coeff_mul_of_dvd h j hj) (dvd_coeff_mul_of_dvd ih j hj)

private lemma dvd_coeff_psComp_sub {M : ℤ} {N : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries ℤ}
    (hF : ∀ j < N, M ∣ coeff j (F₁ - F₂))
    (hG : ∀ j < N, M ∣ coeff j (G₁ - G₂)) :
    ∀ j < N, M ∣ coeff j (psComp F₁ G₁ - psComp F₂ G₂) := by
  intro j hj
  rw [map_sub, psComp, psComp, coeff_mk, coeff_mk, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k hk
  rw [Finset.mem_range] at hk
  have hsplit : coeff k F₁ * coeff j (G₁ ^ k) - coeff k F₂ * coeff j (G₂ ^ k) =
      (coeff k F₁ - coeff k F₂) * coeff j (G₁ ^ k) +
        coeff k F₂ * (coeff j (G₁ ^ k) - coeff j (G₂ ^ k)) := by ring
  rw [hsplit]
  apply dvd_add
  · have := hF k (by omega)
    rw [map_sub] at this
    exact dvd_mul_of_dvd_left this _
  · have := dvd_coeff_pow_sub hG k j hj
    rw [map_sub] at this
    exact dvd_mul_of_dvd_right this _

private lemma dvd_coeff_psIter_sub {M : ℤ} {N : ℕ} {A₁ A₂ : PowerSeries ℤ}
    (hA : ∀ j < N, M ∣ coeff j (A₁ - A₂)) (k : ℕ) :
    ∀ j < N, M ∣ coeff j (psIter A₁ k - psIter A₂ k) := by
  induction k with
  | zero => intro j _; simp [psIter]
  | succ k ih =>
    intro j hj
    exact dvd_coeff_psComp_sub hA ih j hj

private lemma ten_dvd_B_step (n : ℕ) :
    (10 : ℤ) ∣ coeff n ((X + B 5 * B 6) - B 1) := by
  set D : PowerSeries ℤ := 1 - PowerSeries.C (11 : ℤ) * X + PowerSeries.C (30 : ℤ) * X ^ 2
  have hD_fac : D = (1 - PowerSeries.C (5 : ℤ) * X) * (1 - PowerSeries.C (6 : ℤ) * X) := by
    dsimp only [D]
    have h5 : PowerSeries.C (5 : ℤ) = 5 := rfl
    have h6 : PowerSeries.C (6 : ℤ) = 6 := rfl
    have h11 : PowerSeries.C (11 : ℤ) = 11 := rfl
    have h30 : PowerSeries.C (30 : ℤ) = 30 := rfl
    rw [h5, h6, h11, h30]; ring
  have hD_mul : D * ((X + B 5 * B 6) - B 1) =
      PowerSeries.C (10 : ℤ) * ((-X ^ 2 + PowerSeries.C (3 : ℤ) * X ^ 3) +
        (X - PowerSeries.C (3 : ℤ) * X ^ 2) * B 1) := by
    have hB56 : D * (B 5 * B 6) = X ^ 2 := by
      rw [hD_fac]
      calc
        (1 - PowerSeries.C (5 : ℤ) * X) * (1 - PowerSeries.C (6 : ℤ) * X) * (B 5 * B 6)
            = ((1 - PowerSeries.C (5 : ℤ) * X) * B 5) * ((1 - PowerSeries.C (6 : ℤ) * X) * B 6) := by ring
        _ = X * X := by rw [one_sub_cX_mul_B 5, one_sub_cX_mul_B 6]
        _ = X ^ 2 := by ring
    have hB1 : D * B 1 = X + PowerSeries.C (10 : ℤ) * (-X + PowerSeries.C (3 : ℤ) * X ^ 2) * B 1 := by
      have hD_split : D = (1 - PowerSeries.C (1 : ℤ) * X) +
          PowerSeries.C (10 : ℤ) * (-X + PowerSeries.C (3 : ℤ) * X ^ 2) := by
        dsimp only [D]
        have h1 : PowerSeries.C (1 : ℤ) = 1 := rfl
        have h3 : PowerSeries.C (3 : ℤ) = 3 := rfl
        have h10 : PowerSeries.C (10 : ℤ) = 10 := rfl
        have h11 : PowerSeries.C (11 : ℤ) = 11 := rfl
        have h30 : PowerSeries.C (30 : ℤ) = 30 := rfl
        rw [h1, h3, h10, h11, h30]; ring
      rw [hD_split, add_mul, one_sub_cX_mul_B 1]
    have hDX : D * X + X ^ 2 - X = PowerSeries.C (10 : ℤ) * (-X ^ 2 + PowerSeries.C (3 : ℤ) * X ^ 3) := by
      dsimp only [D]
      have h3 : PowerSeries.C (3 : ℤ) = 3 := rfl
      have h10 : PowerSeries.C (10 : ℤ) = 10 := rfl
      have h11 : PowerSeries.C (11 : ℤ) = 11 := rfl
      have h30 : PowerSeries.C (30 : ℤ) = 30 := rfl
      rw [h3, h10, h11, h30]; ring
    calc
      D * ((X + B 5 * B 6) - B 1) = D * X + D * (B 5 * B 6) - D * B 1 := by ring
      _ = (D * X + X ^ 2 - X) - PowerSeries.C (10 : ℤ) * (-X + PowerSeries.C (3 : ℤ) * X ^ 2) * B 1 := by
          rw [hB56, hB1]; ring
      _ = PowerSeries.C (10 : ℤ) * (-X ^ 2 + PowerSeries.C (3 : ℤ) * X ^ 3) -
            PowerSeries.C (10 : ℤ) * (-X + PowerSeries.C (3 : ℤ) * X ^ 2) * B 1 := by rw [hDX]
      _ = PowerSeries.C (10 : ℤ) * ((-X ^ 2 + PowerSeries.C (3 : ℤ) * X ^ 3) +
            (X - PowerSeries.C (3 : ℤ) * X ^ 2) * B 1) := by ring
  set E : PowerSeries ℤ := (X + B 5 * B 6) - B 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdvd_DE : (10 : ℤ) ∣ coeff n (D * E) := by
      rw [hD_mul, coeff_C_mul]
      exact dvd_mul_right 10 _
    have hDE_eq : D * E = E - PowerSeries.C (11 : ℤ) * (X * E) + PowerSeries.C (30 : ℤ) * (X ^ 2 * E) := by
      dsimp only [D]; ring
    rw [hDE_eq, map_add, map_sub, coeff_C_mul, coeff_C_mul] at hdvd_DE
    cases n with
    | zero =>
      have h1 : coeff 0 (X * E) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      have h2 : coeff 0 (X ^ 2 * E) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_X, zero_pow (by decide), zero_mul]
      rw [h1, h2] at hdvd_DE
      simpa using hdvd_DE
    | succ m =>
      rw [coeff_succ_X_mul] at hdvd_DE
      have hd1 : (10 : ℤ) ∣ 11 * coeff m E := dvd_mul_of_dvd_right (ih m (by omega)) 11
      have hd2 : (10 : ℤ) ∣ 30 * coeff (m + 1) (X ^ 2 * E) :=
        dvd_mul_of_dvd_left ⟨3, by norm_num⟩ _
      have heq : coeff (m + 1) E =
          (coeff (m + 1) E - 11 * coeff m E + 30 * coeff (m + 1) (X ^ 2 * E)) +
            11 * coeff m E - 30 * coeff (m + 1) (X ^ 2 * E) := by ring
      rw [heq]
      exact dvd_sub (dvd_add hdvd_DE hd1) hd2

private lemma coeff_psIter_zero {A : PowerSeries ℤ} (hA0 : coeff 0 A = 0) (k : ℕ) :
    coeff 0 (psIter A k) = 0 := by
  cases k with
  | zero => simp [psIter]
  | succ k => rw [psIter, coeff_psComp_zero, hA0]

private lemma main_proof :
    ∀ A : PowerSeries ℤ, IsA396807 A →
      (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n A ≡ 1 [ZMOD 10]) ∧
      (∀ k n : ℕ, 1 ≤ n → PowerSeries.coeff n (psIter A k) ≡ (k : ℤ) ^ (n - 1) [ZMOD 10]) := by
  intro A ⟨hA0, hAeq⟩
  have hcongr : ∀ n : ℕ, (10 : ℤ) ∣ coeff n (A - B 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        rw [map_sub, hA0, coeff_B_zero, sub_self]
        exact dvd_zero 10
      | succ m =>
        have h5 : ∀ j < m + 1, (10 : ℤ) ∣ coeff j (psIter A 5 - B 5) := by
          simpa only [psIter_B1 5, Nat.cast_ofNat] using dvd_coeff_psIter_sub ih 5
        have h6 : ∀ j < m + 1, (10 : ℤ) ∣ coeff j (psIter A 6 - B 6) := by
          simpa only [psIter_B1 6, Nat.cast_ofNat] using dvd_coeff_psIter_sub ih 6
        have hprod : (10 : ℤ) ∣ coeff (m + 1) (psIter A 5 * psIter A 6 - B 5 * B 6) := by
          rw [map_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
          apply Finset.dvd_sum
          intro x hx
          have hadd : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 = 0
          · rw [hx1, coeff_psIter_zero hA0 5, coeff_B_zero 5, zero_mul, zero_mul, sub_self]
            exact dvd_zero 10
          · by_cases hx2 : x.2 = 0
            · rw [hx2, coeff_psIter_zero hA0 6, coeff_B_zero 6, mul_zero, mul_zero, sub_self]
              exact dvd_zero 10
            · have hlt1 : x.1 < m + 1 := by omega
              have hlt2 : x.2 < m + 1 := by omega
              have hsplit : coeff x.1 (psIter A 5) * coeff x.2 (psIter A 6) -
                  coeff x.1 (B 5) * coeff x.2 (B 6) =
                  (coeff x.1 (psIter A 5) - coeff x.1 (B 5)) * coeff x.2 (psIter A 6) +
                  coeff x.1 (B 5) * (coeff x.2 (psIter A 6) - coeff x.2 (B 6)) := by ring
              rw [hsplit]
              have hd1 := h5 x.1 hlt1
              have hd2 := h6 x.2 hlt2
              rw [map_sub] at hd1 hd2
              exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
        have hstep := ten_dvd_B_step (m + 1)
        have hsum := dvd_add hprod hstep
        have heq : coeff (m + 1) (psIter A 5 * psIter A 6 - B 5 * B 6) +
            coeff (m + 1) ((X + B 5 * B 6) - B 1) = coeff (m + 1) (A - B 1) := by
          rw [← map_add]
          congr 1
          conv_rhs => rw [hAeq]
          ring
        rw [heq] at hsum
        exact hsum
  refine ⟨?_, ?_⟩
  · intro n hn
    have hd := hcongr n
    rw [map_sub, coeff_B_pos 1 hn, one_pow] at hd
    exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hd)
  · intro k n hn
    have hd := dvd_coeff_psIter_sub (N := n + 1) (fun j _ => hcongr j) k n (by omega)
    rw [psIter_B1 k, map_sub, coeff_B_pos (k : ℤ) hn] at hd
    exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hd)

end OMA.P_oeis_a396807

theorem OMA.solution : type_of% @OMA.S_oeis_a396807.main :=
  OMA.P_oeis_a396807.main_proof
