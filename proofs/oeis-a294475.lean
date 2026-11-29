import OMAStatements.S_oeis_a294475

namespace OMA.P_oeis_a294475

open PowerSeries

private def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private lemma binom_zero_right (n : ℕ) : binom n 0 = 1 := by
  cases n <;> rfl

private lemma binom_eq_zero_of_lt {n k : ℕ} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h0 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [h0, ih (by omega), ih (by omega)]

private lemma binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : binom (n + 1) (n + 1) = binom n n + binom n (n + 1) := rfl
    rw [h0, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

private lemma binom_one_right (n : ℕ) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : binom (n + 1) 1 = binom n 0 + binom n 1 := rfl
    rw [h0, binom_zero_right, ih]
    omega

private lemma mul_binom_succ (n k : ℕ) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, binom_one_right, binom_zero_right, Nat.mul_one]
    | succ j =>
      have h0 : binom (n + 2) (j + 2) = binom (n + 1) (j + 1) + binom (n + 1) (j + 2) := rfl
      have h1 : (j + 1) * binom (n + 1) (j + 1) = (n + 1) * binom n j := ih j
      have h2 : (j + 2) * binom (n + 1) (j + 2) = (n + 1) * binom n (j + 1) := ih (j + 1)
      have h4 : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
      rw [h0]
      have hexp : (j + 1 + 1) * (binom (n + 1) (j + 1) + binom (n + 1) (j + 2)) =
          (j + 1) * binom (n + 1) (j + 1) + binom (n + 1) (j + 1) +
            (j + 2) * binom (n + 1) (j + 2) := by ring
      rw [hexp, h1, h2, h4]
      ring

private lemma sub_mul_binom (n k : ℕ) :
    (n - k) * binom n k = (k + 1) * binom n (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero_right, Nat.mul_one, Nat.zero_add, Nat.one_mul,
        binom_one_right]
    | succ j =>
      by_cases hle : j + 1 ≤ n
      · have hsub1 : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub1]
        have h0 : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
        have h0' : binom (n + 1) (j + 2) = binom n (j + 1) + binom n (j + 2) := rfl
        rw [h0, h0']
        have h1 : (n - j) * binom n j = (j + 1) * binom n (j + 1) := ih j
        have h2 : (n - (j + 1)) * binom n (j + 1) = (j + 2) * binom n (j + 2) := ih (j + 1)
        calc
          (n - j) * (binom n j + binom n (j + 1))
              = (n - j) * binom n j + ((n - (j + 1)) + 1) * binom n (j + 1) := by
                rw [Nat.mul_add, ← hsub2]
          _ = (j + 1) * binom n (j + 1) + (n - (j + 1)) * binom n (j + 1) +
                binom n (j + 1) := by rw [h1]; ring
          _ = (j + 1) * binom n (j + 1) + (j + 2) * binom n (j + 2) +
                binom n (j + 1) := by rw [h2]
          _ = (j + 2) * (binom n (j + 1) + binom n (j + 2)) := by ring
      · have h0 : n + 1 - (j + 1) = 0 := by omega
        have h1 : binom (n + 1) (j + 2) = 0 := binom_eq_zero_of_lt (by omega)
        rw [h0, h1, Nat.zero_mul, Nat.mul_zero]

private lemma binom_add_two_mod_two (a b : ℕ) :
    binom (a + 2) (b + 2) % 2 = (binom a b + binom a (b + 2)) % 2 := by
  have h : binom (a + 2) (b + 2) = binom a b + 2 * binom a (b + 1) + binom a (b + 2) := by
    have h1 : binom (a + 2) (b + 2) = binom (a + 1) (b + 1) + binom (a + 1) (b + 2) := rfl
    have h2 : binom (a + 1) (b + 1) = binom a b + binom a (b + 1) := rfl
    have h3 : binom (a + 1) (b + 2) = binom a (b + 1) + binom a (b + 2) := rfl
    rw [h1, h2, h3]
    ring
  rw [h]
  omega

private lemma lucas_two_aux (m : ℕ) :
    (∀ j, binom (2 * m) (2 * j) % 2 = binom m j % 2) ∧
    (∀ j, binom (2 * m) (2 * j + 1) % 2 = 0) ∧
    (∀ j, binom (2 * m + 1) (2 * j) % 2 = binom m j % 2) ∧
    (∀ j, binom (2 * m + 1) (2 * j + 1) % 2 = binom m j % 2) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j; cases j <;> rfl
    · intro j; rfl
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
  | succ m ih =>
    rcases ih with ⟨h00, h01, _, _⟩
    have g01 : ∀ j, binom (2 * (m + 1)) (2 * j + 1) % 2 = 0 := by
      intro j
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, binom_one_right]
        omega
      | succ j =>
        have h := binom_add_two_mod_two (2 * m) (2 * j + 1)
        have ha : 2 * (m + 1) = 2 * m + 2 := by omega
        have hb : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        rw [ha, hb, h]
        have h1 := h01 j
        have h2 := h01 (j + 1)
        have hc : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
        rw [← hc]
        omega
    have g00 : ∀ j, binom (2 * (m + 1)) (2 * j) % 2 = binom (m + 1) j % 2 := by
      intro j
      cases j with
      | zero => simp [binom_zero_right]
      | succ j =>
        have h := binom_add_two_mod_two (2 * m) (2 * j)
        have ha : 2 * (m + 1) = 2 * m + 2 := by omega
        have hb : 2 * (j + 1) = 2 * j + 2 := by omega
        rw [ha, hb, h]
        have h1 := h00 j
        have h2 := h00 (j + 1)
        rw [hb] at h2
        have h3 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
        rw [h3]
        omega
    have g10 : ∀ j, binom (2 * (m + 1) + 1) (2 * j) % 2 = binom (m + 1) j % 2 := by
      intro j
      cases j with
      | zero => simp [binom_zero_right]
      | succ j =>
        have hb : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        have h0 : binom (2 * (m + 1) + 1) ((2 * j + 1) + 1) =
            binom (2 * (m + 1)) (2 * j + 1) + binom (2 * (m + 1)) ((2 * j + 1) + 1) := rfl
        rw [hb, h0]
        have h1 := g01 j
        have h2 := g00 (j + 1)
        rw [hb] at h2
        omega
    have g11 : ∀ j, binom (2 * (m + 1) + 1) (2 * j + 1) % 2 = binom (m + 1) j % 2 := by
      intro j
      have h0 : binom (2 * (m + 1) + 1) (2 * j + 1) =
          binom (2 * (m + 1)) (2 * j) + binom (2 * (m + 1)) (2 * j + 1) := rfl
      rw [h0]
      have h1 := g00 j
      have h2 := g01 j
      omega
    exact ⟨g00, g01, g10, g11⟩

private lemma lucas_two (n k : ℕ) :
    binom n k % 2 = (binom (n / 2) (k / 2) * binom (n % 2) (k % 2)) % 2 := by
  have ⟨h00, h01, h10, h11⟩ := lucas_two_aux (n / 2)
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;>
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hn' : n = 2 * (n / 2) := by omega
    have hk' : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hn', hk']
    rw [h00, hn0, hk0]; simp [binom_zero_right]
  · have hn' : n = 2 * (n / 2) := by omega
    have hk' : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hn', hk']
    rw [h01, hn0, hk1]; simp [binom]
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    have hk' : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hn', hk']
    rw [h10, hn1, hk0]; simp [binom_zero_right]
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    have hk' : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hn', hk']
    rw [h11, hn1, hk1]; simp [binom_self]

private lemma binom_even_of_bit (a n k : ℕ)
    (hn : (n / 2 ^ a) % 2 = 0) (hk : (k / 2 ^ a) % 2 = 1) :
    binom n k % 2 = 0 := by
  induction a generalizing n k with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hn hk
    rw [lucas_two, hn, hk]
    simp [binom]
  | succ a ih =>
    rw [lucas_two]
    have hdiv : ∀ x, (x / 2) / 2 ^ a = x / 2 ^ (a + 1) := by
      intro x
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ]
    have h0 : binom (n / 2) (k / 2) % 2 = 0 := by
      apply ih
      · rw [hdiv]; exact hn
      · rw [hdiv]; exact hk
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ e m : ℕ, n = 2 ^ e * m ∧ m % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨e, m, heq, hodd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨e + 1, m, ?_, hodd⟩
      rw [pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc]
      omega
    · exact ⟨0, n, by simp, h1⟩

private lemma two_pow_dvd_of_mul_odd {r : ℕ} {a b : ℤ} (hodd : a % 2 = 1 ∨ a % 2 = -1)
    (hdvd : (2 ^ r : ℤ) ∣ a * b) : (2 ^ r : ℤ) ∣ b := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    have h2 : (2 : ℤ) ∣ a * b := dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 _) hdvd
    have hb2 : (2 : ℤ) ∣ b := by
      rcases h2 with ⟨k, hk⟩
      have h0 : (a * b) % 2 = 0 := by rw [hk]; omega
      rw [Int.mul_emod] at h0
      have : b % 2 = 0 := by
        rcases hodd with ha | ha <;> rw [ha] at h0 <;> omega
      exact Int.dvd_of_emod_eq_zero this
    rcases hb2 with ⟨b', rfl⟩
    have hdvd' : (2 ^ r : ℤ) ∣ a * b' := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [pow_succ] at hq
      linarith
    rcases ih hdvd' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pow_succ]
    linarith

private lemma binom_sq_even (n : ℕ) (hn : 2 ≤ n) : binom (n ^ 2) n % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · obtain ⟨a, u, hfac, huodd⟩ := exists_two_pow_mul_odd n (by omega)
    have ha : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      subst this; simp at hfac; omega
    have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
    have hN : (n ^ 2 / 2 ^ a) % 2 = 0 := by
      have heq : n ^ 2 = 2 ^ a * (2 * (2 ^ (a - 1) * u ^ 2)) := by
        rw [hfac]
        calc
          (2 ^ a * u) ^ 2 = 2 ^ a * (2 ^ a * u ^ 2) := by ring
          _ = 2 ^ a * ((2 * 2 ^ (a - 1)) * u ^ 2) := by rw [← hpa]
          _ = 2 ^ a * (2 * (2 ^ (a - 1) * u ^ 2)) := by ring
      rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    have hK : (n / 2 ^ a) % 2 = 1 := by
      rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
      exact huodd
    exact binom_even_of_bit a (n ^ 2) n hN hK
  · have hm := mul_binom_succ (n ^ 2 - 1) (n - 1)
    have he1 : n - 1 + 1 = n := by omega
    have he2 : n ^ 2 - 1 + 1 = n ^ 2 := by
      have : 1 ≤ n ^ 2 := by nlinarith
      omega
    rw [he1, he2] at hm
    have hcancel : binom (n ^ 2) n = n * binom (n ^ 2 - 1) (n - 1) := by
      have hpos : 0 < n := by omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        n * binom (n ^ 2) n = n ^ 2 * binom (n ^ 2 - 1) (n - 1) := hm
        _ = n * (n * binom (n ^ 2 - 1) (n - 1)) := by ring
    rw [hcancel]
    have hpos : 0 < n - 1 := by omega
    obtain ⟨a, u, hfac, huodd⟩ := exists_two_pow_mul_odd (n - 1) hpos
    have ha : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      subst this; simp at hfac; omega
    have hN : ((n ^ 2 - 1) / 2 ^ a) % 2 = 0 := by
      have hsq : n ^ 2 - 1 = (n - 1) * (n + 1) := by
        zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]; ring
      have hnp1 : n + 1 = 2 ^ a * u + 2 := by omega
      have hdiv2 : 2 ∣ u * (2 ^ a * u + 2) := by
        cases a with
        | zero => omega
        | succ a' =>
          cases a' with
          | zero =>
            have hp1 : 2 ^ (0 + 1) = 2 := by norm_num
            rw [hp1]
            have : ∃ t, u = 2 * t + 1 := ⟨u / 2, by omega⟩
            rcases this with ⟨t, rfl⟩
            refine ⟨(2 * t + 1) * (2 * t + 2), ?_⟩
            ring
          | succ a'' =>
            have h2 : 2 ∣ 2 ^ (a'' + 2) * u + 2 := by
              rw [pow_succ, pow_succ]
              refine ⟨2 * 2 ^ a'' * u + 1, ?_⟩
              ring
            exact dvd_mul_of_dvd_right h2 u
      rcases hdiv2 with ⟨q, hq⟩
      have heq : n ^ 2 - 1 = 2 ^ a * (2 * q) := by
        rw [hsq, hfac, hnp1]
        calc
          2 ^ a * u * (2 ^ a * u + 2) = 2 ^ a * (u * (2 ^ a * u + 2)) := by ring
          _ = 2 ^ a * (2 * q) := by rw [hq]
      rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    have hK : ((n - 1) / 2 ^ a) % 2 = 1 := by
      rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
      exact huodd
    have hbin : binom (n ^ 2 - 1) (n - 1) % 2 = 0 :=
      binom_even_of_bit a (n ^ 2 - 1) (n - 1) hN hK
    rw [Nat.mul_mod, hbin, Nat.mul_zero, Nat.zero_mod]

private def zbinom (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
    if 0 ≤ a then (binom a.toNat (k + 1) : ℤ)
    else (-1 : ℤ) ^ (k + 1) * (binom ((-a).toNat + k) (k + 1) : ℤ)

private lemma zbinom_one (a : ℤ) : zbinom a 1 = a := by
  simp only [zbinom]
  split_ifs with h
  · rw [binom_one_right]; omega
  · rw [Nat.add_zero, binom_one_right]; norm_num; omega

private lemma zbinom_succ (a : ℤ) (k : ℕ) :
    zbinom (a + 1) (k + 1) = zbinom a k + zbinom a (k + 1) := by
  cases k with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, zbinom_one, zbinom_one]
    simp only [zbinom]; ring
  | succ j =>
    by_cases ha0 : 0 ≤ a
    · have ha1 : 0 ≤ a + 1 := by omega
      have hto : (a + 1).toNat = a.toNat + 1 := by omega
      simp only [zbinom, if_pos ha1, if_pos ha0, hto]
      have hp : binom (a.toNat + 1) (j + 2) = binom a.toNat (j + 1) + binom a.toNat (j + 2) := rfl
      rw [hp]
      push_cast; ring
    · by_cases ham1 : a = -1
      · subst ham1
        have h0 : ((-1 : ℤ) + 1) = 0 := by norm_num
        rw [h0]
        have hn : ¬ (0 : ℤ) ≤ -1 := by omega
        simp only [zbinom, le_refl, if_true, hn, if_false]
        have hzero : binom (0 : ℤ).toNat (j + 2) = 0 := by
          simp [binom]
        have h1 : (-(-1 : ℤ)).toNat + j = j + 1 := by omega
        have h2 : (-(-1 : ℤ)).toNat + (j + 1) = j + 2 := by omega
        rw [hzero, h1, h2, binom_self, binom_self]
        rw [pow_succ]
        push_cast; ring
      · have ha1 : ¬ 0 ≤ a + 1 := by omega
        have ha' : ¬ 0 ≤ a := by omega
        set m := (-a).toNat - 2
        have hm1 : (-a).toNat = m + 2 := by omega
        have hm2 : (-(a + 1)).toNat = m + 1 := by omega
        simp only [zbinom, if_neg ha1, if_neg ha', hm1, hm2]
        have hp : binom (m + 2 + (j + 1)) (j + 2) =
            binom (m + 1 + (j + 1)) (j + 1) + binom (m + 1 + (j + 1)) (j + 2) := by
          have : m + 2 + (j + 1) = (m + 1 + (j + 1)) + 1 := by omega
          rw [this]; rfl
        have hidx : m + 2 + j = m + 1 + (j + 1) := by omega
        rw [hp, hidx]
        rw [pow_succ (-1 : ℤ) (j + 1)]
        push_cast; ring

private def fussZ (r : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => zbinom (r + 3 * (k : ℤ) + 2) (k + 1) - 2 * zbinom (r + 3 * (k : ℤ) + 2) k

private lemma fussZ_zero_left (k : ℕ) : fussZ 0 (k + 1) = 0 := by
  simp only [fussZ, zero_add]
  have hnonneg : (0 : ℤ) ≤ 3 * (k : ℤ) + 2 := by omega
  have hto : (3 * (k : ℤ) + 2).toNat = 3 * k + 2 := by omega
  have habs := sub_mul_binom (3 * k + 2) k
  have hsub : 3 * k + 2 - k = 2 * (k + 1) := by omega
  rw [hsub] at habs
  have hcancel : 2 * binom (3 * k + 2) k = binom (3 * k + 2) (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    calc
      (k + 1) * (2 * binom (3 * k + 2) k) = 2 * (k + 1) * binom (3 * k + 2) k := by ring
      _ = (k + 1) * binom (3 * k + 2) (k + 1) := habs
  cases k with
  | zero =>
    simp only [zbinom, if_pos hnonneg, hto]
    norm_num [binom]
  | succ j =>
    simp only [zbinom, if_pos hnonneg, hto]
    have hZ : (2 : ℤ) * (binom (3 * (j + 1) + 2) (j + 1) : ℤ) =
        (binom (3 * (j + 1) + 2) (j + 2) : ℤ) := by
      exact_mod_cast hcancel
    linarith

private lemma fussZ_rec (r : ℤ) (k : ℕ) :
    fussZ (r + 1) (k + 1) = fussZ r (k + 1) + fussZ (r + 3) k := by
  cases k with
  | zero =>
    simp only [fussZ, Nat.cast_zero, mul_zero, add_zero]
    rw [show (0 + 1 : ℕ) = 1 from rfl, zbinom_one, zbinom_one]
    have h0 : zbinom (r + 1 + 2) 0 = 1 := rfl
    have h0' : zbinom (r + 2) 0 = 1 := rfl
    rw [h0, h0']
    ring
  | succ j =>
    simp only [fussZ]
    have hM1 : r + 1 + 3 * ((j + 1 : ℕ) : ℤ) + 2 = (r + 3 * ((j + 1 : ℕ) : ℤ) + 2) + 1 := by
      push_cast; ring
    have hM2 : r + 3 + 3 * (j : ℤ) + 2 = r + 3 * ((j + 1 : ℕ) : ℤ) + 2 := by
      push_cast; ring
    rw [hM1, hM2, zbinom_succ _ (j + 1), zbinom_succ _ j]
    ring

private def FP (r : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fussZ r)

private lemma FP_zero : FP 0 = 1 := by
  ext k
  cases k with
  | zero => simp [FP, fussZ]
  | succ k => simp [FP, fussZ_zero_left]

private lemma FP_rec (r : ℤ) : FP (r + 1) = FP r + X * FP (r + 3) := by
  ext k
  cases k with
  | zero => simp [FP, fussZ]
  | succ k =>
    simp only [FP, coeff_mk, map_add, coeff_succ_X_mul]
    exact fussZ_rec r k

private lemma FP_mul_coeff (k : ℕ) :
    ∀ r t : ℤ, coeff k (FP r * FP t) = coeff k (FP (r + t)) := by
  induction k with
  | zero =>
    intro r t
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]
    simp [FP, fussZ]
  | succ k ih =>
    intro r t
    have hstep : ∀ s : ℤ,
        coeff (k + 1) (FP (s + 1) * FP t) - coeff (k + 1) (FP (s + 1 + t)) =
        coeff (k + 1) (FP s * FP t) - coeff (k + 1) (FP (s + t)) := by
      intro s
      have h1 : coeff (k + 1) (FP (s + 1) * FP t) =
          coeff (k + 1) (FP s * FP t) + coeff k (FP (s + 3) * FP t) := by
        rw [FP_rec s, add_mul, map_add, mul_assoc, coeff_succ_X_mul]
      have h2 : coeff (k + 1) (FP (s + 1 + t)) =
          coeff (k + 1) (FP (s + t)) + coeff k (FP (s + 3 + t)) := by
        have he1 : s + 1 + t = (s + t) + 1 := by ring
        have he2 : s + 3 + t = (s + t) + 3 := by ring
        rw [he1, he2, FP_rec (s + t), map_add, coeff_succ_X_mul]
      rw [h1, h2, ih (s + 3) t]
      ring
    have hD : ∀ s : ℤ, coeff (k + 1) (FP s * FP t) - coeff (k + 1) (FP (s + t)) = 0 := by
      intro s
      induction s using Int.induction_on with
      | zero => simp [FP_zero]
      | succ i ihp =>
        rw [hstep (i : ℤ), ihp]
      | pred i ihn =>
        have h := hstep (-(i : ℤ) - 1)
        have he : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by ring
        rw [he] at h
        linarith
    have := hD r
    linarith

private lemma FP_mul (r t : ℤ) : FP r * FP t = FP (r + t) := by
  ext k
  exact FP_mul_coeff k r t

private lemma FP_one_pow (s : ℕ) : FP 1 ^ s = FP (s : ℤ) := by
  induction s with
  | zero => simp [FP_zero]
  | succ s ih =>
    rw [pow_succ, ih, FP_mul]
    push_cast; rfl

private lemma FP_neg_one_pow (s : ℕ) : FP (-1) ^ s = FP (-(s : ℤ)) := by
  induction s with
  | zero => simp [FP_zero]
  | succ s ih =>
    rw [pow_succ, ih, FP_mul]
    push_cast
    congr 1; ring

private lemma FP_one_eq : FP 1 = 1 + X * FP 1 ^ 3 := by
  have h := FP_rec 0
  rw [FP_zero, zero_add] at h
  have h3 : FP 1 ^ 3 = FP 3 := by simpa using FP_one_pow 3
  rw [h3]
  exact h

private lemma coeff_sq_mod_two (F : PowerSeries ℤ) (m : ℕ) :
    (coeff (2 * m) (F ^ 2) - coeff m F) % 2 = 0 ∧
    coeff (2 * m + 1) (F ^ 2) % 2 = 0 := by
  have hsq : F ^ 2 = F * F := pow_two F
  constructor
  · rw [hsq, coeff_mul]
    have hmem : (m, m) ∈ Finset.antidiagonal (2 * m) := by
      simp [Finset.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem]
    have hpair : (2 : ℤ) ∣ ∑ x ∈ (Finset.antidiagonal (2 * m)).erase (m, m),
        coeff x.1 F * coeff x.2 F := by
      set S := (Finset.antidiagonal (2 * m)).erase (m, m)
      set S1 := S.filter (fun x => x.1 < x.2)
      set S2 := S.filter (fun x => x.2 < x.1)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hunion : S1 ∪ S2 = S := by
        ext x
        simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_antidiagonal]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ⟨hne, hadd⟩
          by_cases hlt : x.1 < x.2
          · exact Or.inl ⟨⟨hne, hadd⟩, hlt⟩
          · refine Or.inr ⟨⟨hne, hadd⟩, ?_⟩
            rcases x with ⟨a, b⟩
            by_contra hge
            have : a = m ∧ b = m := by omega
            exact hne (Prod.ext this.1 this.2)
      have hbij : ∑ x ∈ S2, coeff x.1 F * coeff x.2 F = ∑ x ∈ S1, coeff x.1 F * coeff x.2 F := by
        refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hx ⊢
          refine ⟨⟨?_, by omega⟩, hx.2⟩
          intro h; apply hx.1.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro x _ y _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro x hx
          refine ⟨(x.2, x.1), ?_, rfl⟩
          simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hx ⊢
          refine ⟨⟨?_, by omega⟩, hx.2⟩
          intro h; apply hx.1.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro x _; ring
      rw [← hunion, Finset.sum_union hdisj, hbij]
      exact ⟨∑ x ∈ S1, coeff x.1 F * coeff x.2 F, by ring⟩
    rcases hpair with ⟨q, hq⟩
    rw [hq]
    have hsq2 : (coeff m F * coeff m F - coeff m F) % 2 = 0 := by
      have : coeff m F * coeff m F - coeff m F = coeff m F * (coeff m F - 1) := by ring
      rw [this, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one (coeff m F) with h0 | h1
      · simp [h0]
      · have hsub : (coeff m F - 1) % 2 = 0 := by omega
        simp [h1, hsub]
    have hre : coeff m F * coeff m F + 2 * q - coeff m F =
        (coeff m F * coeff m F - coeff m F) + 2 * q := by ring
    rw [hre, Int.add_emod, hsq2]
    omega
  · rw [hsq, coeff_mul]
    set S := Finset.antidiagonal (2 * m + 1)
    set S1 := S.filter (fun x => x.1 < x.2)
    set S2 := S.filter (fun x => x.2 < x.1)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : S1 ∪ S2 = S := by
      ext x
      simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hadd
        by_cases hlt : x.1 < x.2
        · exact Or.inl ⟨hadd, hlt⟩
        · exact Or.inr ⟨hadd, by omega⟩
    have hbij : ∑ x ∈ S2, coeff x.1 F * coeff x.2 F = ∑ x ∈ S1, coeff x.1 F * coeff x.2 F := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, hx.2⟩
      · intro x _ y _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro x hx
        refine ⟨(x.2, x.1), ?_, rfl⟩
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, hx.2⟩
      · intro x _; ring
    rw [← hunion, Finset.sum_union hdisj, hbij]
    omega

private lemma coeff_sq_mod_two_iff (P : PowerSeries ℤ) (k : ℕ) :
    (2 : ℤ) ∣ coeff k (P ^ 2) - (if 2 ∣ k then coeff (k / 2) P else 0) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by norm_num)]
    exact Int.dvd_of_emod_eq_zero (coeff_sq_mod_two P m).1
  · have hnd : ¬ 2 ∣ 2 * m + 1 := by omega
    rw [if_neg hnd, sub_zero]
    exact Int.dvd_of_emod_eq_zero (coeff_sq_mod_two P m).2

private lemma coeff_four_mod_two_iff (P : PowerSeries ℤ) (k : ℕ) :
    (2 : ℤ) ∣ coeff k (P ^ 4) - (if 4 ∣ k then coeff (k / 4) P else 0) := by
  have h4 : P ^ 4 = (P ^ 2) ^ 2 := by ring
  rw [h4]
  have h1 := coeff_sq_mod_two_iff (P ^ 2) k
  by_cases h2k : 2 ∣ k
  · rw [if_pos h2k] at h1
    have h2 := coeff_sq_mod_two_iff P (k / 2)
    have hdiv_eq : (k / 2) / 2 = k / 4 := by omega
    by_cases h4k : 4 ∣ k
    · have h2d : 2 ∣ k / 2 := by omega
      rw [if_pos h2d, hdiv_eq] at h2
      rw [if_pos h4k]
      have hsum := dvd_add h1 h2
      have heq : (coeff k ((P ^ 2) ^ 2) - coeff (k / 2) (P ^ 2)) +
          (coeff (k / 2) (P ^ 2) - coeff (k / 4) P) =
          coeff k ((P ^ 2) ^ 2) - coeff (k / 4) P := by ring
      rw [heq] at hsum
      exact hsum
    · have h2d : ¬ 2 ∣ k / 2 := by omega
      rw [if_neg h2d, sub_zero] at h2
      rw [if_neg h4k, sub_zero]
      have hsum := dvd_add h1 h2
      have heq : (coeff k ((P ^ 2) ^ 2) - coeff (k / 2) (P ^ 2)) +
          coeff (k / 2) (P ^ 2) = coeff k ((P ^ 2) ^ 2) := by ring
      rw [heq] at hsum
      exact hsum
  · have h4k : ¬ 4 ∣ k := by omega
    rw [if_neg h2k, sub_zero] at h1
    rw [if_neg h4k, sub_zero]
    exact h1

private lemma F_congr_FP1 {F : PowerSeries ℤ} (hF0 : constantCoeff F = 1)
    (hF : F = subst (X ^ 2) F + X * subst (X ^ 4) F) :
    ∀ k : ℕ, (2 : ℤ) ∣ coeff k (F - FP 1) := by
  have hT_eq : FP 1 = FP 1 ^ 2 - X * FP 1 ^ 4 := by
    have h := congrArg (· * FP 1) FP_one_eq
    have h1 : FP 1 * FP 1 = FP 1 ^ 2 := by ring
    have h2 : (1 + X * FP 1 ^ 3) * FP 1 = FP 1 + X * FP 1 ^ 4 := by ring
    rw [h1, h2] at h
    calc
      FP 1 = (FP 1 + X * FP 1 ^ 4) - X * FP 1 ^ 4 := by ring
      _ = FP 1 ^ 2 - X * FP 1 ^ 4 := by rw [← h]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [map_sub]
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hF0]
      have hT0 : constantCoeff (FP 1) = 1 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [FP, fussZ]
      rw [hT0, sub_self]
      exact dvd_zero 2
    | succ k' =>
      have hFk : coeff (k' + 1) F =
          (if 2 ∣ k' + 1 then coeff ((k' + 1) / 2) F else 0) +
          (if 4 ∣ k' then coeff (k' / 4) F else 0) := by
        conv_lhs => rw [hF]
        rw [map_add, coeff_succ_X_mul, PowerSeries.coeff_subst_X_pow (by norm_num : 2 ≠ 0),
          PowerSeries.coeff_subst_X_pow (by norm_num : 4 ≠ 0)]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hTk : coeff (k' + 1) (FP 1) = coeff (k' + 1) (FP 1 ^ 2) - coeff k' (FP 1 ^ 4) := by
        conv_lhs => rw [hT_eq]
        rw [map_sub, coeff_succ_X_mul]
      have hT2 := coeff_sq_mod_two_iff (FP 1) (k' + 1)
      have hT4 := coeff_four_mod_two_iff (FP 1) k'
      have hih1 : (2 : ℤ) ∣ (if 2 ∣ k' + 1 then coeff ((k' + 1) / 2) F else 0) -
          (if 2 ∣ k' + 1 then coeff ((k' + 1) / 2) (FP 1) else 0) := by
        split_ifs
        · simpa [map_sub] using ih ((k' + 1) / 2) (by omega)
        · simp
      have hih2 : (2 : ℤ) ∣ (if 4 ∣ k' then coeff (k' / 4) F else 0) -
          (if 4 ∣ k' then coeff (k' / 4) (FP 1) else 0) := by
        split_ifs
        · simpa [map_sub] using ih (k' / 4) (by omega)
        · simp
      rw [hFk, hTk]
      rcases hT2 with ⟨q2, hq2⟩
      rcases hT4 with ⟨q4, hq4⟩
      rcases hih1 with ⟨p1, hp1⟩
      rcases hih2 with ⟨p2, hp2⟩
      refine ⟨p1 + p2 - q2 + q4 + (if 4 ∣ k' then coeff (k' / 4) (FP 1) else 0), ?_⟩
      linarith

private lemma dvd_coeff_mul_of_dvd {M : ℤ} {N : ℕ} {P Q : PowerSeries ℤ}
    (hP : ∀ j < N, M ∣ coeff j P) :
    ∀ j < N, M ∣ coeff j (P * Q) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hfst : x.1 ≤ j := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  exact dvd_mul_of_dvd_left (hP x.1 (by omega)) _

private lemma two_pow_lift {N : ℕ} {A B : PowerSeries ℤ}
    (h : ∀ j < N, (2 : ℤ) ∣ coeff j (A - B)) (r : ℕ) :
    ∀ j < N, (2 ^ (r + 1) : ℤ) ∣ coeff j (A ^ (2 ^ r) - B ^ (2 ^ r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    intro j hj
    set P := A ^ (2 ^ r)
    set Q := B ^ (2 ^ r)
    have hdiff : A ^ (2 ^ (r + 1)) - B ^ (2 ^ (r + 1)) =
        (P - Q) * (2 • Q + (P - Q)) := by
      have hp : A ^ (2 ^ (r + 1)) = P ^ 2 := by rw [pow_succ, pow_mul]
      have hq : B ^ (2 ^ (r + 1)) = Q ^ 2 := by rw [pow_succ, pow_mul]
      rw [hp, hq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hdiff, coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    have h1 : x.1 < N := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    have h2 : x.2 < N := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    have hd1 : (2 ^ (r + 1) : ℤ) ∣ coeff x.1 (P - Q) := ih x.1 h1
    have hd2 : (2 : ℤ) ∣ coeff x.2 (2 • Q + (P - Q)) := by
      rw [map_add, map_nsmul, nsmul_eq_mul]
      apply dvd_add
      · exact dvd_mul_right 2 _
      · exact dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 _) (ih x.2 h2)
    have hpow : (2 ^ (r + 2) : ℤ) = (2 ^ (r + 1) : ℤ) * 2 := by rw [pow_succ]
    rw [hpow]
    exact mul_dvd_mul hd1 hd2

private lemma dvd_coeff_pow_sub {M : ℤ} {N : ℕ} {U V : PowerSeries ℤ}
    (h : ∀ j < N, M ∣ coeff j (U - V)) (t : ℕ) :
    ∀ j < N, M ∣ coeff j (U ^ t - V ^ t) := by
  induction t with
  | zero =>
    intro j _
    simp
  | succ t ih =>
    intro j hj
    have heq : U ^ (t + 1) - V ^ (t + 1) = (U - V) * U ^ t + (U ^ t - V ^ t) * V := by ring
    rw [heq, map_add]
    exact dvd_add (dvd_coeff_mul_of_dvd h j hj) (dvd_coeff_mul_of_dvd ih j hj)

private noncomputable def fderiv (A : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => ((k + 1 : ℕ) : ℤ) * coeff (k + 1) A

private lemma fderiv_mul (A B : PowerSeries ℤ) :
    fderiv (A * B) = fderiv A * B + A * fderiv B := by
  ext k
  simp only [fderiv, coeff_mk, map_add, coeff_mul]
  rw [Finset.mul_sum]
  have hsplit : ∑ x ∈ Finset.antidiagonal (k + 1),
      ((k + 1 : ℕ) : ℤ) * (coeff x.1 A * coeff x.2 B) =
      (∑ x ∈ Finset.antidiagonal (k + 1), (x.1 : ℤ) * coeff x.1 A * coeff x.2 B) +
      (∑ x ∈ Finset.antidiagonal (k + 1), coeff x.1 A * ((x.2 : ℤ) * coeff x.2 B)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = k + 1 := Finset.mem_antidiagonal.mp hx
    have haddZ : ((k + 1 : ℕ) : ℤ) = (x.1 : ℤ) + (x.2 : ℤ) := by exact_mod_cast hadd.symm
    rw [haddZ]; ring
  rw [hsplit]
  have h1 : ∑ x ∈ Finset.antidiagonal (k + 1), (x.1 : ℤ) * coeff x.1 A * coeff x.2 B =
      ∑ x ∈ Finset.antidiagonal k, (((x.1 + 1 : ℕ) : ℤ) * coeff (x.1 + 1) A) * coeff x.2 B := by
    have hmem : (0, k + 1) ∈ Finset.antidiagonal (k + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun x _ => (x.1 - 1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Finset.mem_antidiagonal]
      rcases x with ⟨a, b⟩
      have ha : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hb : b = k + 1 := by omega
        exact hne (Prod.ext ha0 hb)
      omega
    · intro x hx y hy heq
      have hne1 := (Finset.mem_erase.mp hx).1
      have hadd1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hne2 := (Finset.mem_erase.mp hy).1
      have hadd2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hy).2
      rcases x with ⟨a1, b1⟩
      rcases y with ⟨a2, b2⟩
      have ha1 : 1 ≤ a1 := by
        by_contra h0; exact hne1 (Prod.ext (by omega) (by omega))
      have ha2 : 1 ≤ a2 := by
        by_contra h0; exact hne2 (Prod.ext (by omega) (by omega))
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp only at hf hs
      exact Prod.ext (by omega) hs
    · intro y hy
      have hadd := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1 + 1, y.2), ?_, by simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      exact ⟨fun h => by injection h with h1; omega, by omega⟩
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases x with ⟨a, b⟩
      have ha : 1 ≤ a := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      have heq : a - 1 + 1 = a := by omega
      simp only [heq]
  have h2 : ∑ x ∈ Finset.antidiagonal (k + 1), coeff x.1 A * ((x.2 : ℤ) * coeff x.2 B) =
      ∑ x ∈ Finset.antidiagonal k, coeff x.1 A * (((x.2 + 1 : ℕ) : ℤ) * coeff (x.2 + 1) B) := by
    have hmem : (k + 1, 0) ∈ Finset.antidiagonal (k + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_bij (fun x _ => (x.1, x.2 - 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Finset.mem_antidiagonal]
      rcases x with ⟨a, b⟩
      have hb : 1 ≤ b := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      omega
    · intro x hx y hy heq
      have hne1 := (Finset.mem_erase.mp hx).1
      have hadd1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hne2 := (Finset.mem_erase.mp hy).1
      have hadd2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hy).2
      rcases x with ⟨a1, b1⟩
      rcases y with ⟨a2, b2⟩
      have hb1 : 1 ≤ b1 := by
        by_contra h0; exact hne1 (Prod.ext (by omega) (by omega))
      have hb2 : 1 ≤ b2 := by
        by_contra h0; exact hne2 (Prod.ext (by omega) (by omega))
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp only at hf hs
      exact Prod.ext hf (by omega)
    · intro y hy
      have hadd := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1, y.2 + 1), ?_, by simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      exact ⟨fun h => by injection h with _ h2; omega, by omega⟩
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases x with ⟨a, b⟩
      have hb : 1 ≤ b := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      have heq : b - 1 + 1 = b := by omega
      simp only [heq]
  rw [h1, h2]

private lemma fderiv_pow (A : PowerSeries ℤ) (s : ℕ) :
    fderiv (A ^ (s + 1)) = PowerSeries.C ((s + 1 : ℕ) : ℤ) * A ^ s * fderiv A := by
  induction s with
  | zero =>
    simp [pow_one, map_one, one_mul]
  | succ s ih =>
    rw [pow_succ, fderiv_mul, ih]
    have hC : PowerSeries.C ((s + 2 : ℕ) : ℤ) = PowerSeries.C ((s + 1 : ℕ) : ℤ) + 1 := by
      rw [show ((s + 2 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) + 1 by push_cast; ring, map_add, map_one]
    rw [hC]
    ring

private lemma sq_succ_dvd_coeff_pow (G : PowerSeries ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℤ) + 1) ^ 2) ∣ coeff n (G ^ ((n + 1) ^ 2)) := by
  have hs_pos : 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hfd := congrArg (coeff (n - 1)) (fderiv_pow G ((n + 1) ^ 2 - 1))
  have hs1 : (n + 1) ^ 2 - 1 + 1 = (n + 1) ^ 2 := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hs1, fderiv, coeff_mk, hn1, mul_assoc, coeff_C_mul] at hfd
  have hcast : (((n + 1) ^ 2 : ℕ) : ℤ) = ((n : ℤ) + 1) ^ 2 := by push_cast; ring
  rw [hcast] at hfd
  refine ⟨coeff n (G ^ ((n + 1) ^ 2)) +
      (-(n : ℤ) - 2) * coeff (n - 1) (G ^ ((n + 1) ^ 2 - 1) * fderiv G), ?_⟩
  have hbez : (1 : ℤ) = ((n : ℤ) + 1) ^ 2 + (-(n : ℤ) - 2) * (n : ℤ) := by ring
  calc
    coeff n (G ^ ((n + 1) ^ 2))
        = 1 * coeff n (G ^ ((n + 1) ^ 2)) := by ring
    _ = (((n : ℤ) + 1) ^ 2 + (-(n : ℤ) - 2) * (n : ℤ)) * coeff n (G ^ ((n + 1) ^ 2)) := by
        rw [← hbez]
    _ = ((n : ℤ) + 1) ^ 2 * coeff n (G ^ ((n + 1) ^ 2)) +
        (-(n : ℤ) - 2) * ((n : ℤ) * coeff n (G ^ ((n + 1) ^ 2))) := by ring
    _ = ((n : ℤ) + 1) ^ 2 * coeff n (G ^ ((n + 1) ^ 2)) +
        (-(n : ℤ) - 2) * (((n : ℤ) + 1) ^ 2 *
          coeff (n - 1) (G ^ ((n + 1) ^ 2 - 1) * fderiv G)) := by rw [hfd]
    _ = ((n : ℤ) + 1) ^ 2 * (coeff n (G ^ ((n + 1) ^ 2)) +
        (-(n : ℤ) - 2) * coeff (n - 1) (G ^ ((n + 1) ^ 2 - 1) * fderiv G)) := by ring

private lemma fuss_neg_sq_val (n : ℕ) (hn : 2 ≤ n) :
    ((n ^ 2 - n + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ n * fussZ (-(((n + 1) ^ 2 : ℕ) : ℤ)) n) =
      (((n + 1) ^ 2 : ℕ) : ℤ) * (binom (n ^ 2) n : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk1 : 1 ≤ k := by omega
  simp only [fussZ]
  set a : ℤ := -(((k + 1 + 1) ^ 2 : ℕ) : ℤ) + 3 * (k : ℤ) + 2
  have ha_neg : ¬ 0 ≤ a := by
    dsimp only [a]; push_cast; nlinarith
  have hna : (-a).toNat = k ^ 2 + k + 2 := by
    have : -a = (((k ^ 2 + k + 2 : ℕ) : ℤ)) := by
      dsimp only [a]; push_cast; ring
    omega
  have hz1 : zbinom a (k + 1) = (-1 : ℤ) ^ (k + 1) * (binom ((k + 1) ^ 2 + 1) (k + 1) : ℤ) := by
    simp only [zbinom, if_neg ha_neg, hna]
    have he : k ^ 2 + k + 2 + k = (k + 1) ^ 2 + 1 := by ring
    rw [he]
  have hz2 : zbinom a k = (-1 : ℤ) ^ k * (binom ((k + 1) ^ 2) k : ℤ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [zbinom, if_neg ha_neg, hna]
    have he : (j + 1) ^ 2 + (j + 1) + 2 + j = (j + 1 + 1) ^ 2 := by ring
    rw [he]
  rw [hz1, hz2]
  have hsign1 : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign2 : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k = -1 := by
    rw [pow_succ (-1 : ℤ) k]
    have : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℤ) * this
  have hcomb : (-1 : ℤ) ^ (k + 1) *
      ((-1 : ℤ) ^ (k + 1) * (binom ((k + 1) ^ 2 + 1) (k + 1) : ℤ) -
        2 * ((-1 : ℤ) ^ k * (binom ((k + 1) ^ 2) k : ℤ))) =
      (binom ((k + 1) ^ 2) (k + 1) : ℤ) + 3 * (binom ((k + 1) ^ 2) k : ℤ) := by
    have hp : binom ((k + 1) ^ 2 + 1) (k + 1) =
        binom ((k + 1) ^ 2) k + binom ((k + 1) ^ 2) (k + 1) := rfl
    rw [hp]
    push_cast
    linear_combination
      (binom ((k + 1) ^ 2) k + binom ((k + 1) ^ 2) (k + 1) : ℤ) * hsign1 -
      2 * (binom ((k + 1) ^ 2) k : ℤ) * hsign2
  rw [hcomb]
  have habs := sub_mul_binom ((k + 1) ^ 2) k
  have hsub : (k + 1) ^ 2 - k = (k + 1) ^ 2 - (k + 1) + 1 := by
    have : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  rw [hsub] at habs
  have habsZ : (((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) k : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) (k + 1) : ℤ) := by
    exact_mod_cast habs
  have hcoeffZ : (((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 + (k : ℤ) + 1 := by
    have : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
    zify [this]; ring
  calc
    (((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) *
        ((binom ((k + 1) ^ 2) (k + 1) : ℤ) + 3 * (binom ((k + 1) ^ 2) k : ℤ))
        = (((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) (k + 1) : ℤ) +
          3 * ((((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) k : ℤ)) := by ring
    _ = (((k + 1) ^ 2 - (k + 1) + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) (k + 1) : ℤ) +
          3 * (((k + 1 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) (k + 1) : ℤ)) := by rw [habsZ]
    _ = (((k + 1 + 1) ^ 2 : ℕ) : ℤ) * (binom ((k + 1) ^ 2) (k + 1) : ℤ) := by
          rw [hcoeffZ]; push_cast; ring

private lemma main_proof :
    ∀ F : PowerSeries ℤ, PowerSeries.constantCoeff F = 1 →
      F = PowerSeries.subst (PowerSeries.X ^ 2) F +
        PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 4) F →
      ∀ n : ℕ, 2 ≤ n → ∃ k : ℤ,
        (-1 : ℤ) ^ n * PowerSeries.coeff n ((Ring.inverse F) ^ ((n + 1) ^ 2)) =
          2 * ((n : ℤ) + 1) ^ 2 * k := by
  intro F hF0 hF n hn
  set G := Ring.inverse F
  have hunit : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hF0])
  have hFG : F * G = 1 := Ring.mul_inverse_cancel F hunit
  have hTinv : FP 1 * FP (-1) = 1 := by rw [FP_mul]; norm_num [FP_zero]
  have hGdiff : ∀ j < n + 1, (2 : ℤ) ∣ coeff j (G - FP (-1)) := by
    have heq : G - FP (-1) = (F - FP 1) * (-(G * FP (-1))) := by
      calc
        G - FP (-1) = G * (FP 1 * FP (-1)) - (F * G) * FP (-1) := by rw [hTinv, hFG, mul_one, one_mul]
        _ = (F - FP 1) * (-(G * FP (-1))) := by ring
    intro j hj
    rw [heq]
    exact dvd_coeff_mul_of_dvd (fun i _ => F_congr_FP1 hF0 hF i) j hj
  obtain ⟨e, m, hfac, hodd⟩ := exists_two_pow_mul_odd (n + 1) (by omega)
  have hlift1 := two_pow_lift hGdiff (2 * e)
  have hlift2 := dvd_coeff_pow_sub hlift1 (m ^ 2)
  have hexp : 2 ^ (2 * e) * m ^ 2 = (n + 1) ^ 2 := by
    rw [hfac, mul_pow, ← pow_mul, mul_comm e 2]
  have hpow_eq : ∀ H : PowerSeries ℤ, (H ^ (2 ^ (2 * e))) ^ (m ^ 2) = H ^ ((n + 1) ^ 2) := by
    intro H
    rw [← pow_mul, hexp]
  have hcongr : (2 ^ (2 * e + 1) : ℤ) ∣
      coeff n (G ^ ((n + 1) ^ 2)) - coeff n (FP (-1) ^ ((n + 1) ^ 2)) := by
    have := hlift2 n (by omega)
    rw [hpow_eq, hpow_eq, map_sub] at this
    exact this
  have hT_dvd : (2 ^ (2 * e + 1) : ℤ) ∣ (-1 : ℤ) ^ n * coeff n (FP (-1) ^ ((n + 1) ^ 2)) := by
    rw [FP_neg_one_pow, FP, coeff_mk]
    have hval := fuss_neg_sq_val n hn
    have hbin_even : (2 : ℤ) ∣ (binom (n ^ 2) n : ℤ) := by
      have := binom_sq_even n hn
      omega
    have hoddC : (((n ^ 2 - n + 1 : ℕ) : ℤ) % 2 = 1) ∨ (((n ^ 2 - n + 1 : ℕ) : ℤ) % 2 = -1) := by
      left
      have hle : n ≤ n ^ 2 := by nlinarith
      have hpar : (n ^ 2 - n) % 2 = 0 := by
        have : n ^ 2 - n = n * (n - 1) := by
          zify [hle, show 1 ≤ n by omega]; ring
        rw [this]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · rw [Nat.mul_mod, h0]; norm_num
        · have : (n - 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, this]; norm_num
      omega
    apply two_pow_dvd_of_mul_odd hoddC
    rw [hval]
    have hnp1Z : (((n + 1) ^ 2 : ℕ) : ℤ) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 := by
      exact_mod_cast hexp.symm
    rw [hnp1Z]
    rcases hbin_even with ⟨q, hq⟩
    refine ⟨(m : ℤ) ^ 2 * q, ?_⟩
    rw [hq, pow_succ]
    ring
  have hG_2dvd : (2 ^ (2 * e + 1) : ℤ) ∣ (-1 : ℤ) ^ n * coeff n (G ^ ((n + 1) ^ 2)) := by
    have hcongr' : (2 ^ (2 * e + 1) : ℤ) ∣
        (-1 : ℤ) ^ n * coeff n (G ^ ((n + 1) ^ 2)) -
        (-1 : ℤ) ^ n * coeff n (FP (-1) ^ ((n + 1) ^ 2)) := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hcongr _
    have := dvd_add hcongr' hT_dvd
    simpa using this
  have hG_sqdvd : (((n : ℤ) + 1) ^ 2) ∣ (-1 : ℤ) ^ n * coeff n (G ^ ((n + 1) ^ 2)) :=
    dvd_mul_of_dvd_right (sq_succ_dvd_coeff_pow G n (by omega)) _
  rcases hG_sqdvd with ⟨q, hq⟩
  rw [hq] at hG_2dvd
  have hnp1Z : (((n : ℤ) + 1) ^ 2) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 := by
    have : (((n + 1) ^ 2 : ℕ) : ℤ) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 := by
      exact_mod_cast hexp.symm
    push_cast at this
    exact this
  rw [hnp1Z] at hG_2dvd
  have h2mq : (2 : ℤ) ∣ (m : ℤ) ^ 2 * q := by
    rcases hG_2dvd with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hpos : (2 ^ (2 * e) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [pow_succ] at hr
    calc
      (2 ^ (2 * e) : ℤ) * ((m : ℤ) ^ 2 * q) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 * q := by ring
      _ = (2 ^ (2 * e) : ℤ) * 2 * r := hr
      _ = (2 ^ (2 * e) : ℤ) * (2 * r) := by ring
  have hm2odd : ((m : ℤ) ^ 2) % 2 = 1 ∨ ((m : ℤ) ^ 2) % 2 = -1 := by
    left
    have : (m ^ 2) % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hodd]
    exact_mod_cast this
  have h2q : (2 : ℤ) ∣ q := by
    simpa using two_pow_dvd_of_mul_odd (r := 1) hm2odd (by simpa using h2mq)
  rcases h2q with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  rw [hq]; ring

end OMA.P_oeis_a294475

theorem OMA.solution : type_of% @OMA.S_oeis_a294475.main :=
  OMA.P_oeis_a294475.main_proof
