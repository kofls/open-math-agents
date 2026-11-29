import OMAStatements.S_oeis_a295766

namespace OMA.P_oeis_a295766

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
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

private lemma binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

private lemma binom_one_right (n : ℕ) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, binom_zero_right, ih]
    omega

private lemma binom_symm {n k : ℕ} (h : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [binom_self, binom_zero_right]
    · by_cases hkn : k = n + 1
      · subst hkn; simp [binom_self, binom_zero_right]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hsub : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : binom n (n - (j + 1)) = binom n (j + 1) := ih (by omega)
        have h2 : binom n (n - (j + 1) + 1) = binom n j := by
          have : n - (j + 1) + 1 = n - j := by omega
          rw [this]
          exact ih (by omega)
        rw [h1, h2, Nat.add_comm]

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

private def ballot : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | s + 1, k + 1 => (binom (s + 2 * k + 2) (k + 1) : ℤ) - (binom (s + 2 * k + 2) k : ℤ)

private lemma ballot_zero_right (s : ℕ) : ballot s 0 = 1 := by
  cases s <;> rfl

private lemma ballot_rec (s k : ℕ) :
    ballot (s + 1) (k + 1) = ballot s (k + 1) + ballot (s + 2) k := by
  cases s with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [ballot, Nat.zero_add]
      have h1 : binom (2 * (k + 1) + 2) (k + 2) =
          binom (2 * k + 3) (k + 1) + binom (2 * k + 3) (k + 2) := by
        have : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
        rw [this]; rfl
      have h2 : binom (2 * (k + 1) + 2) (k + 1) =
          binom (2 * k + 3) k + binom (2 * k + 3) (k + 1) := by
        have : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
        rw [this]; rfl
      have h3 : binom (2 * k + 3) (k + 2) = binom (2 * k + 3) (k + 1) := by
        have := binom_symm (n := 2 * k + 3) (k := k + 1) (by omega)
        have heq : 2 * k + 3 - (k + 1) = k + 2 := by omega
        rw [heq] at this
        exact this
      have h4 : 1 + 2 * k + 2 = 2 * k + 3 := by omega
      rw [h1, h2, h3, h4]
      push_cast
      ring
  | succ s =>
    cases k with
    | zero =>
      simp only [ballot, Nat.mul_zero, Nat.add_zero]
      rw [binom_one_right, binom_one_right, binom_zero_right, binom_zero_right]
      push_cast
      ring
    | succ k =>
      simp only [ballot]
      have ha : s + 1 + 2 * (k + 1) + 2 = (s + 2 * (k + 1) + 2) + 1 := by omega
      have hb : s + 2 + 2 * k + 2 = s + 2 * (k + 1) + 2 := by omega
      rw [ha, hb]
      have h1 : binom ((s + 2 * (k + 1) + 2) + 1) (k + 2) =
          binom (s + 2 * (k + 1) + 2) (k + 1) + binom (s + 2 * (k + 1) + 2) (k + 2) := rfl
      have h2 : binom ((s + 2 * (k + 1) + 2) + 1) (k + 1) =
          binom (s + 2 * (k + 1) + 2) k + binom (s + 2 * (k + 1) + 2) (k + 1) := rfl
      rw [h1, h2]
      push_cast
      ring

private def catPow (s : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => ballot s k)

private lemma catPow_zero : catPow 0 = 1 := by
  ext k
  cases k with
  | zero => simp [catPow, ballot]
  | succ k => simp [catPow, ballot]

private lemma catPow_rec (s : ℕ) : catPow (s + 1) = catPow s + X * catPow (s + 2) := by
  ext k
  cases k with
  | zero =>
    simp [catPow, ballot_zero_right]
  | succ k =>
    simp only [catPow, coeff_mk, map_add, coeff_succ_X_mul]
    exact ballot_rec s k

private lemma catPow_mul_coeff (k : ℕ) :
    ∀ s t : ℕ, coeff k (catPow s * catPow t) = coeff k (catPow (s + t)) := by
  induction k with
  | zero =>
    intro s t
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]
    simp [catPow, ballot_zero_right]
  | succ k ih =>
    intro s
    induction s with
    | zero =>
      intro t
      rw [catPow_zero, one_mul, Nat.zero_add]
    | succ s ihs =>
      intro t
      rw [catPow_rec s, add_mul, map_add, mul_assoc, coeff_succ_X_mul, ihs t, ih (s + 2) t]
      have h : s + 1 + t = (s + t) + 1 := by omega
      have h2 : s + 2 + t = (s + t) + 2 := by omega
      rw [h, h2, catPow_rec (s + t), map_add, coeff_succ_X_mul]

private lemma catPow_mul (s t : ℕ) : catPow s * catPow t = catPow (s + t) := by
  ext k
  exact catPow_mul_coeff k s t

private lemma catPow_eq_pow (s : ℕ) : catPow 1 ^ s = catPow s := by
  induction s with
  | zero => simp [catPow_zero]
  | succ s ih =>
    rw [pow_succ, ih, catPow_mul]

private lemma coeff_cat_pow (s k : ℕ) : coeff k (catPow 1 ^ s) = ballot s k := by
  rw [catPow_eq_pow, catPow, coeff_mk]

private lemma add_mul_ballot (s k : ℕ) (hs : 1 ≤ s) :
    ((s + k : ℕ) : ℤ) * ballot s k = (s : ℤ) * (binom (s + 2 * k - 1) k : ℤ) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  cases k with
  | zero =>
    simp [ballot_zero_right, binom_zero_right]
  | succ j =>
    simp only [ballot]
    have hM : s' + 1 + 2 * (j + 1) - 1 = s' + 2 * j + 2 := by omega
    rw [hM]
    have habs := sub_mul_binom (s' + 2 * j + 2) j
    have hsub : s' + 2 * j + 2 - j = s' + 1 + (j + 1) := by omega
    rw [hsub] at habs
    have habsZ : ((s' + 1 + (j + 1) : ℕ) : ℤ) * (binom (s' + 2 * j + 2) j : ℤ) =
        ((j + 1 : ℕ) : ℤ) * (binom (s' + 2 * j + 2) (j + 1) : ℤ) := by
      exact_mod_cast habs
    push_cast at habsZ ⊢
    linarith

private lemma add_two_mul_ballot (s k : ℕ) (hs : 1 ≤ s) :
    ((s + 2 * k : ℕ) : ℤ) * ballot s k = (s : ℤ) * (binom (s + 2 * k) k : ℤ) := by
  have h1 := add_mul_ballot s k hs
  have h2 : (s + k) * binom (s + 2 * k) k = (s + 2 * k) * binom (s + 2 * k - 1) k := by
    cases k with
    | zero => simp [binom_zero_right]
    | succ j =>
      have hpos : s + 2 * (j + 1) = (s + 2 * (j + 1) - 1) + 1 := by omega
      have hsym1 := binom_symm (n := s + 2 * (j + 1)) (k := j + 1) (by omega)
      have hsym2 := binom_symm (n := s + 2 * (j + 1) - 1) (k := j + 1) (by omega)
      have hm := mul_binom_succ (s + 2 * (j + 1) - 1) (s + j)
      have he1 : s + j + 1 = s + 2 * (j + 1) - (j + 1) := by omega
      have he2 : s + j = s + 2 * (j + 1) - 1 - (j + 1) := by omega
      rw [← hpos] at hm
      rw [he1, hsym1, he2, hsym2] at hm
      have he3 : s + 2 * (j + 1) - (j + 1) = s + (j + 1) := by omega
      rw [he3] at hm
      exact hm
  have h2Z : ((s + k : ℕ) : ℤ) * (binom (s + 2 * k) k : ℤ) =
      ((s + 2 * k : ℕ) : ℤ) * (binom (s + 2 * k - 1) k : ℤ) := by
    exact_mod_cast h2
  have hne : ((s + k : ℕ) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    ((s + k : ℕ) : ℤ) * (((s + 2 * k : ℕ) : ℤ) * ballot s k)
        = ((s + 2 * k : ℕ) : ℤ) * (((s + k : ℕ) : ℤ) * ballot s k) := by ring
    _ = ((s + 2 * k : ℕ) : ℤ) * ((s : ℤ) * (binom (s + 2 * k - 1) k : ℤ)) := by rw [h1]
    _ = (s : ℤ) * (((s + 2 * k : ℕ) : ℤ) * (binom (s + 2 * k - 1) k : ℤ)) := by ring
    _ = (s : ℤ) * (((s + k : ℕ) : ℤ) * (binom (s + 2 * k) k : ℤ)) := by rw [← h2Z]
    _ = ((s + k : ℕ) : ℤ) * ((s : ℤ) * (binom (s + 2 * k) k : ℤ)) := by ring

private lemma ballot_step (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (k : ℤ) * ((s + k : ℕ) : ℤ) * ballot s k =
      ((s + 2 * k - 1 : ℕ) : ℤ) * ((s + 2 * k - 2 : ℕ) : ℤ) * ballot s (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 := add_mul_ballot s (j + 1) hs
  have h2 := add_two_mul_ballot s j hs
  have habs := mul_binom_succ (s + 2 * j) j
  have he1 : s + 2 * (j + 1) - 1 = s + 2 * j + 1 := by omega
  have he2 : s + 2 * (j + 1) - 2 = s + 2 * j := by omega
  have he3 : j + 1 - 1 = j := by omega
  rw [he1] at h1
  rw [he1, he2, he3]
  have habsZ : ((j + 1 : ℕ) : ℤ) * (binom (s + 2 * j + 1) (j + 1) : ℤ) =
      ((s + 2 * j + 1 : ℕ) : ℤ) * (binom (s + 2 * j) j : ℤ) := by
    exact_mod_cast habs
  calc
    ((j + 1 : ℕ) : ℤ) * ((s + (j + 1) : ℕ) : ℤ) * ballot s (j + 1)
        = ((j + 1 : ℕ) : ℤ) * (((s + (j + 1) : ℕ) : ℤ) * ballot s (j + 1)) := by ring
    _ = ((j + 1 : ℕ) : ℤ) * ((s : ℤ) * (binom (s + 2 * j + 1) (j + 1) : ℤ)) := by rw [h1]
    _ = (s : ℤ) * (((j + 1 : ℕ) : ℤ) * (binom (s + 2 * j + 1) (j + 1) : ℤ)) := by ring
    _ = (s : ℤ) * (((s + 2 * j + 1 : ℕ) : ℤ) * (binom (s + 2 * j) j : ℤ)) := by rw [habsZ]
    _ = ((s + 2 * j + 1 : ℕ) : ℤ) * ((s : ℤ) * (binom (s + 2 * j) j : ℤ)) := by ring
    _ = ((s + 2 * j + 1 : ℕ) : ℤ) * (((s + 2 * j : ℕ) : ℤ) * ballot s j) := by rw [← h2]
    _ = ((s + 2 * j + 1 : ℕ) : ℤ) * ((s + 2 * j : ℕ) : ℤ) * ballot s j := by ring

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

private lemma ballot_congr_a295766 (n e m : ℕ) (hn : 2 ≤ n)
    (hfac : n = 2 ^ e * m) (hodd : m % 2 = 1) :
    (2 ^ (2 * e + 1) : ℤ) ∣
      ballot (3 * n ^ 2) (n - 1) - (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2) := by
  cases e with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, pow_one]
    have hnodd : n % 2 = 1 := by simp at hfac; omega
    have h3nodd : (3 * n ^ 2) % 2 = 1 := by
      have : n ^ 2 % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hnodd]
      omega
    have hmul1 := add_two_mul_ballot (3 * n ^ 2) (n - 1) (by nlinarith)
    have hmul2 := add_two_mul_ballot (3 * n ^ 2) (n - 2) (by nlinarith)
    have hpar1 : ballot (3 * n ^ 2) (n - 1) % 2 =
        ((binom (3 * n ^ 2 + 2 * (n - 1)) (n - 1) : ℤ) % 2) := by
      have h1 : (((3 * n ^ 2 + 2 * (n - 1) : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 1)) % 2 =
          (((3 * n ^ 2 : ℕ) : ℤ) * (binom (3 * n ^ 2 + 2 * (n - 1)) (n - 1) : ℤ)) % 2 := by
        rw [hmul1]
      have ho1 : ((3 * n ^ 2 + 2 * (n - 1) : ℕ) : ℤ) % 2 = 1 := by omega
      have ho2 : ((3 * n ^ 2 : ℕ) : ℤ) % 2 = 1 := by omega
      rw [Int.mul_emod, ho1, one_mul, Int.emod_emod] at h1
      rw [Int.mul_emod, ho2, one_mul, Int.emod_emod] at h1
      exact h1
    have hpar2 : ballot (3 * n ^ 2) (n - 2) % 2 =
        ((binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ) % 2) := by
      have h1 : (((3 * n ^ 2 + 2 * (n - 2) : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 2)) % 2 =
          (((3 * n ^ 2 : ℕ) : ℤ) * (binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ)) % 2 := by
        rw [hmul2]
      have ho1 : ((3 * n ^ 2 + 2 * (n - 2) : ℕ) : ℤ) % 2 = 1 := by omega
      have ho2 : ((3 * n ^ 2 : ℕ) : ℤ) % 2 = 1 := by omega
      rw [Int.mul_emod, ho1, one_mul, Int.emod_emod] at h1
      rw [Int.mul_emod, ho2, one_mul, Int.emod_emod] at h1
      exact h1
    have hbin_eq : binom (3 * n ^ 2 + 2 * (n - 1)) (n - 1) % 2 =
        binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) % 2 := by
      by_cases hmod4 : n % 4 = 1
      · have hpos : 0 < n - 1 := by omega
        obtain ⟨a, u, hnm1, huodd⟩ := exists_two_pow_mul_odd (n - 1) hpos
        have ha : 2 ≤ a := by
          by_contra ha2
          have hcase : a = 0 ∨ a = 1 := by omega
          rcases hcase with rfl | rfl
          · simp at hnm1; omega
          · simp only [pow_one] at hnm1; omega
        have hN1_eq : 3 * n ^ 2 + 2 * (n - 1) = 3 * (n - 1) ^ 2 + 8 * (n - 1) + 3 := by
          zify [show 1 ≤ n by omega]; ring
        have hN1_div : ((3 * n ^ 2 + 2 * (n - 1)) / 2 ^ a) % 2 = 0 := by
          have hpow_ge : 4 ≤ 2 ^ a := by
            calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
          have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
          have hdiv_eq : 3 * n ^ 2 + 2 * (n - 1) =
              2 ^ a * (2 * (3 * 2 ^ (a - 1) * u ^ 2 + 4 * u)) + 3 := by
            rw [hN1_eq, hnm1]
            calc
              3 * (2 ^ a * u) ^ 2 + 8 * (2 ^ a * u) + 3
                  = 2 ^ a * (3 * 2 ^ a * u ^ 2 + 8 * u) + 3 := by ring
              _ = 2 ^ a * (3 * (2 * 2 ^ (a - 1)) * u ^ 2 + 8 * u) + 3 := by rw [← hpa]
              _ = 2 ^ a * (2 * (3 * 2 ^ (a - 1) * u ^ 2 + 4 * u)) + 3 := by ring
          rw [hdiv_eq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          omega
        have hK1_div : ((n - 1) / 2 ^ a) % 2 = 1 := by
          rw [hnm1, Nat.mul_div_cancel_left _ (by positivity)]
          exact huodd
        have h1 : binom (3 * n ^ 2 + 2 * (n - 1)) (n - 1) % 2 = 0 :=
          binom_even_of_bit a _ _ hN1_div hK1_div
        have hN2_div : ((3 * n ^ 2 + 2 * (n - 2)) / 2 ^ 1) % 2 = 0 := by
          have hN2_eq : 3 * n ^ 2 + 2 * (n - 2) = 3 * (n - 1) ^ 2 + 8 * (n - 1) + 1 := by
            zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
          rw [hN2_eq, pow_one]
          have : 4 ∣ (n - 1) := by omega
          rcases this with ⟨t, ht⟩
          rw [ht]
          have h4 : 3 * (4 * t) ^ 2 + 8 * (4 * t) + 1 = 4 * (12 * t ^ 2 + 8 * t) + 1 := by ring
          rw [h4]
          omega
        have hK2_div : ((n - 2) / 2 ^ 1) % 2 = 1 := by
          rw [pow_one]; omega
        have h2 : binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) % 2 = 0 :=
          binom_even_of_bit 1 _ _ hN2_div hK2_div
        rw [h1, h2]
      · have hmod4' : n % 4 = 3 := by omega
        set t := n / 4
        have hnt : n = 4 * t + 3 := by omega
        set Q := 12 * t ^ 2 + 20 * t + 7
        have hN1 : 3 * n ^ 2 + 2 * (n - 1) = 4 * Q + 3 := by
          have : 1 ≤ n := by omega
          dsimp only [Q]
          zify [this]; rw [show (n : ℤ) = 4 * (t : ℤ) + 3 by exact_mod_cast hnt]; ring
        have hN2 : 3 * n ^ 2 + 2 * (n - 2) = 4 * Q + 1 := by
          have : 2 ≤ n := by omega
          dsimp only [Q]
          zify [this]; rw [show (n : ℤ) = 4 * (t : ℤ) + 3 by exact_mod_cast hnt]; ring
        have hK1 : n - 1 = 4 * t + 2 := by omega
        have hK2 : n - 2 = 4 * t + 1 := by omega
        rw [hN1, hN2, hK1, hK2]
        have hL1 : binom (4 * Q + 3) (4 * t + 2) % 2 = binom Q t % 2 := by
          have h1 := (lucas_two_aux (2 * Q + 1)).2.2.1 (2 * t + 1)
          have h2 := (lucas_two_aux Q).2.2.2 t
          have ha : 2 * (2 * Q + 1) + 1 = 4 * Q + 3 := by omega
          have hb : 2 * (2 * t + 1) = 4 * t + 2 := by omega
          rw [ha, hb] at h1
          rw [h1, h2]
        have hL2 : binom (4 * Q + 1) (4 * t + 1) % 2 = binom Q t % 2 := by
          have h1 := (lucas_two_aux (2 * Q)).2.2.2 (2 * t)
          have h2 := (lucas_two_aux Q).1 t
          have ha : 2 * (2 * Q) + 1 = 4 * Q + 1 := by omega
          have hb : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
          rw [ha, hb] at h1
          rw [h1, h2]
        rw [hL1, hL2]
    have hballot_mod : ballot (3 * n ^ 2) (n - 1) % 2 = ballot (3 * n ^ 2) (n - 2) % 2 := by
      rw [hpar1, hpar2]
      exact_mod_cast hbin_eq
    have hn2odd : ((n : ℤ) ^ 2) % 2 = 1 := by
      have : n ^ 2 % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hnodd]
      exact_mod_cast this
    have hdiff_mod : (ballot (3 * n ^ 2) (n - 1) - (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2)) % 2 =
        0 := by
      rw [Int.sub_emod, Int.mul_emod, hn2odd, one_mul, Int.emod_emod, hballot_mod, sub_self,
        Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hdiff_mod
  | succ e' =>
    have hneven : n % 2 = 0 := by
      rw [hfac, pow_succ, mul_comm (2 ^ e') 2, mul_assoc]
      omega
    have hstep := ballot_step (3 * n ^ 2) (n - 1) (by nlinarith) (by omega)
    have hmul_eq :
        ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
          (ballot (3 * n ^ 2) (n - 1) - (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2)) =
        (-3 * (n : ℤ) ^ 5 + 11 * (n : ℤ) ^ 4 + 14 * (n : ℤ) ^ 3 - 18 * (n : ℤ) ^ 2 -
          14 * (n : ℤ) + 12) * ballot (3 * n ^ 2) (n - 2) := by
      have h1 : ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
            ballot (3 * n ^ 2) (n - 1) =
          ((3 * n ^ 2 + 2 * (n - 1) - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + 2 * (n - 1) - 2 : ℕ) : ℤ) *
            ballot (3 * n ^ 2) (n - 2) := by
        simpa [show n - 1 - 1 = n - 2 by omega] using hstep
      have hz1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hz2 : ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) = 3 * (n : ℤ) ^ 2 + (n : ℤ) - 1 := by
        push_cast; omega
      have hz3 : ((3 * n ^ 2 + 2 * (n - 1) - 1 : ℕ) : ℤ) =
          3 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 3 := by
        zify [show 1 ≤ n by omega, show 1 ≤ 3 * n ^ 2 + 2 * (n - 1) by nlinarith]; ring
      have hz4 : ((3 * n ^ 2 + 2 * (n - 1) - 2 : ℕ) : ℤ) =
          3 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 4 := by
        zify [show 1 ≤ n by omega, show 2 ≤ 3 * n ^ 2 + 2 * (n - 1) by nlinarith]; ring
      calc
        ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
            (ballot (3 * n ^ 2) (n - 1) - (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2))
            = ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
                ballot (3 * n ^ 2) (n - 1) -
              (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
                ballot (3 * n ^ 2) (n - 2) := by ring
        _ = ((3 * n ^ 2 + 2 * (n - 1) - 1 : ℕ) : ℤ) *
              ((3 * n ^ 2 + 2 * (n - 1) - 2 : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 2) -
              (n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ) *
                ballot (3 * n ^ 2) (n - 2) := by rw [h1]
        _ = (-3 * (n : ℤ) ^ 5 + 11 * (n : ℤ) ^ 4 + 14 * (n : ℤ) ^ 3 - 18 * (n : ℤ) ^ 2 -
              14 * (n : ℤ) + 12) * ballot (3 * n ^ 2) (n - 2) := by
            rw [hz1, hz2, hz3, hz4]; ring
    have hoddL : (((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ)) % 2 = 1 ∨
        (((n - 1 : ℕ) : ℤ) * ((3 * n ^ 2 + (n - 1) : ℕ) : ℤ)) % 2 = -1 := by
      left
      have h1 : (n - 1) % 2 = 1 := by omega
      have h2 : (3 * n ^ 2 + (n - 1)) % 2 = 1 := by
        have : n ^ 2 % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, hneven]
        omega
      have : ((n - 1) * (3 * n ^ 2 + (n - 1))) % 2 = 1 := by
        rw [Nat.mul_mod, h1, h2]
      exact_mod_cast this
    apply two_pow_dvd_of_mul_odd hoddL
    rw [hmul_eq]
    cases e' with
    | zero =>
      simp only [Nat.zero_add]
      have hm2 : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      rcases hm2 with ⟨t, rfl⟩
      have hnZ : (n : ℤ) = 4 * (t : ℤ) + 2 := by
        norm_num at hfac
        omega
      refine dvd_mul_of_dvd_left ?_ _
      refine ⟨-384 * (t : ℤ) ^ 5 - 608 * (t : ℤ) ^ 4 - 144 * (t : ℤ) ^ 3 +
        180 * (t : ℤ) ^ 2 + 97 * (t : ℤ) + 13, ?_⟩
      rw [hnZ]
      norm_num
      ring
    | succ r =>
      have ht_def : ∃ t : ℕ, n = 4 * t ∧ 1 ≤ t := by
        refine ⟨2 ^ r * m, ?_, ?_⟩
        · rw [hfac, pow_succ, pow_succ]; ring
        · have : 1 ≤ m := by omega
          have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
          nlinarith
      rcases ht_def with ⟨t, hnt, ht1⟩
      have hpoly4 : (4 : ℤ) ∣
          (-3 * (n : ℤ) ^ 5 + 11 * (n : ℤ) ^ 4 + 14 * (n : ℤ) ^ 3 - 18 * (n : ℤ) ^ 2 -
            14 * (n : ℤ) + 12) := by
        refine ⟨-768 * (t : ℤ) ^ 5 + 704 * (t : ℤ) ^ 4 + 224 * (t : ℤ) ^ 3 -
          72 * (t : ℤ) ^ 2 - 14 * (t : ℤ) + 3, ?_⟩
        have hnZ : (n : ℤ) = 4 * (t : ℤ) := by exact_mod_cast hnt
        rw [hnZ]; ring
      have hbal_dvd : (2 ^ (2 * r + 3) : ℤ) ∣ ballot (3 * n ^ 2) (n - 2) := by
        have hmul := add_two_mul_ballot (3 * n ^ 2) (n - 2) (by nlinarith)
        have hN_eq : 3 * n ^ 2 + 2 * (n - 2) = 4 * (12 * t ^ 2 + 2 * t - 1) := by
          have : 1 ≤ 12 * t ^ 2 + 2 * t := by nlinarith
          have : 2 ≤ n := by omega
          zify [this, show 1 ≤ 12 * t ^ 2 + 2 * t by nlinarith]
          have hnZ : (n : ℤ) = 4 * (t : ℤ) := by exact_mod_cast hnt
          rw [hnZ]; ring
        have hN_div : ((3 * n ^ 2 + 2 * (n - 2)) / 2 ^ 1) % 2 = 0 := by
          rw [hN_eq, pow_one]
          omega
        have hK_div : ((n - 2) / 2 ^ 1) % 2 = 1 := by
          rw [hnt, pow_one]
          omega
        have hbin : binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) % 2 = 0 :=
          binom_even_of_bit 1 _ _ hN_div hK_div
        have hbinZ : (2 : ℤ) ∣ (binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ) := by omega
        have hpow_fac : (3 * (n : ℤ) ^ 2) = 4 * (2 ^ (2 * r + 2) : ℤ) * (3 * (m : ℤ) ^ 2) := by
          have hnZ : (n : ℤ) = (2 ^ (r + 2) : ℤ) * (m : ℤ) := by exact_mod_cast hfac
          rw [hnZ]
          have h2p : ((2 : ℤ) ^ (r + 2)) ^ 2 = 4 * (2 : ℤ) ^ (2 * r + 2) := by
            rw [← pow_mul]
            have : (r + 2) * 2 = (2 * r + 2) + 2 := by omega
            rw [this, pow_add]
            norm_num; ring
          calc
            3 * ((2 : ℤ) ^ (r + 2) * (m : ℤ)) ^ 2
                = 3 * (((2 : ℤ) ^ (r + 2)) ^ 2 * (m : ℤ) ^ 2) := by ring
            _ = 3 * (4 * (2 : ℤ) ^ (2 * r + 2) * (m : ℤ) ^ 2) := by rw [h2p]
            _ = 4 * (2 : ℤ) ^ (2 * r + 2) * (3 * (m : ℤ) ^ 2) := by ring
        have hcancel :
            ((12 * t ^ 2 + 2 * t - 1 : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 2) =
              (2 ^ (2 * r + 2) : ℤ) * (3 * (m : ℤ) ^ 2) *
                (binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ) := by
          apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          have hN_cast : ((3 * n ^ 2 + 2 * (n - 2) : ℕ) : ℤ) =
              4 * ((12 * t ^ 2 + 2 * t - 1 : ℕ) : ℤ) := by
            exact_mod_cast hN_eq
          calc
            4 * (((12 * t ^ 2 + 2 * t - 1 : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 2))
                = ((3 * n ^ 2 + 2 * (n - 2) : ℕ) : ℤ) * ballot (3 * n ^ 2) (n - 2) := by
                  rw [hN_cast]; ring
            _ = (3 * (n : ℤ) ^ 2) * (binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ) := by
                  simpa using hmul
            _ = 4 * ((2 ^ (2 * r + 2) : ℤ) * (3 * (m : ℤ) ^ 2) *
                  (binom (3 * n ^ 2 + 2 * (n - 2)) (n - 2) : ℤ)) := by rw [hpow_fac]; ring
        have hoddC : (((12 * t ^ 2 + 2 * t - 1 : ℕ) : ℤ) % 2 = 1) ∨
            (((12 * t ^ 2 + 2 * t - 1 : ℕ) : ℤ) % 2 = -1) := by
          left
          have : 1 ≤ 12 * t ^ 2 + 2 * t := by nlinarith
          omega
        apply two_pow_dvd_of_mul_odd hoddC
        rw [hcancel]
        rcases hbinZ with ⟨q, hq⟩
        refine ⟨3 * (m : ℤ) ^ 2 * q, ?_⟩
        rw [hq, show 2 * r + 3 = (2 * r + 2) + 1 by omega, pow_succ]
        ring
      have hpow_eq : (2 : ℤ) ^ (2 * (r + 2) + 1) = 4 * (2 : ℤ) ^ (2 * r + 3) := by
        have : 2 * (r + 2) + 1 = (2 * r + 3) + 2 := by omega
        rw [this, pow_add]
        norm_num; ring
      rw [hpow_eq]
      exact mul_dvd_mul hpoly4 hbal_dvd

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

private lemma coeff_pert_pow {B : PowerSeries ℤ} (hB0 : constantCoeff B = 1)
    (d : ℤ) (m : ℕ) (hm : 1 ≤ m) (s : ℕ) :
    (∀ j < m, coeff j ((B + PowerSeries.C d * X ^ m) ^ s) = coeff j (B ^ s)) ∧
    coeff m ((B + PowerSeries.C d * X ^ m) ^ s) = coeff m (B ^ s) + (s : ℤ) * d := by
  induction s with
  | zero =>
    refine ⟨fun j _ => rfl, ?_⟩
    simp
  | succ s ih =>
    rcases ih with ⟨ihlt, iheq⟩
    set B' := B + PowerSeries.C d * X ^ m
    have hsplit : B' ^ (s + 1) = B' ^ s * B + B' ^ s * (PowerSeries.C d * X ^ m) := by
      rw [pow_succ, mul_add]
    have h0 : coeff 0 (B' ^ s) = 1 := by
      rw [ihlt 0 (by omega), coeff_zero_eq_constantCoeff, map_pow, hB0, one_pow]
    have hlt : ∀ j < m, coeff j (B' ^ (s + 1)) = coeff j (B ^ (s + 1)) := by
      intro j hj
      rw [hsplit, map_add]
      have hterm2 : coeff j (B' ^ s * (PowerSeries.C d * X ^ m)) = 0 := by
        rw [← mul_assoc, mul_comm (B' ^ s) (PowerSeries.C d), mul_assoc, coeff_C_mul]
        rw [mul_comm (B' ^ s) (X ^ m), coeff_X_pow_mul']
        simp [show ¬ m ≤ j by omega]
      rw [hterm2, add_zero, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hx1 : x.1 < m := by
        have := Finset.mem_antidiagonal.mp hx
        omega
      rw [ihlt x.1 hx1]
    have heq : coeff m (B' ^ (s + 1)) = coeff m (B ^ (s + 1)) + ((s + 1 : ℕ) : ℤ) * d := by
      rw [hsplit, map_add]
      have hterm2 : coeff m (B' ^ s * (PowerSeries.C d * X ^ m)) = d := by
        rw [← mul_assoc, mul_comm (B' ^ s) (PowerSeries.C d), mul_assoc, coeff_C_mul]
        rw [mul_comm (B' ^ s) (X ^ m), coeff_X_pow_mul']
        simp [h0]
      rw [hterm2, pow_succ, coeff_mul, coeff_mul]
      have hmem : (m, 0) ∈ Finset.antidiagonal m := by simp
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hsum : ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), coeff x.1 (B' ^ s) * coeff x.2 B =
          ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), coeff x.1 (B ^ s) * coeff x.2 B := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ (m, 0) := (Finset.mem_erase.mp hx).1
        have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx1 : x.1 < m := by
          rcases x with ⟨a, b⟩
          by_contra hge
          have ha : a = m := by omega
          have hb : b = 0 := by omega
          exact hne (Prod.ext ha hb)
        rw [ihlt x.1 hx1]
      rw [hsum, iheq]
      have hB0' : coeff 0 B = 1 := by rw [coeff_zero_eq_constantCoeff]; exact hB0
      rw [hB0']
      push_cast
      ring
    exact ⟨hlt, heq⟩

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

private lemma odd_coeff_cat_iff (k : ℕ) :
    Odd (coeff k (catPow 1)) ↔ ∃ j : ℕ, k + 1 = 2 ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hcat_eq : catPow 1 = 1 + X * catPow 1 ^ 2 := by
      have h := catPow_rec 0
      rw [catPow_zero, ← catPow_eq_pow 2] at h
      exact h
    cases k with
    | zero =>
      have h0 : coeff 0 (catPow 1) = 1 := by simp [catPow, ballot_zero_right]
      rw [h0]
      exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => odd_one⟩
    | succ k' =>
      rw [hcat_eq, map_add, coeff_one, if_neg (Nat.succ_ne_zero k'), zero_add, coeff_succ_X_mul]
      rcases Nat.even_or_odd' k' with ⟨m, rfl | rfl⟩
      · have hmod := (coeff_sq_mod_two (catPow 1) m).1
        have hiff : Odd (coeff (2 * m) (catPow 1 ^ 2)) ↔ Odd (coeff m (catPow 1)) := by
          simp only [Int.odd_iff]
          omega
        rw [hiff, ih m (by omega)]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨j + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j =>
            refine ⟨j, ?_⟩
            rw [pow_succ] at hj
            omega
      · have hmod := (coeff_sq_mod_two (catPow 1) m).2
        have hnotodd : ¬ Odd (coeff (2 * m + 1) (catPow 1 ^ 2)) := by
          simp only [Int.odd_iff]
          omega
        refine ⟨fun h => (hnotodd h).elim, ?_⟩
        rintro ⟨j, hj⟩
        cases j with
        | zero => simp at hj
        | succ j =>
          rw [pow_succ] at hj
          omega

private lemma odd_coeff_cat3_iff (k : ℕ) :
    Odd (coeff k (catPow 3)) ↔ (∃ j : ℕ, k + 2 = 2 ^ j) ∨ (∃ j : ℕ, k + 3 = 2 ^ j) := by
  have h1 : coeff (k + 1) (catPow 1) = coeff k (catPow 2) := by
    have := congrArg (coeff (k + 1)) (catPow_rec 0)
    rw [catPow_zero, map_add, coeff_one, if_neg (Nat.succ_ne_zero k), coeff_succ_X_mul] at this
    simpa [Nat.zero_add] using this
  have h2 : coeff (k + 2) (catPow 1) = coeff (k + 1) (catPow 2) := by
    have := congrArg (coeff (k + 2)) (catPow_rec 0)
    rw [catPow_zero, map_add, coeff_one, if_neg (Nat.succ_ne_zero (k + 1)), coeff_succ_X_mul] at this
    simpa [Nat.zero_add] using this
  have h3 : coeff (k + 1) (catPow 2) = coeff (k + 1) (catPow 1) + coeff k (catPow 3) := by
    have := congrArg (coeff (k + 1)) (catPow_rec 1)
    rw [map_add, coeff_succ_X_mul] at this
    exact this
  have hdiff : coeff k (catPow 3) = coeff (k + 2) (catPow 1) - coeff (k + 1) (catPow 1) := by
    linarith
  have ho1 := odd_coeff_cat_iff (k + 1)
  have ho2 := odd_coeff_cat_iff (k + 2)
  have hnotboth : ¬ ((∃ j : ℕ, k + 2 = 2 ^ j) ∧ (∃ j : ℕ, k + 3 = 2 ^ j)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have : 2 ^ b = 2 ^ a + 1 := by omega
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [pow_succ, pow_succ] at this
        omega
  rw [hdiff]
  simp only [Int.odd_iff] at ho1 ho2 ⊢
  constructor
  · intro h
    by_cases h1odd : coeff (k + 1) (catPow 1) % 2 = 1
    · exact Or.inl (ho1.mp h1odd)
    · have h2odd : coeff (k + 2) (catPow 1) % 2 = 1 := by omega
      exact Or.inr (ho2.mp h2odd)
  · rintro (h | h)
    · have h1odd : coeff (k + 1) (catPow 1) % 2 = 1 := ho1.mpr h
      have h2even : coeff (k + 2) (catPow 1) % 2 ≠ 1 := fun h2 =>
        hnotboth ⟨h, ho2.mp h2⟩
      omega
    · have h2odd : coeff (k + 2) (catPow 1) % 2 = 1 := ho2.mpr h
      have h1even : coeff (k + 1) (catPow 1) % 2 ≠ 1 := fun h1 =>
        hnotboth ⟨ho1.mp h1, h⟩
      omega

private lemma main_proof :
    ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 →
      PowerSeries.coeff 1 A = 1 →
      (∀ n : ℕ, 2 ≤ n →
        PowerSeries.coeff (n - 1) (A ^ (n ^ 2)) =
          (n : ℤ) ^ 2 * PowerSeries.coeff (n - 2) (A ^ (n ^ 2))) →
      ∀ k : ℕ, Odd (PowerSeries.coeff k A) ↔
        (∃ j : ℕ, k + 2 = 2 ^ j) ∨ (∃ j : ℕ, k + 3 = 2 ^ j) := by
  intro A hA0 _hA1 hArec
  have hcongr : ∀ k : ℕ, (2 : ℤ) ∣ (coeff k A - coeff k (catPow 3)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        rw [coeff_zero_eq_constantCoeff, hA0]
        have hC0 : constantCoeff (catPow 3) = 1 := by
          rw [← coeff_zero_eq_constantCoeff]; simp [catPow, ballot_zero_right]
        rw [hC0, sub_self]
        exact dvd_zero 2
      | succ k' =>
        set n := k' + 2
        have hn2 : 2 ≤ n := by omega
        obtain ⟨e, m, hfac, hodd⟩ := exists_two_pow_mul_odd n (by omega)
        set d : ℤ := coeff (n - 1) A - coeff (n - 1) (catPow 3)
        set B' : PowerSeries ℤ := catPow 3 + PowerSeries.C d * X ^ (n - 1)
        have hAB' : ∀ j < n, (2 : ℤ) ∣ coeff j (A - B') := by
          intro j hj
          rw [map_sub]
          by_cases hlt : j < n - 1
          · have hB'j : coeff j B' = coeff j (catPow 3) := by
              simp only [B', map_add, coeff_C_mul, coeff_X_pow]
              rw [if_neg (by omega), mul_zero, add_zero]
            rw [hB'j]
            exact ih j (by omega)
          · have hjeq : j = n - 1 := by omega
            subst hjeq
            have hB'j : coeff (n - 1) B' = coeff (n - 1) A := by
              dsimp only [B', d]
              rw [map_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
              ring
            rw [hB'j, sub_self]
            exact dvd_zero 2
        have hlift1 := two_pow_lift hAB' (2 * e)
        have hlift2 := dvd_coeff_pow_sub hlift1 (m ^ 2)
        have hexp : 2 ^ (2 * e) * m ^ 2 = n ^ 2 := by
          rw [hfac, mul_pow, ← pow_mul, mul_comm e 2]
        have hpow_eq : ∀ F : PowerSeries ℤ, (F ^ (2 ^ (2 * e))) ^ (m ^ 2) = F ^ (n ^ 2) := by
          intro F
          rw [← pow_mul, hexp]
        have hnm1 : (2 ^ (2 * e + 1) : ℤ) ∣
            coeff (n - 1) (A ^ (n ^ 2)) - coeff (n - 1) (B' ^ (n ^ 2)) := by
          have := hlift2 (n - 1) (by omega)
          rw [hpow_eq, hpow_eq, map_sub] at this
          exact this
        have hnm2 : (2 ^ (2 * e + 1) : ℤ) ∣
            coeff (n - 2) (A ^ (n ^ 2)) - coeff (n - 2) (B' ^ (n ^ 2)) := by
          have := hlift2 (n - 2) (by omega)
          rw [hpow_eq, hpow_eq, map_sub] at this
          exact this
        have hC0 : constantCoeff (catPow 3) = 1 := by
          rw [← coeff_zero_eq_constantCoeff]; simp [catPow, ballot_zero_right]
        have hpert := coeff_pert_pow hC0 d (n - 1) (by omega) (n ^ 2)
        have hcat3pow : catPow 3 ^ (n ^ 2) = catPow 1 ^ (3 * n ^ 2) := by
          rw [← catPow_eq_pow 3, ← pow_mul]
        have hB'm1 : coeff (n - 1) (B' ^ (n ^ 2)) =
            ballot (3 * n ^ 2) (n - 1) + ((n ^ 2 : ℕ) : ℤ) * d := by
          rw [hpert.2, hcat3pow, coeff_cat_pow]
        have hB'm2 : coeff (n - 2) (B' ^ (n ^ 2)) = ballot (3 * n ^ 2) (n - 2) := by
          rw [hpert.1 (n - 2) (by omega), hcat3pow, coeff_cat_pow]
        have hcomb : (2 ^ (2 * e + 1) : ℤ) ∣
            (coeff (n - 1) (A ^ (n ^ 2)) - (n : ℤ) ^ 2 * coeff (n - 2) (A ^ (n ^ 2))) -
            (coeff (n - 1) (B' ^ (n ^ 2)) - (n : ℤ) ^ 2 * coeff (n - 2) (B' ^ (n ^ 2))) := by
          have heq : (coeff (n - 1) (A ^ (n ^ 2)) - (n : ℤ) ^ 2 * coeff (n - 2) (A ^ (n ^ 2))) -
              (coeff (n - 1) (B' ^ (n ^ 2)) - (n : ℤ) ^ 2 * coeff (n - 2) (B' ^ (n ^ 2))) =
              (coeff (n - 1) (A ^ (n ^ 2)) - coeff (n - 1) (B' ^ (n ^ 2))) -
              (n : ℤ) ^ 2 * (coeff (n - 2) (A ^ (n ^ 2)) - coeff (n - 2) (B' ^ (n ^ 2))) := by ring
          rw [heq]
          exact dvd_sub hnm1 (dvd_mul_of_dvd_right hnm2 _)
        rw [hArec n hn2, sub_self, zero_sub, dvd_neg, hB'm1, hB'm2] at hcomb
        have hbal := ballot_congr_a295766 n e m hn2 hfac hodd
        have hnd : (2 ^ (2 * e + 1) : ℤ) ∣ ((n ^ 2 : ℕ) : ℤ) * d := by
          have heq : ((n ^ 2 : ℕ) : ℤ) * d =
              (ballot (3 * n ^ 2) (n - 1) + ((n ^ 2 : ℕ) : ℤ) * d -
                (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2)) -
              (ballot (3 * n ^ 2) (n - 1) - (n : ℤ) ^ 2 * ballot (3 * n ^ 2) (n - 2)) := by ring
          rw [heq]
          exact dvd_sub hcomb hbal
        have hn2eq : ((n ^ 2 : ℕ) : ℤ) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 := by
          exact_mod_cast hexp.symm
        rw [hn2eq] at hnd
        have h2md : (2 : ℤ) ∣ (m : ℤ) ^ 2 * d := by
          rcases hnd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpos : (2 ^ (2 * e) : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpos
          rw [pow_succ] at hq
          calc
            (2 ^ (2 * e) : ℤ) * ((m : ℤ) ^ 2 * d) = (2 ^ (2 * e) : ℤ) * (m : ℤ) ^ 2 * d := by ring
            _ = (2 ^ (2 * e) : ℤ) * 2 * q := hq
            _ = (2 ^ (2 * e) : ℤ) * (2 * q) := by ring
        have hm2odd : ((m : ℤ) ^ 2) % 2 = 1 ∨ ((m : ℤ) ^ 2) % 2 = -1 := by
          left
          have : (m ^ 2) % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hodd]
          exact_mod_cast this
        have hd2 : (2 : ℤ) ∣ d := by
          simpa using two_pow_dvd_of_mul_odd (r := 1) hm2odd (by simpa using h2md)
        simpa [d, n] using hd2
  intro k
  have hodd_iff : Odd (coeff k A) ↔ Odd (coeff k (catPow 3)) := by
    rcases hcongr k with ⟨q, hq⟩
    simp only [Int.odd_iff]
    omega
  rw [hodd_iff]
  exact odd_coeff_cat3_iff k

end OMA.P_oeis_a295766

theorem OMA.solution : type_of% @OMA.S_oeis_a295766.main :=
  OMA.P_oeis_a295766.main_proof
