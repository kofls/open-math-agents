import OMAStatements.S_mse_3290080

/-!
Proof of Math StackExchange 3290080 (`mse-3290080`):
For distinct positive integers `a, b`, `a^b = b^a + a + b ↔ a = 2 ∧ b = 5`.
Elementary natural-number proof:
1. `(a + 1)^a < 3 * a^a` for all `a ≥ 1`, via the binomial expansion and `k! ≥ 2^(k-1)`.
2. For `a ≥ 3` and `b ≥ a + 1`, induction on `b` gives `a^b > b^a + a + b`.
3. For `a > b ≥ 3`, swapping `(a, b)` gives `b^a > a^b`, impossible.
4. The remaining cases `a ≤ 2` or `b ≤ 2` are disposed of directly (`2^b > b^2 + b + 2` for `b ≥ 6`).
-/

namespace MSE3290080

private lemma two_pow_pred_le_fact : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_pred_le_fact (k + 1) (by omega)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih
      _ = (k + 2).factorial := rfl

private lemma choose_mul_two_pow_le (a k : ℕ) (hk : 1 ≤ k) :
    a.choose k * 2 ^ (k - 1) ≤ a ^ k := by
  have h2 : a.descFactorial k ≤ a ^ k := Nat.descFactorial_le_pow a k
  calc a.choose k * 2 ^ (k - 1)
      ≤ a.choose k * k.factorial := Nat.mul_le_mul_left _ (two_pow_pred_le_fact k hk)
    _ = a.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ a ^ k := h2

private lemma sum_range_two_pow (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma succ_pow_lt_three_mul_pow (a : ℕ) (ha : 1 ≤ a) :
    (a + 1) ^ a < 3 * a ^ a := by
  have hpow2_pos : 0 < 2 ^ (a - 1) := by positivity
  suffices h : 2 ^ (a - 1) * (a + 1) ^ a < 2 ^ (a - 1) * (3 * a ^ a) from
    Nat.lt_of_mul_lt_mul_left h
  rw [add_comm a 1, add_pow, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      2 ^ (a - 1) * (1 ^ k * a ^ (a - k) * a.choose k) ≤
        (if k = 0 then 2 ^ (a - 1) else 2 ^ (a - k)) * a ^ a := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [one_pow, one_mul]
    split_ifs with hk0
    · subst hk0
      simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one, le_refl]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : 2 ^ (a - 1) = 2 ^ (a - k) * 2 ^ (k - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_a : a ^ k * a ^ (a - k) = a ^ a := by
        rw [← pow_add]
        congr 1
        omega
      calc 2 ^ (a - 1) * (a ^ (a - k) * a.choose k)
          = 2 ^ (a - k) * ((a.choose k * 2 ^ (k - 1)) * a ^ (a - k)) := by
            rw [hsplit]; ring
        _ ≤ 2 ^ (a - k) * (a ^ k * a ^ (a - k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (choose_mul_two_pow_le a k hk1))
        _ = 2 ^ (a - k) * a ^ a := by rw [hpow_a]
  have hsum_le : ∑ k ∈ Finset.range (a + 1), 2 ^ (a - 1) * (1 ^ k * a ^ (a - k) * a.choose k) ≤
      (∑ k ∈ Finset.range (a + 1), if k = 0 then 2 ^ (a - 1) else 2 ^ (a - k)) * a ^ a := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hgeom : (∑ k ∈ Finset.range (a + 1), if k = 0 then 2 ^ (a - 1) else 2 ^ (a - k)) =
      2 ^ (a - 1) + (2 ^ a - 1) := by
    rw [Finset.sum_range_succ']
    simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [add_comm]
    congr 1
    have hrev : ∑ k ∈ Finset.range a, 2 ^ (a - (k + 1)) = ∑ j ∈ Finset.range a, 2 ^ j := by
      have hsub := Finset.sum_range_reflect (fun j => 2 ^ j) a
      simpa [Nat.sub_sub, add_comm] using hsub
    rw [hrev, sum_range_two_pow]
  have hlt : 2 ^ (a - 1) + (2 ^ a - 1) < 2 ^ (a - 1) * 3 := by
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega]
      ring
    omega
  have ha_pos : 0 < a ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by omega))
  calc ∑ k ∈ Finset.range (a + 1), 2 ^ (a - 1) * (1 ^ k * a ^ (a - k) * a.choose k)
      ≤ (2 ^ (a - 1) + (2 ^ a - 1)) * a ^ a := by rwa [hgeom] at hsum_le
    _ < (2 ^ (a - 1) * 3) * a ^ a := Nat.mul_lt_mul_of_pos_right hlt ha_pos
    _ = 2 ^ (a - 1) * (3 * a ^ a) := by ring

private lemma succ_pow_lt_three_mul_of_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (b + 1) ^ a < 3 * b ^ a := by
  have ha_pos : 0 < a ^ a := Nat.pos_of_ne_zero (pow_ne_zero a (by omega))
  suffices h : (b + 1) ^ a * a ^ a < (3 * b ^ a) * a ^ a from
    Nat.lt_of_mul_lt_mul_right h
  have hle : (b + 1) * a ≤ b * (a + 1) := by nlinarith
  calc (b + 1) ^ a * a ^ a
      = ((b + 1) * a) ^ a := by rw [mul_pow]
    _ ≤ (b * (a + 1)) ^ a := Nat.pow_le_pow_left hle a
    _ = b ^ a * (a + 1) ^ a := by rw [mul_pow]
    _ < b ^ a * (3 * a ^ a) := Nat.mul_lt_mul_of_pos_left (succ_pow_lt_three_mul_pow a ha)
        (Nat.pos_of_ne_zero (pow_ne_zero a (by omega)))
    _ = (3 * b ^ a) * a ^ a := by ring

private lemma pow_gt_of_three_le (a : ℕ) (ha : 3 ≤ a) :
    ∀ b : ℕ, a + 1 ≤ b → b ^ a + a + b < a ^ b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    rcases eq_or_lt_of_le ha with rfl | ha4
    · decide
    · have h1 := succ_pow_lt_three_mul_pow a (by omega)
      have h2 : 2 * a + 1 < a ^ a := by
        have h3 : a ^ 2 ≤ a ^ a := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have h3 : 4 * a ^ a ≤ a * a ^ a := Nat.mul_le_mul_right _ (by omega)
      have h4 : a ^ (a + 1) = a * a ^ a := by rw [pow_succ']
      omega
  | succ k hk ih =>
    have hstep : (k + 1) ^ a < 3 * k ^ a := succ_pow_lt_three_mul_of_le a k (by omega) (by omega)
    have hmul : 3 * a ^ k ≤ a * a ^ k := Nat.mul_le_mul_right _ ha
    have hpow : a ^ (k + 1) = a * a ^ k := by rw [pow_succ']
    omega

private lemma two_pow_gt_sq (b : ℕ) (hb : 6 ≤ b) : b ^ 2 + 2 + b < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    nlinarith

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b →
    (a ^ b = b ^ a + a + b ↔ a = 2 ∧ b = 5) := by
  intro a b ha hb hne
  constructor
  · intro heq
    by_cases ha1 : a = 1
    · subst ha1; simp at heq; omega
    by_cases hb1 : b = 1
    · subst hb1; simp at heq; omega
    by_cases ha2 : a = 2
    · subst ha2
      have hb_ge2 : 2 ≤ b := by omega
      have hb_ne2 : b ≠ 2 := fun h => hne h.symm
      by_cases hb6 : 6 ≤ b
      · have := two_pow_gt_sq b hb6
        omega
      · interval_cases b <;> omega
    by_cases hb2 : b = 2
    · subst hb2
      by_cases ha6 : 6 ≤ a
      · have := two_pow_gt_sq a ha6
        omega
      · interval_cases a <;> omega
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_gt_of_three_le a ha3 b hlt
      omega
    · have := pow_gt_of_three_le b hb3 a hgt
      omega
  · rintro ⟨rfl, rfl⟩
    decide

end MSE3290080

theorem OMA.solution : type_of% @OMA.S_mse_3290080.main := MSE3290080.main
