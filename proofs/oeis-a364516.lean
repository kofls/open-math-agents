import OMAStatements.S_oeis_a364516

namespace OMA.P_oeis_a364516

open OMA.S_oeis_a364516

/-! ### Step 1: Exact integrality of `a n` via Legendre's formula -/

private lemma div_floor_ineq (a b : ℕ) (hb : 0 < b) :
    (6 * a) / b + (4 * a) / b + (2 * a) / b + 2 * (a / b) ≤
      (8 * a) / b + 2 * ((3 * a) / b) := by
  let q := a / b
  let r := a % b
  have ha : a = b * q + r := (Nat.div_add_mod a b).symm
  have hr : r < b := Nat.mod_lt a hb
  have hmul : ∀ c : ℕ, (c * a) / b = c * q + (c * r) / b := by
    intro c
    have hrew : c * a = b * (c * q) + c * r := by
      rw [ha, Nat.mul_add]
      have : c * (b * q) = b * (c * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm c b, Nat.mul_assoc]
      omega
    rw [hrew, Nat.mul_add_div hb]
  rw [hmul 6, hmul 4, hmul 2, hmul 8, hmul 3]
  have h1 : a / b = q := rfl
  rw [h1]
  suffices h : (6 * r) / b + (4 * r) / b + (2 * r) / b ≤ (8 * r) / b + 2 * ((3 * r) / b) by
    omega
  have hdiv_bound : ∀ c k : ℕ, k * b ≤ c * r → k ≤ (c * r) / b := fun c k hk =>
    (Nat.le_div_iff_mul_le hb).mpr hk
  have hdiv_lt : ∀ c k : ℕ, c * r < k * b → (c * r) / b < k := fun c k hk =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b k]; exact hk)
  by_cases h1 : 8 * r < b
  · have h6 : (6 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h4 : (4 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
    rw [h6, h4, h2]; exact Nat.zero_le _
  · by_cases h2 : 6 * r < b
    · have h6 : (6 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
      have h4 : (4 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
      have h2' : (2 * r) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [h6, h4, h2']; exact Nat.zero_le _
    · by_cases h3 : 4 * r < b
      · have : (8 * r) / b ≥ 1 := hdiv_bound 8 1 (by omega)
        have : (6 * r) / b < 2 := hdiv_lt 6 2 (by omega)
        have : (4 * r) / b < 1 := hdiv_lt 4 1 (by omega)
        have : (2 * r) / b < 1 := hdiv_lt 2 1 (by omega)
        omega
      · by_cases h4 : 3 * r < b
        · have : (8 * r) / b ≥ 2 := hdiv_bound 8 2 (by omega)
          have : (6 * r) / b < 2 := hdiv_lt 6 2 (by omega)
          have : (4 * r) / b < 2 := hdiv_lt 4 2 (by omega)
          have : (2 * r) / b < 1 := hdiv_lt 2 1 (by omega)
          omega
        · by_cases h5 : 2 * r < b
          · have : (8 * r) / b ≥ 2 := hdiv_bound 8 2 (by omega)
            have : (3 * r) / b ≥ 1 := hdiv_bound 3 1 (by omega)
            have : (6 * r) / b < 3 := hdiv_lt 6 3 (by omega)
            have : (4 * r) / b < 2 := hdiv_lt 4 2 (by omega)
            have : (2 * r) / b < 1 := hdiv_lt 2 1 (by omega)
            omega
          · by_cases h6 : 3 * r < 2 * b
            · have : (8 * r) / b ≥ 4 := hdiv_bound 8 4 (by omega)
              have : (3 * r) / b ≥ 1 := hdiv_bound 3 1 (by omega)
              have : (6 * r) / b < 4 := hdiv_lt 6 4 (by omega)
              have : (4 * r) / b < 3 := hdiv_lt 4 3 (by omega)
              have : (2 * r) / b < 2 := hdiv_lt 2 2 (by omega)
              omega
            · by_cases h7 : 4 * r < 3 * b
              · have : (8 * r) / b ≥ 5 := hdiv_bound 8 5 (by omega)
                have : (3 * r) / b ≥ 2 := hdiv_bound 3 2 (by omega)
                have : (6 * r) / b < 5 := hdiv_lt 6 5 (by omega)
                have : (4 * r) / b < 3 := hdiv_lt 4 3 (by omega)
                have : (2 * r) / b < 2 := hdiv_lt 2 2 (by omega)
                omega
              · by_cases h8 : 6 * r < 5 * b
                · have : (8 * r) / b ≥ 6 := hdiv_bound 8 6 (by omega)
                  have : (3 * r) / b ≥ 2 := hdiv_bound 3 2 (by omega)
                  have : (6 * r) / b < 5 := hdiv_lt 6 5 (by omega)
                  have : (4 * r) / b < 4 := hdiv_lt 4 4 (by omega)
                  have : (2 * r) / b < 2 := hdiv_lt 2 2 (by omega)
                  omega
                · have : (8 * r) / b ≥ 6 := hdiv_bound 8 6 (by omega)
                  have : (3 * r) / b ≥ 2 := hdiv_bound 3 2 (by omega)
                  have : (6 * r) / b < 6 := hdiv_lt 6 6 (by omega)
                  have : (4 * r) / b < 4 := hdiv_lt 4 4 (by omega)
                  have : (2 * r) / b < 2 := hdiv_lt 2 2 (by omega)
                  omega

private lemma div_floor_strict_three (a b : ℕ) (hb : 0 < b) (h3 : b ∣ 3 * a) (hnd : ¬ b ∣ a) :
    (6 * a) / b + (4 * a) / b + (2 * a) / b + 2 * (a / b) + 1 ≤
      (8 * a) / b + 2 * ((3 * a) / b) := by
  let q := a / b
  let r := a % b
  have ha : a = b * q + r := (Nat.div_add_mod a b).symm
  have hr : r < b := Nat.mod_lt a hb
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    exact hnd ⟨q, by omega⟩
  have hmul : ∀ c : ℕ, (c * a) / b = c * q + (c * r) / b := by
    intro c
    have hrew : c * a = b * (c * q) + c * r := by
      rw [ha, Nat.mul_add]
      have : c * (b * q) = b * (c * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm c b, Nat.mul_assoc]
      omega
    rw [hrew, Nat.mul_add_div hb]
  rw [hmul 6, hmul 4, hmul 2, hmul 8, hmul 3]
  have h1 : a / b = q := rfl
  rw [h1]
  have h3r : 3 * r = b ∨ 3 * r = 2 * b := by
    rcases h3 with ⟨t, ht⟩
    have : 3 * r = b * (t - 3 * q) := by
      have : 3 * (b * q) = b * (3 * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 b, Nat.mul_assoc]
      have hsub : b * t = b * (3 * q) + 3 * r := by omega
      have hge : 3 * q ≤ t := by
        by_contra hlt
        have : t + 1 ≤ 3 * q := by omega
        have : b * (t + 1) ≤ b * (3 * q) := Nat.mul_le_mul_left b this
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    have hk1 : 1 ≤ t - 3 * q := by
      by_contra h0
      have : t - 3 * q = 0 := by omega
      rw [this, Nat.mul_zero] at ‹3 * r = _›
      omega
    have hk2 : t - 3 * q ≤ 2 := by
      by_contra h3'
      have : 3 ≤ t - 3 * q := by omega
      have : b * 3 ≤ b * (t - 3 * q) := Nat.mul_le_mul_left b this
      omega
    have hcases : t - 3 * q = 1 ∨ t - 3 * q = 2 := by omega
    rcases hcases with h | h <;> rw [h] at ‹3 * r = _›
    · left; omega
    · right; omega
  have hdiv_bound : ∀ c k : ℕ, k * b ≤ c * r → k ≤ (c * r) / b := fun c k hk =>
    (Nat.le_div_iff_mul_le hb).mpr hk
  have hdiv_lt : ∀ c k : ℕ, c * r < k * b → (c * r) / b < k := fun c k hk =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b k]; exact hk)
  rcases h3r with h3r | h3r
  · have : (8 * r) / b ≥ 2 := hdiv_bound 8 2 (by omega)
    have : (3 * r) / b ≥ 1 := hdiv_bound 3 1 (by omega)
    have : (6 * r) / b < 3 := hdiv_lt 6 3 (by omega)
    have : (4 * r) / b < 2 := hdiv_lt 4 2 (by omega)
    have : (2 * r) / b < 1 := hdiv_lt 2 1 (by omega)
    omega
  · have : (8 * r) / b ≥ 5 := hdiv_bound 8 5 (by omega)
    have : (3 * r) / b ≥ 2 := hdiv_bound 3 2 (by omega)
    have : (6 * r) / b < 5 := hdiv_lt 6 5 (by omega)
    have : (4 * r) / b < 3 := hdiv_lt 4 3 (by omega)
    have : (2 * r) / b < 2 := hdiv_lt 2 2 (by omega)
    omega

/-! ### Step 2: Coprime factorial factorization -/

private def coprimeProdNat (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => if p ∣ (n + 1) then coprimeProdNat p n else coprimeProdNat p n * (n + 1)

private lemma coprimeProdNat_coprime (p : ℕ) (hp : p.Prime) (N : ℕ) :
    Nat.Coprime (coprimeProdNat p N) p := by
  induction N with
  | zero => exact Nat.coprime_one_left p
  | succ n ih =>
    unfold coprimeProdNat
    split_ifs with h
    · exact ih
    · exact Nat.Coprime.mul_left ih ((hp.coprime_iff_not_dvd.mpr h).symm)

private lemma factorial_mul_eq (p N : ℕ) (hp : 0 < p) :
    (p * N).factorial = p ^ N * N.factorial * coprimeProdNat p (p * N) := by
  induction N with
  | zero => simp [coprimeProdNat]
  | succ n ih =>
    have hstep : ∀ t, t < p →
        (p * n + t).factorial = p ^ n * n.factorial * coprimeProdNat p (p * n + t) := by
      intro t
      induction t with
      | zero => intro _; simpa using ih
      | succ t iht =>
        intro ht
        have hnd : ¬ p ∣ (p * n + t + 1) := by
          intro hd
          have h1 : p ∣ t + 1 := by
            rw [show p * n + t + 1 = p * n + (t + 1) by omega] at hd
            exact (Nat.dvd_add_right (Nat.dvd_mul_right p n)).mp hd
          have h2 : p ≤ t + 1 := Nat.le_of_dvd (by omega) h1
          omega
        rw [show p * n + (t + 1) = (p * n + t) + 1 by omega, Nat.factorial_succ,
          iht (by omega), coprimeProdNat, if_neg hnd]
        have hcomm : (p * n + t + 1) * (p ^ n * n.factorial * coprimeProdNat p (p * n + t)) =
            p ^ n * n.factorial * (coprimeProdNat p (p * n + t) * (p * n + t + 1)) := by
          rw [Nat.mul_comm (p * n + t + 1), Nat.mul_assoc]
        exact hcomm
    have hprev := hstep (p - 1) (by omega)
    have hmul : p * (n + 1) = (p * n + (p - 1)) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hmul, Nat.factorial_succ, hprev, coprimeProdNat,
      if_pos (by rw [← hmul]; exact Nat.dvd_mul_right p (n + 1))]
    rw [← hmul, Nat.factorial_succ, pow_succ]
    have hassoc1 : p * (n + 1) * (p ^ n * n.factorial * coprimeProdNat p (p * n + (p - 1))) =
        p ^ n * p * ((n + 1) * n.factorial) * coprimeProdNat p (p * n + (p - 1)) := by
      ac_rfl
    exact hassoc1

/-! ### Step 3: Exact divisibility of `a n` denominator via prime-power valuation -/

private def padicVal (q : ℕ) (n : ℕ) : ℕ :=
  let rec go (fuel m : ℕ) : ℕ :=
    match fuel with
    | 0 => 0
    | f + 1 => if q ∣ m then 1 + go f (m / q) else 0
  if 2 ≤ q ∧ 0 < n then go n n else 0

private lemma padicVal_pow_dvd (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 0 < n) :
    q ^ padicVal q n ∣ n ∧ ¬ q ^ (padicVal q n + 1) ∣ n := by
  have hgo : ∀ fuel m, 0 < m → m ≤ fuel →
      q ^ (padicVal.go q fuel m) ∣ m ∧ ¬ q ^ (padicVal.go q fuel m + 1) ∣ m := by
    intro fuel
    induction fuel with
    | zero => intro m hm hle; omega
    | succ f ih =>
      intro m hm hle
      unfold padicVal.go
      by_cases hd : q ∣ m
      · rw [if_pos hd]
        have hm' : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)
        have hlt : m / q < m := Nat.div_lt_self hm (by omega)
        rcases ih (m / q) hm' (by omega) with ⟨h1, h2⟩
        rcases hd with ⟨k, hk⟩
        have hdiv : m / q = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
        rw [hdiv] at h1 h2 ⊢
        constructor
        · rw [Nat.add_comm 1, pow_succ]
          rcases h1 with ⟨t, ht⟩
          exact ⟨t, by
            calc m = q * k := hk
              _ = q * (q ^ padicVal.go q f k * t) := by congr 1
              _ = q ^ padicVal.go q f k * q * t := by ac_rfl⟩
        · intro hbad
          rw [Nat.add_comm 1, pow_succ, pow_succ] at hbad
          rcases hbad with ⟨t, ht⟩
          apply h2
          refine ⟨t, ?_⟩
          have hq0 : 0 < q := by omega
          apply Nat.eq_of_mul_eq_mul_left hq0
          calc q * k = m := hk.symm
            _ = q ^ padicVal.go q f k * q * q * t := ht
            _ = q * (q ^ (padicVal.go q f k + 1) * t) := by rw [pow_succ]; ac_rfl
      · rw [if_neg hd, pow_zero, Nat.zero_add, pow_one]
        exact ⟨Nat.one_dvd m, hd⟩
  unfold padicVal
  rw [if_pos ⟨hq, hn⟩]
  exact hgo n n hn le_rfl

private lemma padicVal_eq_of_pow_dvd {q n v : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (h1 : q ^ v ∣ n) (h2 : ¬ q ^ (v + 1) ∣ n) : padicVal q n = v := by
  have hv := padicVal_pow_dvd q hq n hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hv.2 (Nat.dvd_trans (Nat.pow_dvd_pow q hlt) h1)
  · exact h2 (Nat.dvd_trans (Nat.pow_dvd_pow q hgt) hv.1)

private lemma padicVal_mul {q a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b) :
    padicVal q (a * b) = padicVal q a + padicVal q b := by
  have hq2 : 2 ≤ q := hq.two_le
  have hva := padicVal_pow_dvd q hq2 a ha
  have hvb := padicVal_pow_dvd q hq2 b hb
  apply padicVal_eq_of_pow_dvd hq2 (Nat.mul_pos ha hb)
  · rw [pow_add]
    exact Nat.mul_dvd_mul hva.1 hvb.1
  · rcases hva.1 with ⟨a', ha'⟩
    rcases hvb.1 with ⟨b', hb'⟩
    have hna : ¬ q ∣ a' := by
      intro hd; apply hva.2
      rcases hd with ⟨t, ht⟩
      exact ⟨t, by
        calc a = q ^ padicVal q a * a' := ha'
          _ = q ^ padicVal q a * (q * t) := by congr 1
          _ = q ^ (padicVal q a + 1) * t := by rw [pow_succ]; ac_rfl⟩
    have hnb : ¬ q ∣ b' := by
      intro hd; apply hvb.2
      rcases hd with ⟨t, ht⟩
      exact ⟨t, by
        calc b = q ^ padicVal q b * b' := hb'
          _ = q ^ padicVal q b * (q * t) := by congr 1
          _ = q ^ (padicVal q b + 1) * t := by rw [pow_succ]; ac_rfl⟩
    intro hbad
    have hqpow : 0 < q ^ (padicVal q a + padicVal q b) := Nat.pow_pos (by omega)
    have hprod_eq : a * b = q ^ (padicVal q a + padicVal q b) * (a' * b') := by
      calc a * b = (q ^ padicVal q a * a') * (q ^ padicVal q b * b') := congrArg₂ (· * ·) ha' hb'
        _ = q ^ (padicVal q a + padicVal q b) * (a' * b') := by rw [pow_add]; ac_rfl
    rw [hprod_eq, pow_succ] at hbad
    rcases hbad with ⟨t, ht⟩
    have hdab : q ∣ a' * b' := by
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hqpow
      calc q ^ (padicVal q a + padicVal q b) * (a' * b')
          = q ^ (padicVal q a + padicVal q b) * q * t := ht
        _ = q ^ (padicVal q a + padicVal q b) * (q * t) := by ac_rfl
    rcases hq.dvd_mul.mp hdab with h | h
    · exact hna h
    · exact hnb h

private def legendreSum (q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => legendreSum q n k + n / q ^ (k + 1)

private lemma legendreSum_zero (q K : ℕ) : legendreSum q 0 K = 0 := by
  induction K with
  | zero => rfl
  | succ k ih => simp [legendreSum, ih]

private lemma legendreSum_succ (q n K : ℕ) (hq : q.Prime) (hK : n + 1 < q ^ (K + 1)) :
    legendreSum q (n + 1) K = legendreSum q n K + padicVal q (n + 1) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hv := padicVal_pow_dvd q hq2 (n + 1) (Nat.succ_pos n)
  have hstep : ∀ k, (n + 1) / q ^ (k + 1) = n / q ^ (k + 1) + if q ^ (k + 1) ∣ n + 1 then 1 else 0 := by
    intro k
    have hpos : 0 < q ^ (k + 1) := Nat.pow_pos (by omega)
    by_cases hd : q ^ (k + 1) ∣ n + 1
    · rw [if_pos hd]
      rcases hd with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by
        cases t with
        | zero => rw [Nat.mul_zero] at ht; omega
        | succ t => omega
      have hdiv1 : (n + 1) / q ^ (k + 1) = t := by
        rw [ht, Nat.mul_div_cancel_left t hpos]
      have hdiv0 : n / q ^ (k + 1) = t - 1 := by
        have hrew : n = q ^ (k + 1) * (t - 1) + (q ^ (k + 1) - 1) := by
          have : q ^ (k + 1) * (t - 1) + q ^ (k + 1) = q ^ (k + 1) * t := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel ht1]
          omega
        rw [hrew, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    · rw [if_neg hd, Nat.add_zero]
      have hmod_pos : 0 < (n + 1) % q ^ (k + 1) := by
        by_contra h0
        have : (n + 1) % q ^ (k + 1) = 0 := by omega
        exact hd (Nat.dvd_of_mod_eq_zero this)
      have hdiv_add := Nat.div_add_mod (n + 1) (q ^ (k + 1))
      have hmod_lt := Nat.mod_lt (n + 1) hpos
      have hrew : n = q ^ (k + 1) * ((n + 1) / q ^ (k + 1)) + ((n + 1) % q ^ (k + 1) - 1) := by
        omega
      have hlt_sub : (n + 1) % q ^ (k + 1) - 1 < q ^ (k + 1) :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hmod_lt
      conv_rhs => rw [hrew, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt_sub, Nat.add_zero]
  have hsum_ind : ∀ m, legendreSum q (n + 1) m =
      legendreSum q n m + min m (padicVal q (n + 1)) := by
    intro m
    induction m with
    | zero => simp [legendreSum]
    | succ m ihm =>
      unfold legendreSum
      rw [ihm, hstep m]
      by_cases hle : m + 1 ≤ padicVal q (n + 1)
      · have hd : q ^ (m + 1) ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow q hle) hv.1
        rw [if_pos hd]
        omega
      · have hnd : ¬ q ^ (m + 1) ∣ n + 1 := fun hd =>
          hv.2 (Nat.dvd_trans (Nat.pow_dvd_pow q (by omega)) hd)
        rw [if_neg hnd]
        omega
  rw [hsum_ind K]
  have hv_le : padicVal q (n + 1) ≤ K := by
    by_contra hgt
    have hd : q ^ (K + 1) ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow q (by omega)) hv.1
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hd
    omega
  omega

private lemma padicVal_factorial (q n K : ℕ) (hq : q.Prime) (hK : n < q ^ (K + 1)) :
    padicVal q n.factorial = legendreSum q n K := by
  induction n with
  | zero =>
    rw [legendreSum_zero]
    apply padicVal_eq_of_pow_dvd hq.two_le (Nat.factorial_pos 0) (by simp)
    simp only [Nat.zero_add, pow_one, Nat.factorial_zero]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := hq.two_le
    omega
  | succ n ih =>
    rw [Nat.factorial_succ, padicVal_mul hq (Nat.succ_pos n) (Nat.factorial_pos n),
      ih (by omega), legendreSum_succ q n K hq hK, Nat.add_comm]

private lemma dvd_of_padicVal_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ q : ℕ, q.Prime → padicVal q a ≤ padicVal q b) : a ∣ b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · have hge2 : 2 ≤ a := by omega
      let q := Nat.minFac a
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqa : q ∣ a := Nat.minFac_dvd a
      have hva : 1 ≤ padicVal q a := by
        by_contra h0
        have : padicVal q a = 0 := by omega
        have := (padicVal_pow_dvd q hq.two_le a ha).2
        rw [‹padicVal q a = 0›, Nat.zero_add, pow_one] at this
        exact this hqa
      have hvb : 1 ≤ padicVal q b := Nat.le_trans hva (h q hq)
      have hqb : q ∣ b := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow q hvb)
        (padicVal_pow_dvd q hq.two_le b hb).1
      rcases hqa with ⟨a', ha'⟩
      rcases hqb with ⟨b', hb'⟩
      have ha'pos : 0 < a' := by
        cases a' with
        | zero => rw [Nat.mul_zero] at ha'; omega
        | succ _ => omega
      have hb'pos : 0 < b' := by
        cases b' with
        | zero => rw [Nat.mul_zero] at hb'; omega
        | succ _ => omega
      have hlt : a' < a := by
        have := hq.two_le
        rw [ha']
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < q * a' := Nat.mul_lt_mul_of_pos_right (by omega) ha'pos
      have hd' : a' ∣ b' := ih a' hlt ha'pos hb'pos (fun p hp => by
        have hle := h p hp
        rw [ha', hb', padicVal_mul hp (by have := hq.two_le; omega) ha'pos,
          padicVal_mul hp (by have := hq.two_le; omega) hb'pos] at hle
        omega)
      rw [ha', hb']
      exact Nat.mul_dvd_mul_left q hd'

private lemma pow_gt_self (q m : ℕ) (hq : 2 ≤ q) : m < q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have : 2 * q ^ m ≤ q ^ m * q := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hq
    omega

private lemma denom_dvd_num (m : ℕ) (hm : 0 < m) :
    3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2 ∣
      2 * (8 * m).factorial * (3 * m).factorial ^ 2 := by
  have h1 := Nat.factorial_pos (6 * m)
  have h2 := Nat.factorial_pos (4 * m)
  have h3 := Nat.factorial_pos (2 * m)
  have h4 := Nat.factorial_pos m
  have h8 := Nat.factorial_pos (8 * m)
  have h3m := Nat.factorial_pos (3 * m)
  have hden_pos : 0 < 3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h1) h2) h3) (Nat.mul_pos h4 h4)
  have hnum_pos : 0 < 2 * (8 * m).factorial * (3 * m).factorial ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (by omega) h8) (Nat.mul_pos h3m h3m)
  apply dvd_of_padicVal_le hden_pos hnum_pos
  intro q hq
  have hq2 : 2 ≤ q := hq.two_le
  let K := 8 * m
  have hlt : 8 * m < q ^ (K + 1) := Nat.lt_trans (pow_gt_self q (8 * m) hq2)
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self K))
  have hf : ∀ c ≤ 8, padicVal q (c * m).factorial = legendreSum q (c * m) K := fun c hc =>
    padicVal_factorial q (c * m) K hq (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m hc) hlt)
  have hm1 : padicVal q m.factorial = legendreSum q m K := by
    simpa [Nat.one_mul] using hf 1 (by omega)
  rw [Nat.pow_two, Nat.pow_two]
  rw [padicVal_mul hq (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h1) h2) h3) (Nat.mul_pos h4 h4),
      padicVal_mul hq (Nat.mul_pos (Nat.mul_pos (by omega) h1) h2) h3,
      padicVal_mul hq (Nat.mul_pos (by omega) h1) h2,
      padicVal_mul hq (by omega) h1,
      padicVal_mul hq h4 h4,
      padicVal_mul hq (Nat.mul_pos (by omega) h8) (Nat.mul_pos h3m h3m),
      padicVal_mul hq (by omega) h8,
      padicVal_mul hq h3m h3m]
  rw [hf 6 (by omega), hf 4 (by omega), hf 2 (by omega), hm1,
    hf 8 (by omega), hf 3 (by omega)]
  have hsum_le : ∀ t,
      legendreSum q (6 * m) t + legendreSum q (4 * m) t + legendreSum q (2 * m) t +
        (legendreSum q m t + legendreSum q m t) ≤
      legendreSum q (8 * m) t + (legendreSum q (3 * m) t + legendreSum q (3 * m) t) := by
    intro t
    induction t with
    | zero => simp [legendreSum]
    | succ t iht =>
      unfold legendreSum
      have hfloor := div_floor_ineq m (q ^ (t + 1)) (Nat.pow_pos (by omega))
      omega
  by_cases hq3 : q = 3
  · subst hq3
    have hv3 : padicVal 3 3 = 1 :=
      padicVal_eq_of_pow_dvd (by omega) (by omega) (by simp) (by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
    have hv2 : padicVal 3 2 = 0 :=
      padicVal_eq_of_pow_dvd (by omega) (by omega) (by simp) (by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
    rw [hv3, hv2]
    let v := padicVal 3 m
    have hv_spec := padicVal_pow_dvd 3 (by omega) m hm
    have hv_lt : v < K := by
      have : 3 ^ v ≤ m := Nat.le_of_dvd hm hv_spec.1
      have : v < 3 ^ v := pow_gt_self 3 v (by omega)
      omega
    have hsum_strict : ∀ t, v < t →
        legendreSum 3 (6 * m) t + legendreSum 3 (4 * m) t + legendreSum 3 (2 * m) t +
          (legendreSum 3 m t + legendreSum 3 m t) + 1 ≤
        legendreSum 3 (8 * m) t + (legendreSum 3 (3 * m) t + legendreSum 3 (3 * m) t) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t iht =>
        unfold legendreSum
        by_cases htv : t = v
        · have h3dvd : 3 ^ (t + 1) ∣ 3 * m := by
            rw [htv]
            rcases hv_spec.1 with ⟨u, hu⟩
            exact ⟨u, by rw [hu, pow_succ]; ac_rfl⟩
          have hnd : ¬ 3 ^ (t + 1) ∣ m := by rw [htv]; exact hv_spec.2
          have hstrict := div_floor_strict_three m (3 ^ (t + 1)) (Nat.pow_pos (by omega)) h3dvd hnd
          have hprev := hsum_le t
          omega
        · have hprev := iht (by omega)
          have hfloor := div_floor_ineq m (3 ^ (t + 1)) (Nat.pow_pos (by omega))
          omega
    have := hsum_strict K hv_lt
    omega
  · have hv3 : padicVal q 3 = 0 := by
      apply padicVal_eq_of_pow_dvd hq2 (by omega) (by simp)
      rw [Nat.zero_add, pow_one]
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      have : q = 2 := by omega
      subst this; omega
    rw [hv3]
    have := hsum_le K
    omega

private lemma a_mul_eq (m : ℕ) (hm : 0 < m) :
    a m * (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2) =
      2 * (8 * m).factorial * (3 * m).factorial ^ 2 := by
  unfold a
  rw [if_neg (by omega)]
  exact Nat.div_mul_cancel (denom_dvd_num m hm)

private lemma a_step_nat_eq (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    a (p * m) * (coprimeProdNat p (p * (6 * m)) * coprimeProdNat p (p * (4 * m)) *
      coprimeProdNat p (p * (2 * m)) * coprimeProdNat p (p * m) ^ 2) =
    a m * (coprimeProdNat p (p * (8 * m)) * coprimeProdNat p (p * (3 * m)) ^ 2) := by
  have h1 := a_mul_eq m hm
  have h2 := a_mul_eq (p * m) (Nat.mul_pos hp hm)
  have hf : ∀ c, (c * (p * m)).factorial = p ^ (c * m) * (c * m).factorial * coprimeProdNat p (p * (c * m)) := by
    intro c
    rw [show c * (p * m) = p * (c * m) by ac_rfl]
    exact factorial_mul_eq p (c * m) hp
  rw [hf 6, hf 4, hf 2, hf 8, hf 3, factorial_mul_eq p m hp] at h2
  have hden_pos : 0 < 3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2 := by
    have f1 := Nat.factorial_pos (6 * m)
    have f2 := Nat.factorial_pos (4 * m)
    have f3 := Nat.factorial_pos (2 * m)
    have f4 := Nat.factorial_pos m
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) f1) f2) f3) (Nat.mul_pos f4 f4)
  have hp14_pos : 0 < p ^ (14 * m) := Nat.pow_pos hp
  have hcomm_pos : 0 < p ^ (14 * m) *
      (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2) :=
    Nat.mul_pos hp14_pos hden_pos
  apply Nat.eq_of_mul_eq_mul_left hcomm_pos
  have hp_den : p ^ (6 * m) * p ^ (4 * m) * p ^ (2 * m) * (p ^ m) ^ 2 = p ^ (14 * m) := by
    rw [Nat.pow_two, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hp_num : p ^ (8 * m) * (p ^ (3 * m)) ^ 2 = p ^ (14 * m) := by
    rw [Nat.pow_two, ← pow_add, ← pow_add]
    congr 1; omega
  have hL : p ^ (14 * m) * (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2) *
      (a (p * m) * (coprimeProdNat p (p * (6 * m)) * coprimeProdNat p (p * (4 * m)) *
        coprimeProdNat p (p * (2 * m)) * coprimeProdNat p (p * m) ^ 2)) =
      a (p * m) * (3 * (p ^ (6 * m) * (6 * m).factorial * coprimeProdNat p (p * (6 * m))) *
        (p ^ (4 * m) * (4 * m).factorial * coprimeProdNat p (p * (4 * m))) *
        (p ^ (2 * m) * (2 * m).factorial * coprimeProdNat p (p * (2 * m))) *
        (p ^ m * m.factorial * coprimeProdNat p (p * m)) ^ 2) := by
    rw [← hp_den, Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.pow_two]
    ac_rfl
  have hR : p ^ (14 * m) * (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2) *
      (a m * (coprimeProdNat p (p * (8 * m)) * coprimeProdNat p (p * (3 * m)) ^ 2)) =
      2 * (p ^ (8 * m) * (8 * m).factorial * coprimeProdNat p (p * (8 * m))) *
        (p ^ (3 * m) * (3 * m).factorial * coprimeProdNat p (p * (3 * m))) ^ 2 := by
    have hsub : p ^ (14 * m) * (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2) *
        (a m * (coprimeProdNat p (p * (8 * m)) * coprimeProdNat p (p * (3 * m)) ^ 2)) =
        p ^ (14 * m) * (a m * (3 * (6 * m).factorial * (4 * m).factorial * (2 * m).factorial * m.factorial ^ 2)) *
        (coprimeProdNat p (p * (8 * m)) * coprimeProdNat p (p * (3 * m)) ^ 2) := by ac_rfl
    rw [hsub, h1, ← hp_num, Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.pow_two]
    ac_rfl
  rw [hL, h2, hR]

/-! ### Step 4: Multiplicativity of `coprimeProdNat p (p * N)` modulo `p^(3*r)` -/

private def ZModEq (m a b : ℤ) : Prop := m ∣ b - a

private lemma zModEq_refl (m a : ℤ) : ZModEq m a a := ⟨0, by omega⟩
private lemma zModEq_symm {m a b : ℤ} (h : ZModEq m a b) : ZModEq m b a := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
private lemma zModEq_trans {m a b c : ℤ} (h1 : ZModEq m a b) (h2 : ZModEq m b c) : ZModEq m a c := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
private lemma zModEq_of_dvd {m n a b : ℤ} (hmn : m ∣ n) (h : ZModEq n a b) : ZModEq m a b :=
  Int.dvd_trans hmn h
private lemma zModEq_add {m a b c d : ℤ} (h1 : ZModEq m a b) (h2 : ZModEq m c d) :
    ZModEq m (a + c) (b + d) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
private lemma zModEq_sub {m a b c d : ℤ} (h1 : ZModEq m a b) (h2 : ZModEq m c d) :
    ZModEq m (a - c) (b - d) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
private lemma zModEq_neg {m a b : ℤ} (h : ZModEq m a b) : ZModEq m (-a) (-b) := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
private lemma zModEq_mul_left {m a b : ℤ} (c : ℤ) (h : ZModEq m a b) : ZModEq m (c * a) (c * b) := by
  rcases h with ⟨k, hk⟩; exact ⟨c * k, by rw [← Int.mul_sub, hk]; ac_rfl⟩
private lemma zModEq_mul_right {m a b : ℤ} (c : ℤ) (h : ZModEq m a b) : ZModEq m (a * c) (b * c) := by
  rcases h with ⟨k, hk⟩; exact ⟨k * c, by rw [← Int.sub_mul, hk]; ac_rfl⟩
private lemma zModEq_mul {m a b c d : ℤ} (h1 : ZModEq m a b) (h2 : ZModEq m c d) :
    ZModEq m (a * c) (b * d) :=
  zModEq_trans (zModEq_mul_right c h1) (zModEq_mul_left b h2)

private lemma natModEq_of_zModEq {M a b : ℕ} (h : ZModEq (M : ℤ) (a : ℤ) (b : ℤ)) :
    a ≡ b [MOD M] := by
  rcases h with ⟨k, hk⟩
  by_cases hab : a ≤ b
  · have hsub : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub hab
    have hdvd : (M : ℤ) ∣ ((b - a : ℕ) : ℤ) := ⟨k, by omega⟩
    rcases Int.ofNat_dvd.mp hdvd with ⟨t, ht⟩
    have hb : b = a + M * t := by omega
    rw [hb, Nat.ModEq, Nat.add_mul_mod_self_left]
  · have hba : b ≤ a := by omega
    have hsub : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := Int.ofNat_sub hba
    have hdvd : (M : ℤ) ∣ ((a - b : ℕ) : ℤ) := ⟨-k, by rw [Int.mul_neg]; omega⟩
    rcases Int.ofNat_dvd.mp hdvd with ⟨t, ht⟩
    have ha : a = b + M * t := by omega
    rw [ha, Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma int_sq (x : ℤ) : x ^ 2 = x * x := by rw [pow_succ, pow_one]

private def modInv (M x : ℕ) : ℤ := Nat.gcdA x M

private lemma mul_modInv_modEq {M x : ℕ} (hcop : Nat.Coprime x M) :
    ZModEq (M : ℤ) ((x : ℤ) * modInv M x) 1 := by
  have hbez := Nat.gcd_eq_gcd_ab x M
  rw [hcop.gcd_eq_one] at hbez
  unfold modInv ZModEq
  exact ⟨Nat.gcdB x M, by omega⟩

private def coprimeProdShift (p : ℕ) (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => if p ∣ (n + 1) then coprimeProdShift p A n
             else coprimeProdShift p A n * (A + (n + 1 : ℤ))

private lemma coprimeProdNat_add (p a b : ℕ) :
    (coprimeProdNat p (p * a + b) : ℤ) =
      (coprimeProdNat p (p * a) : ℤ) * coprimeProdShift p ((p * a : ℕ) : ℤ) b := by
  induction b with
  | zero => simp [coprimeProdShift]
  | succ b ih =>
    rw [show p * a + (b + 1) = (p * a + b) + 1 by omega]
    simp only [coprimeProdNat, coprimeProdShift]
    have hdvd_iff : p ∣ (p * a + b + 1) ↔ p ∣ (b + 1) := by
      rw [show p * a + b + 1 = p * a + (b + 1) by omega]
      exact Nat.dvd_add_right (Nat.dvd_mul_right p a)
    by_cases h : p ∣ (b + 1)
    · rw [if_pos (hdvd_iff.mpr h), if_pos h, ih]
    · rw [if_neg (fun h' => h (hdvd_iff.mp h')), if_neg h, Int.natCast_mul, ih, Int.mul_assoc]
      congr 2

private def coprimeProdUnit (p M : ℕ) (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => if p ∣ (n + 1) then coprimeProdUnit p M A n
             else coprimeProdUnit p M A n * (1 + A * modInv M (n + 1))

private def coprimeSum (p : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => if p ∣ (n + 1) then coprimeSum p f n else coprimeSum p f n + f (n + 1)

private def coprimeE2 (p : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => if p ∣ (n + 1) then coprimeE2 p f n
             else coprimeE2 p f n + coprimeSum p f n * f (n + 1)

private lemma two_mul_coprimeE2 (p : ℕ) (f : ℕ → ℤ) (N : ℕ) :
    2 * coprimeE2 p f N = (coprimeSum p f N) ^ 2 - coprimeSum p (fun x => (f x) ^ 2) N := by
  induction N with
  | zero => simp [coprimeE2, coprimeSum]
  | succ n ih =>
    simp only [coprimeE2, coprimeSum]
    split_ifs
    · exact ih
    · have h1 : (coprimeSum p f n + f (n + 1)) ^ 2 =
          (coprimeSum p f n) ^ 2 + 2 * (coprimeSum p f n * f (n + 1)) + (f (n + 1)) ^ 2 := by
        rw [int_sq, int_sq, int_sq]
        have hmul := Int.add_mul (coprimeSum p f n) (f (n + 1)) (coprimeSum p f n + f (n + 1))
        have hmul1 := Int.mul_add (coprimeSum p f n) (coprimeSum p f n) (f (n + 1))
        have hmul2 := Int.mul_add (f (n + 1)) (coprimeSum p f n) (f (n + 1))
        have hcomm := Int.mul_comm (f (n + 1)) (coprimeSum p f n)
        omega
      omega

private lemma coprimeProdShift_modEq_unit (p M : ℕ) (hp : p.Prime) (hMpow : ∃ e, M = p ^ e)
    (A : ℤ) (B : ℕ) :
    ZModEq (M : ℤ) (coprimeProdShift p A B) ((coprimeProdNat p B : ℤ) * coprimeProdUnit p M A B) := by
  induction B with
  | zero => simp [coprimeProdShift, coprimeProdNat, coprimeProdUnit, zModEq_refl]
  | succ b ih =>
    simp only [coprimeProdShift, coprimeProdNat, coprimeProdUnit]
    split_ifs with h
    · exact ih
    · rw [Int.natCast_mul]
      have hcop : Nat.Coprime (b + 1) M := by
        rcases hMpow with ⟨e, rfl⟩
        exact Nat.Coprime.pow_right e ((hp.coprime_iff_not_dvd.mpr h).symm)
      have hinv := mul_modInv_modEq hcop
      have hfac : ZModEq (M : ℤ) (A + ((b + 1 : ℕ) : ℤ))
          (((b + 1 : ℕ) : ℤ) * (1 + A * modInv M (b + 1))) := by
        have h1 : ((b + 1 : ℕ) : ℤ) * (1 + A * modInv M (b + 1)) =
            ((b + 1 : ℕ) : ℤ) + A * (((b + 1 : ℕ) : ℤ) * modInv M (b + 1)) := by
          rw [Int.mul_add, Int.mul_one]
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm ((b + 1 : ℕ) : ℤ) A, Int.mul_assoc]
        rw [h1]
        have h2 : ZModEq (M : ℤ) (A * (((b + 1 : ℕ) : ℤ) * modInv M (b + 1))) (A * 1) :=
          zModEq_mul_left A hinv
        rw [Int.mul_one] at h2
        have h3 := zModEq_add (zModEq_refl (M : ℤ) ((b + 1 : ℕ) : ℤ)) h2
        rw [Int.add_comm ((b + 1 : ℕ) : ℤ) A] at h3
        exact zModEq_symm h3
      have hmul := zModEq_mul ih hfac
      have hrew : (coprimeProdNat p b : ℤ) * coprimeProdUnit p M A b *
          (((b + 1 : ℕ) : ℤ) * (1 + A * modInv M (b + 1))) =
          (coprimeProdNat p b : ℤ) * ((b + 1 : ℕ) : ℤ) *
            (coprimeProdUnit p M A b * (1 + A * modInv M (b + 1))) := by ac_rfl
      rwa [hrew] at hmul

private lemma coprimeProdUnit_expand (p M : ℕ) (A : ℤ) (hA3 : (M : ℤ) ∣ A ^ 3) (B : ℕ) :
    ZModEq (M : ℤ) (coprimeProdUnit p M A B)
      (1 + A * coprimeSum p (fun x => modInv M x) B +
        A ^ 2 * coprimeE2 p (fun x => modInv M x) B) := by
  induction B with
  | zero => simp [coprimeProdUnit, coprimeSum, coprimeE2, zModEq_refl]
  | succ b ih =>
    simp only [coprimeProdUnit, coprimeSum, coprimeE2]
    split_ifs
    · exact ih
    · have h1 := zModEq_mul_right (1 + A * modInv M (b + 1)) ih
      refine zModEq_trans h1 ?_
      let S := coprimeSum p (fun x => modInv M x) b
      let E := coprimeE2 p (fun x => modInv M x) b
      let u := modInv M (b + 1)
      have hident : (1 + A * S + A ^ 2 * E) * (1 + A * u) -
          (1 + A * (S + u) + A ^ 2 * (E + S * u)) = A ^ 3 * (E * u) := by
        have hp2 : A ^ 2 = A * A := int_sq A
        have hp3 : A ^ 3 = A * A * A := by rw [pow_succ, int_sq]
        rw [hp2, hp3]
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
        have c1 : A * S * (A * u) = A * A * (S * u) := by ac_rfl
        have c2 : A * A * E * (A * u) = A * A * A * (E * u) := by ac_rfl
        rw [c1, c2]
        omega
      change ZModEq (M : ℤ) ((1 + A * S + A ^ 2 * E) * (1 + A * u))
        (1 + A * (S + u) + A ^ 2 * (E + S * u))
      unfold ZModEq
      rcases hA3 with ⟨t, ht⟩
      refine ⟨-(t * (E * u)), ?_⟩
      have : (M : ℤ) * -(t * (E * u)) = -((M : ℤ) * t * (E * u)) := by
        rw [Int.mul_neg, Int.mul_assoc]
      rw [this, ← ht, ← hident]
      omega

private def rawSum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => rawSum g n + g (n + 1)

private lemma coprimeSum_eq_rawSum (p : ℕ) (f : ℕ → ℤ) (N : ℕ) :
    coprimeSum p f N = rawSum (fun x => if p ∣ x then 0 else f x) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [coprimeSum, rawSum]
    rw [ih]
    split_ifs <;> omega

private lemma rawSum_add (g : ℕ → ℤ) (a b : ℕ) :
    rawSum g (a + b) = rawSum g a + rawSum (fun x => g (a + x)) b := by
  induction b with
  | zero => simp [rawSum]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [rawSum]
    rw [ih, show a + b + 1 = a + (b + 1) by omega]
    omega

private lemma rawSum_congr {g₁ g₂ : ℕ → ℤ} {N : ℕ} {M : ℤ}
    (h : ∀ x, 1 ≤ x → x ≤ N → ZModEq M (g₁ x) (g₂ x)) :
    ZModEq M (rawSum g₁ N) (rawSum g₂ N) := by
  induction N with
  | zero => exact zModEq_refl M 0
  | succ n ih =>
    simp only [rawSum]
    exact zModEq_add (ih (fun x h1 h2 => h x h1 (by omega))) (h (n + 1) (by omega) le_rfl)

private lemma rawSum_mul_left (c : ℤ) (g : ℕ → ℤ) (N : ℕ) :
    c * rawSum g N = rawSum (fun x => c * g x) N := by
  induction N with
  | zero => simp [rawSum]
  | succ n ih =>
    simp only [rawSum]
    rw [Int.mul_add, ih]

private lemma rawSum_two_mul (g : ℕ → ℤ) (H : ℕ) :
    rawSum g (2 * H) = rawSum (fun k => g (2 * k)) H + rawSum (fun k => g (2 * k - 1)) H := by
  induction H with
  | zero => rfl
  | succ h ih =>
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega]
    simp only [rawSum]
    rw [ih]
    have h1 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
    have h2 : 2 * (h + 1) = 2 * h + 1 + 1 := by omega
    rw [h1, ← h2]
    omega

private lemma rawSum_rev (g : ℕ → ℤ) (B : ℕ) (hB : 1 ≤ B) (hg0 : g 0 = 0) (hgB : g B = 0) :
    rawSum g B = rawSum (fun x => g (B - x)) B := by
  have hrec : ∀ k ≤ B - 1, rawSum g (B - 1) = rawSum g (B - 1 - k) + rawSum (fun x => g (B - x)) k := by
    intro k hk
    induction k with
    | zero => simp [rawSum]
    | succ k ih =>
      have h1 := ih (by omega)
      have hsub : B - 1 - k = (B - 1 - (k + 1)) + 1 := by omega
      rw [hsub] at h1
      simp only [rawSum] at h1 ⊢
      have hidx : B - 1 - (k + 1) + 1 = B - (k + 1) := by omega
      rw [hidx] at h1
      omega
  have hB1 : B = (B - 1) + 1 := by omega
  have hfull := hrec (B - 1) le_rfl
  rw [Nat.sub_self] at hfull
  simp only [rawSum] at hfull
  conv_lhs => rw [hB1, rawSum, ← hB1, hgB, Int.add_zero]
  conv_rhs => rw [hB1, rawSum, ← hB1, Nat.sub_self, hg0, Int.add_zero]
  omega

private lemma modInv_modEq_of_modEq {M D x y : ℕ} (hDM : D ∣ M)
    (hx : Nat.Coprime x M) (hy : Nat.Coprime y M) (hxy : ZModEq (D : ℤ) (x : ℤ) (y : ℤ)) :
    ZModEq (D : ℤ) (modInv M x) (modInv M y) := by
  have h1 : ZModEq (D : ℤ) ((x : ℤ) * modInv M x) 1 :=
    zModEq_of_dvd (Int.ofNat_dvd.mpr hDM) (mul_modInv_modEq hx)
  have h2 : ZModEq (D : ℤ) ((y : ℤ) * modInv M y) 1 :=
    zModEq_of_dvd (Int.ofNat_dvd.mpr hDM) (mul_modInv_modEq hy)
  have h3 : ZModEq (D : ℤ) (modInv M y * ((x : ℤ) * modInv M x)) (modInv M y * 1) :=
    zModEq_mul_left (modInv M y) h1
  have h4 : ZModEq (D : ℤ) (modInv M y * ((x : ℤ) * modInv M x))
      (((y : ℤ) * modInv M y) * modInv M x) := by
    have ha : modInv M y * ((x : ℤ) * modInv M x) = (x : ℤ) * modInv M y * modInv M x := by ac_rfl
    rw [ha]
    exact zModEq_mul_right (modInv M x) (zModEq_mul_right (modInv M y) hxy)
  have h5 : ZModEq (D : ℤ) (((y : ℤ) * modInv M y) * modInv M x) (1 * modInv M x) :=
    zModEq_mul_right (modInv M x) h2
  rw [Int.mul_one] at h3
  rw [Int.one_mul] at h5
  exact zModEq_trans (zModEq_trans (zModEq_symm h5) (zModEq_symm h4)) h3

private lemma modEq_cancel_coprime {c m : ℕ} {a b : ℤ} (hcop : Nat.Coprime c m)
    (h : ZModEq (m : ℤ) ((c : ℤ) * a) ((c : ℤ) * b)) : ZModEq (m : ℤ) a b := by
  have hinv := mul_modInv_modEq hcop
  have h1 := zModEq_mul_left (modInv m c) h
  have hL : ZModEq (m : ℤ) (modInv m c * ((c : ℤ) * a)) (1 * a) := by
    rw [← Int.mul_assoc, Int.mul_comm (modInv m c) (c : ℤ)]
    exact zModEq_mul_right a hinv
  have hR : ZModEq (m : ℤ) (modInv m c * ((c : ℤ) * b)) (1 * b) := by
    rw [← Int.mul_assoc, Int.mul_comm (modInv m c) (c : ℤ)]
    exact zModEq_mul_right b hinv
  rw [Int.one_mul] at hL hR
  exact zModEq_trans (zModEq_trans (zModEq_symm hL) h1) hR

private lemma two_not_dvd_pow (p r : ℕ) (h : ¬ 2 ∣ p) : ¬ 2 ∣ p ^ r := by
  induction r with
  | zero => rw [pow_zero]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  | succ r ih =>
    rw [pow_succ]
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
    · exact ih h1
    · exact h h2

private lemma coprimeSum_inv_sq_block (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    ZModEq ((p ^ r : ℕ) : ℤ) (coprimeSum p (fun x => (modInv (p ^ (3 * r)) x) ^ 2) (p ^ r)) 0 := by
  let M := p ^ (3 * r)
  let P := p ^ r
  have hPM : P ∣ M := Nat.pow_dvd_pow p (by omega)
  have h2ndp : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hP_odd : P % 2 = 1 := by
    have hnd : ¬ 2 ∣ P := two_not_dvd_pow p r h2ndp
    omega
  let H := (P - 1) / 2
  have hP_eq : P = 2 * H + 1 := by
    have hP1 : 1 ≤ P := Nat.one_le_pow r p (by omega)
    dsimp only [H]; omega
  have hpP : p ∣ P := by
    have : p ^ 1 ∣ p ^ r := Nat.pow_dvd_pow p hr
    rwa [pow_one] at this
  let g : ℕ → ℤ := fun x => if p ∣ x then 0 else (modInv M x) ^ 2
  rw [coprimeSum_eq_rawSum]
  change ZModEq (P : ℤ) (rawSum g P) 0
  have hgP : g P = 0 := by dsimp only [g]; rw [if_pos hpP]
  have hrawP : rawSum g P = rawSum g (2 * H) := by
    conv_lhs => rw [hP_eq, rawSum, ← hP_eq, hgP, Int.add_zero]
  have h4_eq : ZModEq (P : ℤ) (4 * rawSum g P) (rawSum g P) := by
    rw [hrawP]
    have h4L_eq : 4 * rawSum g (2 * H) =
        rawSum (fun k => 4 * g (2 * k)) H + rawSum (fun k => 4 * g (2 * k - 1)) H := by
      rw [rawSum_two_mul, Int.mul_add, rawSum_mul_left, rawSum_mul_left]
    rw [h4L_eq]
    have h_even : ZModEq (P : ℤ) (rawSum (fun k => 4 * g (2 * k)) H) (rawSum g H) := by
      apply rawSum_congr
      intro k hk1 hk2
      dsimp only [g]
      have hdvd_iff : p ∣ 2 * k ↔ p ∣ k := by
        constructor
        · intro h; rcases hp.dvd_mul.mp h with h2 | hk
          · have := Nat.le_of_dvd (by omega) h2; omega
          · exact hk
        · intro hk; exact Nat.dvd_mul_left_of_dvd hk 2
      by_cases hk : p ∣ k
      · rw [if_pos (hdvd_iff.mpr hk), if_pos hk, Int.mul_zero]; exact zModEq_refl _ _
      · rw [if_neg (fun h => hk (hdvd_iff.mp h)), if_neg hk]
        have hcop_k : Nat.Coprime k M := Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hk).symm)
        have hcop_2k : Nat.Coprime (2 * k) M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hk (hdvd_iff.mp h))).symm)
        have hinv_k : ZModEq (P : ℤ) ((k : ℤ) * modInv M k) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_k)
        have hinv_2k : ZModEq (P : ℤ) (((2 * k : ℕ) : ℤ) * modInv M (2 * k)) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_2k)
        have hrel : ZModEq (P : ℤ) (2 * modInv M (2 * k)) (modInv M k) := by
          apply modEq_cancel_coprime (Nat.Coprime.pow_right r ((hp.coprime_iff_not_dvd.mpr hk).symm))
          have hL : (k : ℤ) * (2 * modInv M (2 * k)) = ((2 * k : ℕ) : ℤ) * modInv M (2 * k) := by
            rw [Int.natCast_mul]; ac_rfl
          rw [hL]
          exact zModEq_trans hinv_2k (zModEq_symm hinv_k)
        have hsq := zModEq_mul hrel hrel
        have h4L : 2 * modInv M (2 * k) * (2 * modInv M (2 * k)) = 4 * (modInv M (2 * k)) ^ 2 := by
          rw [int_sq]; ac_rfl
        rw [h4L, ← int_sq] at hsq
        exact hsq
    have h_odd : ZModEq (P : ℤ) (rawSum (fun k => 4 * g (2 * k - 1)) H)
        (rawSum (fun k => g (H + k)) H) := by
      apply rawSum_congr
      intro k hk1 hk2
      dsimp only [g]
      have hsub_eq : 2 * (H + k) - P = 2 * k - 1 := by omega
      have hdvd_iff : p ∣ (2 * k - 1) ↔ p ∣ (H + k) := by
        rw [← hsub_eq]
        have hleP : P ≤ 2 * (H + k) := by omega
        constructor
        · intro h
          have h2 : p ∣ 2 * (H + k) := by
            have := Nat.dvd_add h hpP
            rwa [Nat.sub_add_cancel hleP] at this
          rcases hp.dvd_mul.mp h2 with h2' | hHk
          · have := Nat.le_of_dvd (by omega) h2'; omega
          · exact hHk
        · intro hHk
          exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hHk 2) hpP
      by_cases hHk : p ∣ (H + k)
      · rw [if_pos (hdvd_iff.mpr hHk), if_pos hHk, Int.mul_zero]; exact zModEq_refl _ _
      · rw [if_neg (fun h => hHk (hdvd_iff.mp h)), if_neg hHk]
        have hcop_Hk : Nat.Coprime (H + k) M := Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hHk).symm)
        have hcop_o : Nat.Coprime (2 * k - 1) M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hHk (hdvd_iff.mp h))).symm)
        have hinv_Hk : ZModEq (P : ℤ) (((H + k : ℕ) : ℤ) * modInv M (H + k)) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_Hk)
        have hinv_o : ZModEq (P : ℤ) (((2 * k - 1 : ℕ) : ℤ) * modInv M (2 * k - 1)) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_o)
        have hcong : ZModEq (P : ℤ) ((2 * k - 1 : ℕ) : ℤ) (2 * ((H + k : ℕ) : ℤ)) := by
          unfold ZModEq
          refine ⟨1, ?_⟩
          rw [Int.mul_one, Int.natCast_add, Int.ofNat_sub (by omega : 1 ≤ 2 * k), Int.natCast_mul]
          omega
        have hrel : ZModEq (P : ℤ) (2 * modInv M (2 * k - 1)) (modInv M (H + k)) := by
          apply modEq_cancel_coprime (Nat.Coprime.pow_right r ((hp.coprime_iff_not_dvd.mpr hHk).symm))
          have h1 : ((H + k : ℕ) : ℤ) * (2 * modInv M (2 * k - 1)) =
              (2 * ((H + k : ℕ) : ℤ)) * modInv M (2 * k - 1) := by ac_rfl
          rw [h1]
          have h2 := zModEq_mul_right (modInv M (2 * k - 1)) (zModEq_symm hcong)
          exact zModEq_trans (zModEq_trans h2 hinv_o) (zModEq_symm hinv_Hk)
        have hsq := zModEq_mul hrel hrel
        have h4L : 2 * modInv M (2 * k - 1) * (2 * modInv M (2 * k - 1)) = 4 * (modInv M (2 * k - 1)) ^ 2 := by
          rw [int_sq]; ac_rfl
        rw [h4L, ← int_sq] at hsq
        exact hsq
    have hsum := zModEq_add h_even h_odd
    rw [← rawSum_add, show H + H = 2 * H by omega] at hsum
    exact hsum
  have h3_zero : ZModEq (P : ℤ) ((3 : ℤ) * rawSum g P) ((3 : ℤ) * 0) := by
    rw [Int.mul_zero]
    have hsub := zModEq_sub h4_eq (zModEq_refl (P : ℤ) (rawSum g P))
    have hL : 4 * rawSum g P - rawSum g P = 3 * rawSum g P := by omega
    have hR : rawSum g P - rawSum g P = 0 := by omega
    rwa [hL, hR] at hsub
  have hcop3 : Nat.Coprime 3 P := by
    apply Nat.Coprime.pow_right r
    have hnd3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    exact (hp.coprime_iff_not_dvd.mpr hnd3).symm
  exact modEq_cancel_coprime hcop3 h3_zero

private lemma coprimeSum_inv_sq_mul (p r m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    ZModEq ((p ^ r : ℕ) : ℤ) (coprimeSum p (fun x => (modInv (p ^ (3 * r)) x) ^ 2) (m * p ^ r)) 0 := by
  let M := p ^ (3 * r)
  let P := p ^ r
  have hPM : P ∣ M := Nat.pow_dvd_pow p (by omega)
  have hpP : p ∣ P := by
    have : p ^ 1 ∣ p ^ r := Nat.pow_dvd_pow p hr
    rwa [pow_one] at this
  induction m with
  | zero => simp [coprimeSum, zModEq_refl]
  | succ m ih =>
    rw [coprimeSum_eq_rawSum] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul, rawSum_add]
    have hblock : ZModEq (P : ℤ)
        (rawSum (fun x => if p ∣ (m * P + x) then 0 else (modInv M (m * P + x)) ^ 2) P)
        (rawSum (fun x => if p ∣ x then 0 else (modInv M x) ^ 2) P) := by
      apply rawSum_congr
      intro x hx1 hx2
      have hdvd_iff : p ∣ (m * P + x) ↔ p ∣ x :=
        Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd hpP m)
      by_cases hx : p ∣ x
      · rw [if_pos (hdvd_iff.mpr hx), if_pos hx]; exact zModEq_refl _ _
      · rw [if_neg (fun h => hx (hdvd_iff.mp h)), if_neg hx]
        have hcop1 : Nat.Coprime (m * P + x) M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hx (hdvd_iff.mp h))).symm)
        have hcop2 : Nat.Coprime x M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hx).symm)
        have hcong : ZModEq (P : ℤ) ((m * P + x : ℕ) : ℤ) (x : ℤ) := by
          unfold ZModEq
          refine ⟨-(m : ℤ), ?_⟩
          rw [Int.natCast_add, Int.natCast_mul, Int.mul_neg, Int.mul_comm (P : ℤ) (m : ℤ)]
          omega
        have hinv := modInv_modEq_of_modEq hPM hcop1 hcop2 hcong
        rw [int_sq, int_sq]
        exact zModEq_mul hinv hinv
    have h0 := coprimeSum_inv_sq_block p r hp hp5 hr
    rw [coprimeSum_eq_rawSum] at h0
    have hsum := zModEq_add ih (zModEq_trans hblock h0)
    rwa [Int.add_zero] at hsum

private lemma coprimeSum_inv_zero_mod_P (p r m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    ZModEq ((p ^ r : ℕ) : ℤ) (coprimeSum p (fun x => modInv (p ^ (3 * r)) x) (m * p ^ r)) 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [coprimeSum, zModEq_refl]
  · let M := p ^ (3 * r)
    let P := p ^ r
    let B := m * P
    have hPM : P ∣ M := Nat.pow_dvd_pow p (by omega)
    have hP1 : 1 ≤ P := Nat.one_le_pow r p (by omega)
    have hB1 : 1 ≤ B := Nat.mul_pos (by omega) hP1
    have hpP : p ∣ P := by have : p ^ 1 ∣ p ^ r := Nat.pow_dvd_pow p hr; rwa [pow_one] at this
    have hpB : p ∣ B := Nat.dvd_mul_left_of_dvd hpP m
    let g : ℕ → ℤ := fun x => if p ∣ x then 0 else modInv M x
    rw [coprimeSum_eq_rawSum]
    change ZModEq (P : ℤ) (rawSum g B) 0
    have hrev : rawSum g B = rawSum (fun x => g (B - x)) B :=
      rawSum_rev g B hB1 (by dsimp only [g]; rw [if_pos (Nat.dvd_zero p)]) (by dsimp only [g]; rw [if_pos hpB])
    have hneg : ZModEq (P : ℤ) (rawSum (fun x => g (B - x)) B) (rawSum (fun x => -g x) B) := by
      apply rawSum_congr
      intro x hx1 hx2
      dsimp only [g]
      have hdvd_iff : p ∣ (B - x) ↔ p ∣ x := by
        constructor
        · intro h
          have h1 : p ∣ (B - x) + x := by rw [Nat.sub_add_cancel hx2]; exact hpB
          exact (Nat.dvd_add_right h).mp h1
        · intro hx; exact Nat.dvd_sub hpB hx
      by_cases hx : p ∣ x
      · rw [if_pos (hdvd_iff.mpr hx), if_pos hx, Int.neg_zero]; exact zModEq_refl _ _
      · rw [if_neg (fun h => hx (hdvd_iff.mp h)), if_neg hx]
        have hcop1 : Nat.Coprime (B - x) M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hx (hdvd_iff.mp h))).symm)
        have hcop2 : Nat.Coprime x M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hx).symm)
        have hinv1 : ZModEq (P : ℤ) (((B - x : ℕ) : ℤ) * modInv M (B - x)) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop1)
        have hinv2 : ZModEq (P : ℤ) ((x : ℤ) * modInv M x) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop2)
        apply modEq_cancel_coprime (Nat.Coprime.pow_right r ((hp.coprime_iff_not_dvd.mpr hx).symm))
        have hcong : ZModEq (P : ℤ) ((B - x : ℕ) : ℤ) (-(x : ℤ)) := by
          unfold ZModEq
          refine ⟨-(m : ℤ), ?_⟩
          have hsub : ((B - x : ℕ) : ℤ) = (B : ℤ) - (x : ℤ) := Int.ofNat_sub hx2
          rw [hsub]
          have hBcast : (B : ℤ) = (m : ℤ) * (P : ℤ) := by dsimp only [B]; rw [Int.natCast_mul]
          rw [hBcast]
          have : (P : ℤ) * -(m : ℤ) = -((m : ℤ) * (P : ℤ)) := by rw [Int.mul_neg, Int.mul_comm]
          omega
        have h1 : ZModEq (P : ℤ) ((x : ℤ) * modInv M (B - x)) (-1) := by
          have h2 := zModEq_mul_right (modInv M (B - x)) (zModEq_symm hcong)
          have h3 := zModEq_trans h2 hinv1
          have h4 := zModEq_neg h3
          rwa [Int.neg_mul, Int.neg_neg] at h4
        have h2 : ZModEq (P : ℤ) ((x : ℤ) * -modInv M x) (-1) := by
          rw [Int.mul_neg]
          exact zModEq_neg hinv2
        exact zModEq_trans h1 (zModEq_symm h2)
    have h2S : ZModEq (P : ℤ) (2 * rawSum g B) 0 := by
      have hneg_sum : rawSum (fun x => -g x) B = -rawSum g B := by
        have := rawSum_mul_left (-1) g B
        have h1 : ∀ x, (-1 : ℤ) * g x = -g x := fun x => by omega
        have h2 : rawSum (fun x => (-1 : ℤ) * g x) B = rawSum (fun x => -g x) B := by
          induction B with
          | zero => rfl
          | succ n ihn => simp only [rawSum]; rw [ihn, h1]
        rw [← h2, ← this]; omega
      rw [hneg_sum] at hneg
      have hadd := zModEq_add (zModEq_refl (P : ℤ) (rawSum g B)) (by rwa [← hrev] at hneg)
      have hL : rawSum g B + rawSum g B = 2 * rawSum g B := by omega
      have hR : rawSum g B + -rawSum g B = 0 := by omega
      rwa [hL, hR] at hadd
    have hcop2 : Nat.Coprime 2 P := by
      apply Nat.Coprime.pow_right r
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact (hp.coprime_iff_not_dvd.mpr hnd2).symm
    exact modEq_cancel_coprime hcop2 (by rwa [Int.mul_zero])

private lemma coprimeSum_inv_mod_2r (p r m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    ZModEq ((p ^ (2 * r) : ℕ) : ℤ) (coprimeSum p (fun x => modInv (p ^ (3 * r)) x) (m * p ^ r)) 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [coprimeSum, zModEq_refl]
  · let M := p ^ (3 * r)
    let P := p ^ r
    let P2 := p ^ (2 * r)
    let B := m * P
    have hP2M : P2 ∣ M := Nat.pow_dvd_pow p (by omega)
    have hP1 : 1 ≤ P := Nat.one_le_pow r p (by omega)
    have hB1 : 1 ≤ B := Nat.mul_pos (by omega) hP1
    have hpP : p ∣ P := by have : p ^ 1 ∣ p ^ r := Nat.pow_dvd_pow p hr; rwa [pow_one] at this
    have hpB : p ∣ B := Nat.dvd_mul_left_of_dvd hpP m
    let g : ℕ → ℤ := fun x => if p ∣ x then 0 else modInv M x
    rw [coprimeSum_eq_rawSum]
    change ZModEq (P2 : ℤ) (rawSum g B) 0
    have hrev : rawSum g B = rawSum (fun x => g (B - x)) B :=
      rawSum_rev g B hB1 (by dsimp only [g]; rw [if_pos (Nat.dvd_zero p)]) (by dsimp only [g]; rw [if_pos hpB])
    have h2S : 2 * rawSum g B = rawSum (fun x => g x + g (B - x)) B := by
      have hsum_add : ∀ k, rawSum g k + rawSum (fun x => g (B - x)) k =
          rawSum (fun x => g x + g (B - x)) k := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp only [rawSum]; omega
      have := hsum_add B
      omega
    have hpair : ZModEq (P2 : ℤ) (rawSum (fun x => g x + g (B - x)) B)
        ((B : ℤ) * rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B) := by
      rw [rawSum_mul_left]
      apply rawSum_congr
      intro x hx1 hx2
      dsimp only [g]
      have hdvd_iff : p ∣ (B - x) ↔ p ∣ x := by
        constructor
        · intro h
          have h1 : p ∣ (B - x) + x := by rw [Nat.sub_add_cancel hx2]; exact hpB
          exact (Nat.dvd_add_right h).mp h1
        · intro hx; exact Nat.dvd_sub hpB hx
      by_cases hx : p ∣ x
      · rw [if_pos hx, if_pos (hdvd_iff.mpr hx), if_pos hx, Int.add_zero, Int.mul_zero]; exact zModEq_refl _ _
      · rw [if_neg hx, if_neg (fun h => hx (hdvd_iff.mp h)), if_neg hx]
        have hcop_x : Nat.Coprime x M := Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hx).symm)
        have hcop_Bx : Nat.Coprime (B - x) M :=
          Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hx (hdvd_iff.mp h))).symm)
        have hcop_prod : Nat.Coprime (x * (B - x)) P2 :=
          Nat.Coprime.mul_left (Nat.Coprime.pow_right (2 * r) ((hp.coprime_iff_not_dvd.mpr hx).symm))
            (Nat.Coprime.pow_right (2 * r) ((hp.coprime_iff_not_dvd.mpr (fun h => hx (hdvd_iff.mp h))).symm))
        apply modEq_cancel_coprime hcop_prod
        have hix : ZModEq (P2 : ℤ) ((x : ℤ) * modInv M x) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hP2M) (mul_modInv_modEq hcop_x)
        have hiBx : ZModEq (P2 : ℤ) (((B - x : ℕ) : ℤ) * modInv M (B - x)) 1 :=
          zModEq_of_dvd (Int.ofNat_dvd.mpr hP2M) (mul_modInv_modEq hcop_Bx)
        have hL : ((x * (B - x) : ℕ) : ℤ) * (modInv M x + modInv M (B - x)) =
            ((B - x : ℕ) : ℤ) * ((x : ℤ) * modInv M x) + (x : ℤ) * (((B - x : ℕ) : ℤ) * modInv M (B - x)) := by
          rw [Int.natCast_mul, Int.mul_add]
          congr 1 <;> ac_rfl
        have hR : ((x * (B - x) : ℕ) : ℤ) * ((B : ℤ) * (modInv M x * modInv M (B - x))) =
            (B : ℤ) * (((x : ℤ) * modInv M x) * (((B - x : ℕ) : ℤ) * modInv M (B - x))) := by
          rw [Int.natCast_mul]; ac_rfl
        rw [hL, hR]
        have hLmod : ZModEq (P2 : ℤ)
            (((B - x : ℕ) : ℤ) * ((x : ℤ) * modInv M x) + (x : ℤ) * (((B - x : ℕ) : ℤ) * modInv M (B - x)))
            (((B - x : ℕ) : ℤ) * 1 + (x : ℤ) * 1) :=
          zModEq_add (zModEq_mul_left _ hix) (zModEq_mul_left _ hiBx)
        have hRmod : ZModEq (P2 : ℤ)
            ((B : ℤ) * (((x : ℤ) * modInv M x) * (((B - x : ℕ) : ℤ) * modInv M (B - x))))
            ((B : ℤ) * (1 * 1)) :=
          zModEq_mul_left (B : ℤ) (zModEq_mul hix hiBx)
        have hBx_add : ((B - x : ℕ) : ℤ) * 1 + (x : ℤ) * 1 = (B : ℤ) * (1 * 1) := by
          rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.ofNat_sub hx2]; omega
        rw [hBx_add] at hLmod
        exact zModEq_trans hLmod (zModEq_symm hRmod)
    have hinner : ZModEq (P : ℤ)
        (rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B) 0 := by
      have hPM : P ∣ M := Nat.pow_dvd_pow p (by omega)
      have hneg_sq : ZModEq (P : ℤ)
          (rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B)
          (rawSum (fun x => -(if p ∣ x then 0 else (modInv M x) ^ 2)) B) := by
        apply rawSum_congr
        intro x hx1 hx2
        by_cases hx : p ∣ x
        · rw [if_pos hx, if_pos hx, Int.neg_zero]; exact zModEq_refl _ _
        · rw [if_neg hx, if_neg hx]
          have hdvd_iff : ¬ p ∣ (B - x) := fun h => hx (by
            have h1 : p ∣ (B - x) + x := by rw [Nat.sub_add_cancel hx2]; exact hpB
            exact (Nat.dvd_add_right h).mp h1)
          have hcop_x : Nat.Coprime x M := Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hx).symm)
          have hcop_Bx : Nat.Coprime (B - x) M := Nat.Coprime.pow_right (3 * r) ((hp.coprime_iff_not_dvd.mpr hdvd_iff).symm)
          have hinv_Bx : ZModEq (P : ℤ) (modInv M (B - x)) (-modInv M x) := by
            apply modEq_cancel_coprime (Nat.Coprime.pow_right r ((hp.coprime_iff_not_dvd.mpr hx).symm))
            have hinv1 : ZModEq (P : ℤ) (((B - x : ℕ) : ℤ) * modInv M (B - x)) 1 :=
              zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_Bx)
            have hinv2 : ZModEq (P : ℤ) ((x : ℤ) * modInv M x) 1 :=
              zModEq_of_dvd (Int.ofNat_dvd.mpr hPM) (mul_modInv_modEq hcop_x)
            have hcong : ZModEq (P : ℤ) ((B - x : ℕ) : ℤ) (-(x : ℤ)) := by
              unfold ZModEq
              refine ⟨-(m : ℤ), ?_⟩
              rw [Int.ofNat_sub hx2]
              have hBc : (B : ℤ) = (m : ℤ) * (P : ℤ) := by dsimp only [B]; rw [Int.natCast_mul]
              rw [hBc]
              have : (P : ℤ) * -(m : ℤ) = -((m : ℤ) * (P : ℤ)) := by rw [Int.mul_neg, Int.mul_comm]
              omega
            have h1 : ZModEq (P : ℤ) ((x : ℤ) * modInv M (B - x)) (-1) := by
              have h2 := zModEq_neg (zModEq_trans (zModEq_mul_right (modInv M (B - x)) (zModEq_symm hcong)) hinv1)
              rwa [Int.neg_mul, Int.neg_neg] at h2
            have h2 : ZModEq (P : ℤ) ((x : ℤ) * -modInv M x) (-1) := by
              rw [Int.mul_neg]; exact zModEq_neg hinv2
            exact zModEq_trans h1 (zModEq_symm h2)
          have hmul := zModEq_mul_left (modInv M x) hinv_Bx
          rwa [Int.mul_neg, ← int_sq] at hmul
      have hsq0 := coprimeSum_inv_sq_mul p r m hp hp5 hr
      rw [coprimeSum_eq_rawSum] at hsq0
      have hneg_pull : rawSum (fun x => -(if p ∣ x then 0 else (modInv M x) ^ 2)) B =
          -rawSum (fun x => if p ∣ x then 0 else (modInv M x) ^ 2) B := by
        have h := rawSum_mul_left (-1) (fun x => if p ∣ x then 0 else (modInv M x) ^ 2) B
        have h1 : ∀ x, (-1 : ℤ) * (if p ∣ x then 0 else (modInv M x) ^ 2) =
            -(if p ∣ x then 0 else (modInv M x) ^ 2) := fun x => by omega
        have h2 : rawSum (fun x => (-1 : ℤ) * (if p ∣ x then 0 else (modInv M x) ^ 2)) B =
            rawSum (fun x => -(if p ∣ x then 0 else (modInv M x) ^ 2)) B := by
          induction B with
          | zero => rfl
          | succ n ihn => simp only [rawSum]; rw [ihn, h1]
        rw [← h2, ← h]; omega
      rw [hneg_pull] at hneg_sq
      have hneg0 : ZModEq (P : ℤ) (-rawSum (fun x => if p ∣ x then 0 else (modInv M x) ^ 2) B) 0 := by
        have := zModEq_neg hsq0; rwa [Int.neg_zero] at this
      exact zModEq_trans hneg_sq hneg0
    have hmul_zero : ZModEq (P2 : ℤ)
        ((B : ℤ) * rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B) 0 := by
      rcases hinner with ⟨q, hq⟩
      unfold ZModEq
      refine ⟨(m : ℤ) * q, ?_⟩
      have h0 : 0 - (B : ℤ) * rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B =
          (B : ℤ) * (0 - rawSum (fun x => if p ∣ x then 0 else modInv M x * modInv M (B - x)) B) := by
        rw [Int.mul_sub, Int.mul_zero]
      rw [h0, hq]
      have hBc : (B : ℤ) = (m : ℤ) * (P : ℤ) := by dsimp only [B]; rw [Int.natCast_mul]
      have hP2c : (P2 : ℤ) = (P : ℤ) * (P : ℤ) := by
        dsimp only [P2, P]; rw [← Int.natCast_mul, ← pow_add]; congr 2; omega
      rw [hBc, hP2c]
      ac_rfl
    have h2S_zero : ZModEq (P2 : ℤ) (2 * rawSum g B) 0 := by
      rw [h2S]; exact zModEq_trans hpair hmul_zero
    have hcop2 : Nat.Coprime 2 P2 := by
      apply Nat.Coprime.pow_right (2 * r)
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact (hp.coprime_iff_not_dvd.mpr hnd2).symm
    exact modEq_cancel_coprime hcop2 (by rwa [Int.mul_zero])

private lemma coprimeProdNat_add_modEq (p r a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (ha : p ^ (r - 1) ∣ a) (hb : p ^ (r - 1) ∣ b) :
    coprimeProdNat p (p * (a + b)) ≡ coprimeProdNat p (p * a) * coprimeProdNat p (p * b) [MOD p ^ (3 * r)] := by
  let M := p ^ (3 * r)
  let P := p ^ r
  let P2 := p ^ (2 * r)
  rcases ha with ⟨ma, rfl⟩
  rcases hb with ⟨mb, rfl⟩
  have hPa : p * (p ^ (r - 1) * ma) = ma * P := by
    have : p * p ^ (r - 1) = P := by
      dsimp only [P]; rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [← Nat.mul_assoc, this, Nat.mul_comm]
  have hPb : p * (p ^ (r - 1) * mb) = mb * P := by
    have : p * p ^ (r - 1) = P := by
      dsimp only [P]; rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [← Nat.mul_assoc, this, Nat.mul_comm]
  apply natModEq_of_zModEq
  rw [Nat.mul_add, coprimeProdNat_add, Int.natCast_mul]
  have hshift := coprimeProdShift_modEq_unit p M hp ⟨3 * r, rfl⟩ ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) (p * (p ^ (r - 1) * mb))
  have hA_dvd : (P : ℤ) ∣ ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) := by
    rw [hPa]; exact ⟨(ma : ℤ), by rw [Int.natCast_mul, Int.mul_comm]⟩
  have hA3 : (M : ℤ) ∣ ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) ^ 3 := by
    rcases hA_dvd with ⟨t, ht⟩
    refine ⟨t ^ 3, ?_⟩
    rw [ht, mul_pow]
    have hM3 : (M : ℤ) = (P : ℤ) ^ 3 := by
      dsimp only [M, P]; rw [← Int.natCast_pow, ← pow_mul, Nat.mul_comm]
    rw [hM3]
  have hexp := coprimeProdUnit_expand p M ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) hA3 (p * (p ^ (r - 1) * mb))
  have hS1 : ZModEq (P2 : ℤ) (coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
    rw [hPb]; exact coprimeSum_inv_mod_2r p r mb hp hp5 hr
  have hAS1 : ZModEq (M : ℤ)
      (((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) * coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
    rcases hA_dvd with ⟨t1, ht1⟩
    rcases hS1 with ⟨t2, ht2⟩
    unfold ZModEq
    refine ⟨t1 * t2, ?_⟩
    have h0 : 0 - ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) * coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb)) =
        ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) * (0 - coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) := by
      rw [Int.mul_sub, Int.mul_zero]
    rw [h0, ht1, ht2]
    have hM12 : (M : ℤ) = (P : ℤ) * (P2 : ℤ) := by
      dsimp only [M, P, P2]; rw [← Int.natCast_mul, ← pow_add]; congr 2; omega
    rw [hM12]; ac_rfl
  have hE2 : ZModEq (P : ℤ) (coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
    have h2E := two_mul_coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))
    have hS1P : ZModEq (P : ℤ) (coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
      rw [hPb]; exact coprimeSum_inv_zero_mod_P p r mb hp hp5 hr
    have hS2P : ZModEq (P : ℤ) (coprimeSum p (fun x => (modInv M x) ^ 2) (p * (p ^ (r - 1) * mb))) 0 := by
      rw [hPb]; exact coprimeSum_inv_sq_mul p r mb hp hp5 hr
    have h2mod : ZModEq (P : ℤ) ((2 : ℤ) * coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
      rw [h2E]
      have hsq : ZModEq (P : ℤ) (coprimeSum p (fun x => modInv M x) (p * (p ^ (r - 1) * mb)) ^ 2) 0 := by
        rw [int_sq]; simpa using zModEq_mul hS1P hS1P
      simpa using zModEq_sub hsq hS2P
    have hcop2 : Nat.Coprime 2 P := by
      apply Nat.Coprime.pow_right r
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact (hp.coprime_iff_not_dvd.mpr hnd2).symm
    exact modEq_cancel_coprime hcop2 (by rwa [Int.mul_zero])
  have hA2E2 : ZModEq (M : ℤ)
      (((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) ^ 2 *
        coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) 0 := by
    rcases hA_dvd with ⟨t1, ht1⟩
    rcases hE2 with ⟨t2, ht2⟩
    unfold ZModEq
    refine ⟨t1 ^ 2 * t2, ?_⟩
    have h0 : 0 - ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) ^ 2 * coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb)) =
        ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) ^ 2 * (0 - coprimeE2 p (fun x => modInv M x) (p * (p ^ (r - 1) * mb))) := by
      rw [Int.mul_sub, Int.mul_zero]
    rw [h0, ht1, mul_pow, ht2]
    have hM21 : (M : ℤ) = (P : ℤ) ^ 2 * (P : ℤ) := by
      dsimp only [M, P]; rw [← Int.natCast_pow, ← Int.natCast_mul, ← pow_mul, ← pow_add]; congr 2; omega
    rw [hM21]; ac_rfl
  have hunit1 : ZModEq (M : ℤ)
      (coprimeProdUnit p M ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) (p * (p ^ (r - 1) * mb))) 1 := by
    have h1 := zModEq_add (zModEq_add (zModEq_refl (M : ℤ) (1 : ℤ)) hAS1) hA2E2
    rw [Int.add_zero, Int.add_zero] at h1
    exact zModEq_trans hexp h1
  have hshift_eq : ZModEq (M : ℤ)
      (coprimeProdShift p ((p * (p ^ (r - 1) * ma) : ℕ) : ℤ) (p * (p ^ (r - 1) * mb)))
      (coprimeProdNat p (p * (p ^ (r - 1) * mb)) : ℤ) := by
    have h1 := zModEq_mul_left (coprimeProdNat p (p * (p ^ (r - 1) * mb)) : ℤ) hunit1
    rw [Int.mul_one] at h1
    exact zModEq_trans hshift h1
  exact zModEq_mul_left (coprimeProdNat p (p * (p ^ (r - 1) * ma)) : ℤ) hshift_eq

private lemma coprimeProdNat_mul_const_modEq (p r m c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (hm : p ^ (r - 1) ∣ m) :
    coprimeProdNat p (p * (c * m)) ≡ (coprimeProdNat p (p * m)) ^ c [MOD p ^ (3 * r)] := by
  induction c with
  | zero => simp [coprimeProdNat]; rfl
  | succ c ih =>
    rw [Nat.add_mul, Nat.one_mul, pow_succ]
    have h1 := coprimeProdNat_add_modEq p r (c * m) m hp hp5 hr (Nat.dvd_mul_left_of_dvd hm c) hm
    exact Nat.ModEq.trans h1 (Nat.ModEq.mul_right _ ih)

private lemma main_proof :
    ∀ (p n r : ℕ), p.Prime → 5 ≤ p → 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  intro p n r hp hp5 hn hr
  let m := n * p ^ (r - 1)
  have hm_pos : 0 < m := Nat.mul_pos hn (Nat.pow_pos (by omega))
  have hm_dvd : p ^ (r - 1) ∣ m := Nat.dvd_mul_left (p ^ (r - 1)) n
  have hpm_eq : n * p ^ r = p * m := by
    dsimp only [m]
    have : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [this]; ac_rfl
  rw [hpm_eq]
  have hstep := a_step_nat_eq p m (by omega) hm_pos
  let q := coprimeProdNat p (p * m)
  have hq : ∀ c, coprimeProdNat p (p * (c * m)) ≡ q ^ c [MOD p ^ (3 * r)] := fun c =>
    coprimeProdNat_mul_const_modEq p r m c hp hp5 hr hm_dvd
  have hden_mod : coprimeProdNat p (p * (6 * m)) * coprimeProdNat p (p * (4 * m)) *
      coprimeProdNat p (p * (2 * m)) * coprimeProdNat p (p * m) ^ 2 ≡ q ^ 14 [MOD p ^ (3 * r)] := by
    have h1 := Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (hq 6) (hq 4)) (hq 2))
      (Nat.ModEq.refl (q ^ 2))
    have hpow : q ^ 6 * q ^ 4 * q ^ 2 * q ^ 2 = q ^ 14 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rwa [hpow] at h1
  have hnum_mod : coprimeProdNat p (p * (8 * m)) * coprimeProdNat p (p * (3 * m)) ^ 2 ≡
      q ^ 14 [MOD p ^ (3 * r)] := by
    have h3sq : coprimeProdNat p (p * (3 * m)) ^ 2 ≡ (q ^ 3) ^ 2 [MOD p ^ (3 * r)] := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.ModEq.mul (hq 3) (hq 3)
    have h1 := Nat.ModEq.mul (hq 8) h3sq
    have hpow : q ^ 8 * (q ^ 3) ^ 2 = q ^ 14 := by
      rw [← pow_mul, ← pow_add]
    rwa [hpow] at h1
  have hmul_mod : a (p * m) * q ^ 14 ≡ a m * q ^ 14 [MOD p ^ (3 * r)] := by
    have hL := Nat.ModEq.mul_left (a (p * m)) hden_mod.symm
    have hR := Nat.ModEq.mul_left (a m) hnum_mod
    rw [hstep] at hL
    exact Nat.ModEq.trans hL hR
  have hcop_q : Nat.Coprime (q ^ 14) (p ^ (3 * r)) :=
    Nat.Coprime.pow_right (3 * r) (Nat.Coprime.pow_left 14 (coprimeProdNat_coprime p hp (p * m)))
  exact Nat.ModEq.cancel_right_of_coprime hcop_q.symm hmul_mod

end OMA.P_oeis_a364516

theorem OMA.solution : type_of% @OMA.S_oeis_a364516.main :=
  OMA.P_oeis_a364516.main_proof
