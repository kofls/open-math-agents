import OMAStatements.S_oeis_a058383

/-!
Proof of OEIS A058383 (`oeis-a058383`):
For `x ≥ 7`, `φ(x) + φ(x - 1) = (4 * x - 3) / 3 ↔ x.Prime ∧ ∃ a b > 0, x = 1 + 2^a * 3^b`.
- (←) If `x = 1 + 2^a * 3^b` is prime with `a, b > 0`, then `φ(x) = x - 1` and
  `φ(x - 1) = (x - 1) / 3`, so `φ(x) + φ(x - 1) = 4*(x - 1)/3 = (4*x - 3)/3`.
- (→) Since `x ≥ 7`, both `φ(x)` and `φ(x - 1)` are even, so `(4*x - 3)/3` is even,
  ruling out `x ≡ 2, 5 (mod 6)`.
  For `x ≡ 0 (mod 6)`: `φ(x) ≤ x/3` and `φ(x - 1) ≤ x - 2` give `< (4*x - 3)/3`.
  For `x ≡ 3 (mod 6)`: `φ(x) ≤ 2*x/3` and `φ(x - 1) ≤ (x - 1)/2` give `< (4*x - 3)/3`.
  For `x ≡ 4 (mod 6)`: `φ(x) ≤ x/2` and `φ(x - 1) ≤ 2*(x - 1)/3` give `< (4*x - 3)/3`.
  Thus `x ≡ 1 (mod 6)`, so `6 ∣ x - 1` and `φ(x - 1) ≤ (x - 1)/3`.
  Since `φ(x) ≤ x - 1` and `φ(x) + φ(x - 1) = (x - 1) + (x - 1)/3`, we must have
  `φ(x) = x - 1` (hence `x` is prime) and `φ(x - 1) = (x - 1)/3`.
  Factoring out the 2-part and 3-part of `x - 1 = 2^a * 3^b * m` (`gcd(m, 6) = 1`)
  gives `φ(m) = m`, hence `m = 1` and `x = 1 + 2^a * 3^b`.
-/

namespace OEISA058383

private lemma totient_le_half_of_even {n : ℕ} (h2 : 2 ∣ n) : 2 * n.totient ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hord := Nat.ordProj_dvd n 2
    let a := n.factorization 2
    have ha : 0 < a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
    obtain ⟨m, hm⟩ := hord
    have hcop : Nat.Coprime (2 ^ a) m := by
      have hm_ndvd : ¬ 2 ∣ m := by
        intro h2m
        have hpow : 2 ^ (a + 1) ∣ n := by
          obtain ⟨k, rfl⟩ := h2m
          refine ⟨k, ?_⟩
          rw [hm, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp hpow
        omega
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm_ndvd).pow_left a
    have hphi : n.totient = (2 ^ a).totient * m.totient := by
      rw [hm, Nat.totient_mul hcop]
    have hphi2 : (2 ^ a).totient = 2 ^ (a - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_two ha]; simp
    have h2pow : 2 * 2 ^ (a - 1) = 2 ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    calc 2 * n.totient = (2 * 2 ^ (a - 1)) * m.totient := by rw [hphi, hphi2]; ring
      _ = 2 ^ a * m.totient := by rw [h2pow]
      _ ≤ 2 ^ a * m := Nat.mul_le_mul_left _ (Nat.totient_le m)
      _ = n := hm.symm

private lemma totient_le_two_thirds_of_dvd_three {n : ℕ} (h3 : 3 ∣ n) : 3 * n.totient ≤ 2 * n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hord := Nat.ordProj_dvd n 3
    let b := n.factorization 3
    have hb : 0 < b := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 h3
    obtain ⟨m, hm⟩ := hord
    have hcop : Nat.Coprime (3 ^ b) m := by
      have hm_ndvd : ¬ 3 ∣ m := by
        intro h3m
        have hpow : 3 ^ (b + 1) ∣ n := by
          obtain ⟨k, rfl⟩ := h3m
          refine ⟨k, ?_⟩
          rw [hm, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn0).mp hpow
        omega
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr hm_ndvd).pow_left b
    have hphi : n.totient = (3 ^ b).totient * m.totient := by
      rw [hm, Nat.totient_mul hcop]
    have hphi3 : (3 ^ b).totient = 2 * 3 ^ (b - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_three hb]; ring
    have h3pow : 3 * 3 ^ (b - 1) = 3 ^ b := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    calc 3 * n.totient = 2 * (3 * 3 ^ (b - 1)) * m.totient := by rw [hphi, hphi3]; ring
      _ = 2 * 3 ^ b * m.totient := by rw [h3pow]
      _ ≤ 2 * 3 ^ b * m := Nat.mul_le_mul_left _ (Nat.totient_le m)
      _ = 2 * n := by rw [hm]; ring

private lemma factor_two_three {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∣ n) (h3 : 3 ∣ n) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧
      n = 2 ^ a * 3 ^ b * m ∧ 3 * n.totient = 2 ^ a * 3 ^ b * m.totient := by
  let a := n.factorization 2
  let b := n.factorization 3
  have ha : 0 < a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
  have hb : 0 < b := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 h3
  have h2a : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have h3b : 3 ^ b ∣ n := Nat.ordProj_dvd n 3
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (by decide : Nat.Coprime 2 3).pow a b
  have h6ab : 2 ^ a * 3 ^ b ∣ n := hcop23.mul_dvd_of_dvd_of_dvd h2a h3b
  obtain ⟨m, hm⟩ := h6ab
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hm; exact (hn0 hm).elim
    · exact hp
  have hm2 : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨k, rfl⟩ := h2m
    have hpow : 2 ^ (a + 1) ∣ n := ⟨3 ^ b * k, by rw [hm, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp hpow
    omega
  have hm3 : ¬ 3 ∣ m := by
    intro h3m
    obtain ⟨k, rfl⟩ := h3m
    have hpow : 3 ^ (b + 1) ∣ n := ⟨2 ^ a * k, by rw [hm, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn0).mp hpow
    omega
  have hcop2m : Nat.Coprime (2 ^ a) m := (Nat.prime_two.coprime_iff_not_dvd.mpr hm2).pow_left a
  have hcop3m : Nat.Coprime (3 ^ b) m := (Nat.prime_three.coprime_iff_not_dvd.mpr hm3).pow_left b
  have hcop6m : Nat.Coprime (2 ^ a * 3 ^ b) m := hcop2m.mul_left hcop3m
  have hphi : n.totient = (2 ^ a).totient * (3 ^ b).totient * m.totient := by
    rw [hm, Nat.totient_mul hcop6m, Nat.totient_mul hcop23]
  have hphi2 : (2 ^ a).totient = 2 ^ (a - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two ha]; simp
  have hphi3 : (3 ^ b).totient = 2 * 3 ^ (b - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_three hb]; ring
  have h2pow : 2 * 2 ^ (a - 1) = 2 ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  have h3pow : 3 * 3 ^ (b - 1) = 3 ^ b := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  refine ⟨a, b, m, ha, hb, hm0, hm2, hm3, hm, ?_⟩
  calc 3 * n.totient
      = (2 * 2 ^ (a - 1)) * (3 * 3 ^ (b - 1)) * m.totient := by rw [hphi, hphi2, hphi3]; ring
    _ = 2 ^ a * 3 ^ b * m.totient := by rw [h2pow, h3pow]

private lemma totient_le_third_of_dvd_six {n : ℕ} (h6 : 6 ∣ n) : 3 * n.totient ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h2 : 2 ∣ n := dvd_trans (by decide) h6
    have h3 : 3 ∣ n := dvd_trans (by decide) h6
    obtain ⟨a, b, m, _, _, _, _, _, hm, hphi⟩ := factor_two_three hn0 h2 h3
    rw [hphi, hm]
    exact Nat.mul_le_mul_left _ (Nat.totient_le m)

private lemma totient_eq_self_iff_le_one {m : ℕ} (hm : 0 < m) (h : m.totient = m) : m = 1 := by
  by_contra hne
  have hm2 : 2 ≤ m := by omega
  have hlt : m.totient < m := Nat.totient_lt m (by omega)
  omega

theorem main : ∀ x : ℕ, 7 ≤ x →
    (x.totient + (x - 1).totient = (4 * x - 3) / 3 ↔
      x.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = 1 + 2 ^ a * 3 ^ b) := by
  intro x hx
  constructor
  · intro heq
    have heven1 : Even x.totient := Nat.totient_even (by omega)
    have heven2 : Even (x - 1).totient := Nat.totient_even (by omega)
    have hsum_even : Even (x.totient + (x - 1).totient) := heven1.add heven2
    have hrhs_even : ((4 * x - 3) / 3) % 2 = 0 := by
      rw [← heq]
      obtain ⟨k, hk⟩ := hsum_even
      omega
    have hmod6 : x % 6 = 1 := by
      have hrem : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
        omega
      rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
      · -- x ≡ 0 (mod 6)
        have h6 : 6 ∣ x := Nat.dvd_of_mod_eq_zero h0
        have hp1 := totient_le_third_of_dvd_six h6
        have hp2 : (x - 1).totient ≤ x - 2 := by
          have := Nat.totient_lt (x - 1) (by omega)
          omega
        omega
      · exact h1
      · -- x ≡ 2 (mod 6): (4x - 3)/3 is odd
        omega
      · -- x ≡ 3 (mod 6)
        have h3x : 3 ∣ x := by omega
        have h2x1 : 2 ∣ x - 1 := by omega
        have hp1 := totient_le_two_thirds_of_dvd_three h3x
        have hp2 := totient_le_half_of_even h2x1
        omega
      · -- x ≡ 4 (mod 6)
        have h2x : 2 ∣ x := by omega
        have h3x1 : 3 ∣ x - 1 := by omega
        have hp1 := totient_le_half_of_even h2x
        have hp2 := totient_le_two_thirds_of_dvd_three h3x1
        omega
      · -- x ≡ 5 (mod 6): (4x - 3)/3 is odd
        omega
    have h6 : 6 ∣ x - 1 := by omega
    have hphi_x : x.totient ≤ x - 1 := by
      have := Nat.totient_lt x (by omega)
      omega
    have hphi_x1 : 3 * (x - 1).totient ≤ x - 1 := totient_le_third_of_dvd_six h6
    have hphi_x_eq : x.totient = x - 1 := by omega
    have hphi_x1_eq : 3 * (x - 1).totient = x - 1 := by omega
    have hx_prime : x.Prime := (Nat.totient_eq_iff_prime (by omega)).mp hphi_x_eq
    have h2 : 2 ∣ x - 1 := dvd_trans (by decide) h6
    have h3 : 3 ∣ x - 1 := dvd_trans (by decide) h6
    obtain ⟨a, b, m, ha, hb, hm0, _, _, hm_eq, hphi_m⟩ :=
      factor_two_three (by omega : x - 1 ≠ 0) h2 h3
    have hpos_pow : 0 < 2 ^ a * 3 ^ b :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hmul_eq : 2 ^ a * 3 ^ b * m.totient = 2 ^ a * 3 ^ b * m := by
      rw [← hphi_m, hphi_x1_eq, hm_eq]
    have hmt : m.totient = m := Nat.eq_of_mul_eq_mul_left hpos_pow hmul_eq
    have hm1 : m = 1 := totient_eq_self_iff_le_one hm0 hmt
    subst hm1
    simp only [mul_one] at hm_eq
    exact ⟨hx_prime, a, b, ha, hb, by omega⟩
  · rintro ⟨hx_prime, a, b, ha, hb, hx_eq⟩
    have hphi_x : x.totient = x - 1 := Nat.totient_prime hx_prime
    have hx1 : x - 1 = 2 ^ a * 3 ^ b := by omega
    have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
    have hphi_x1 : (x - 1).totient = 2 ^ (a - 1) * (2 * 3 ^ (b - 1)) := by
      rw [hx1, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha,
        Nat.totient_prime_pow Nat.prime_three hb]
      ring
    have h3phi : 3 * (x - 1).totient = x - 1 := by
      have h2pow : 2 * 2 ^ (a - 1) = 2 ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have h3pow : 3 * 3 ^ (b - 1) = 3 ^ b := by
        conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      calc 3 * (x - 1).totient
          = (2 * 2 ^ (a - 1)) * (3 * 3 ^ (b - 1)) := by rw [hphi_x1]; ring
        _ = 2 ^ a * 3 ^ b := by rw [h2pow, h3pow]
        _ = x - 1 := hx1.symm
    omega

end OEISA058383

theorem OMA.solution : type_of% @OMA.S_oeis_a058383.main := OEISA058383.main
