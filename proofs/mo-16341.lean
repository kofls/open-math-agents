import OMAStatements.S_mo_16341

/-!
Proof of MathOverflow 16341 (`mo-16341`):
Classify positive integers `(m, n)` with `m^2 - 1 ∣ 3^m + (n! - 2)^m`:
1. `m = 1`: `0 ∣ 3 + n! - 2 = n! + 1`, impossible.
2. `m ≥ 3` odd: `8 ∣ m^2 - 1`, yet `3^m ≡ 3 (mod 8)` and `(n! - 2)^m ≡ -1, 0, 0 (mod 8)` for
   `n = 1`, `n = 2`, `n ≥ 3` respectively, so `3^m + (n! - 2)^m ≡ 2` or `3 (mod 8)`.
3. `m = 2k` even: `m^2 - 1 ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)`. Since `p` divides
   the sum of two squares `(3^k)^2 + ((n! - 2)^k)^2`, we have `p ∣ 3^k` (so `p = 3`) and
   `p ∣ (n! - 2)^k` (so `3 ∣ n! - 2`, forcing `n = 2`).
   Then `m^2 - 1 ∣ 3^m`, so `m - 1` and `m + 1` are powers of `3` differing by `2`, forcing `m = 2`.
-/

namespace MO16341

private lemma exists_prime_mod_four_eq_three :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hmod
    have hN2 : 2 ≤ N := by omega
    by_cases hprime : N.Prime
    · exact ⟨N, hprime, hmod, dvd_refl N⟩
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      have hp_ne : p ≠ N := fun h => hprime (h ▸ hp)
      have hp_lt : p < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpN) hp_ne
      obtain ⟨q, rfl⟩ := hpN
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp at hmod
        · exact hq
      have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
      have hp_odd : p % 2 = 1 := by
        by_contra h
        have h2 : p % 2 = 0 := by omega
        have : (p * q) % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
        omega
      by_cases hp3 : p % 4 = 3
      · exact ⟨p, hp, hp3, dvd_mul_right p q⟩
      · have hp1 : p % 4 = 1 := by omega
        have hq3 : q % 4 = 3 := by
          have : (p * q) % 4 = ((p % 4) * (q % 4)) % 4 := Nat.mul_mod p q 4
          rw [hp1, one_mul, Nat.mod_mod] at this
          omega
        obtain ⟨r, hr, hr3, hrq⟩ := ih q hq_lt hq3
        exact ⟨r, hr, hr3, dvd_mul_of_dvd_right hrq p⟩

private lemma prime_mod_four_dvd_sq_add_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    have h1 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    simpa using h1
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hb
    let t : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have ht2 : t ^ 2 = -1 := by
      dsimp only [t]
      rw [mul_pow, inv_pow]
      have ha2 : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hz
      rw [ha2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb)]
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at ht2
      exact one_ne_zero (neg_eq_zero.mp ht2.symm)
    let tu : (ZMod p)ˣ := Units.mk0 t ht0
    have htu2 : tu ^ 2 = (-1 : (ZMod p)ˣ) := by
      apply Units.ext; simpa [tu] using ht2
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [Fintype.card_units, ZMod.card]
    have hodd : Odd ((p - 1) / 2) := by
      rw [Nat.odd_iff]; omega
    have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hpow1 : tu ^ (Fintype.card (ZMod p)ˣ) = 1 := pow_card_eq_one
    rw [hcard, ← hmul, pow_mul, htu2, hodd.neg_one_pow] at hpow1
    have hneg1 : (-1 : ZMod p) = 1 := congrArg Units.val hpow1
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -hneg1
      simpa [one_add_one_eq_two] using this
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have ha0 : (a : ZMod p) = 0 := by
    rw [hb0, zero_pow (by decide), add_zero] at hz
    exact eq_zero_of_pow_eq_zero hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩

private lemma three_pow_odd_mod_eight (k : ℕ) : (3 : ℤ) ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => decide
  | succ j ih =>
    have h : (3 : ℤ) ^ (2 * (j + 1) + 1) = 9 * (3 : ℤ) ^ (2 * j + 1) := by ring
    omega

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    (((m : ℤ) ^ 2 - 1 ∣ (3 : ℤ) ^ m + ((n.factorial : ℤ) - 2) ^ m) ↔ (m = 2 ∧ n = 2)) := by
  intro m n hm hn
  constructor
  · intro hdvd
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, one_pow, sub_self, zero_dvd_iff, pow_one] at hdvd
      have hfac : (1 : ℤ) ≤ (n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos n
      omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- m = k + k is even
      have hk1 : 1 ≤ k := by omega
      have hm2_mod : ((k + k) ^ 2 - 1) % 4 = 3 := by
        have h1 : 1 ≤ (k + k) ^ 2 := by nlinarith
        have h2 : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      obtain ⟨p, hp, hp3, hp_dvd⟩ := exists_prime_mod_four_eq_three ((k + k) ^ 2 - 1) hm2_mod
      have hp_dvd_z : (p : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ 2 - 1 := by
        have hge : 1 ≤ (k + k) ^ 2 := by nlinarith
        have hcast : (((k + k) ^ 2 - 1 : ℕ) : ℤ) = ((k + k : ℕ) : ℤ) ^ 2 - 1 := by
          rw [Nat.cast_sub hge]; push_cast; rfl
        rw [← hcast]
        exact_mod_cast hp_dvd
      have hsum_sq : (p : ℤ) ∣ ((3 : ℤ) ^ k) ^ 2 + (((n.factorial : ℤ) - 2) ^ k) ^ 2 := by
        have hrew : ((3 : ℤ) ^ k) ^ 2 + (((n.factorial : ℤ) - 2) ^ k) ^ 2 =
            (3 : ℤ) ^ (k + k) + ((n.factorial : ℤ) - 2) ^ (k + k) := by
          rw [← pow_mul, ← pow_mul, mul_two]
        rw [hrew]
        exact dvd_trans hp_dvd_z hdvd
      obtain ⟨hp_3k, hp_nk⟩ := prime_mod_four_dvd_sq_add_sq hp hp3 hsum_sq
      have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_3 : (p : ℤ) ∣ 3 := hp_prime_z.dvd_of_dvd_pow hp_3k
      have hp_eq3 : p = 3 := by
        have hp_nat : p ∣ 3 := by exact_mod_cast hp_3
        have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp_nat
        rcases this with h1 | h3
        · exact absurd h1 hp.ne_one
        · exact h3
      subst hp_eq3
      have h3_n : (3 : ℤ) ∣ (n.factorial : ℤ) - 2 := hp_prime_z.dvd_of_dvd_pow hp_nk
      have hn2 : n = 2 := by
        by_cases hn1 : n = 1
        · subst hn1; norm_num at h3_n
        · by_cases hn3 : 3 ≤ n
          · have h3f : 3 ∣ n.factorial := Nat.dvd_factorial (by decide) hn3
            have h3fz : (3 : ℤ) ∣ (n.factorial : ℤ) := by exact_mod_cast h3f
            have h32 : (3 : ℤ) ∣ 2 := by
              have := dvd_sub h3fz h3_n
              simpa using this
            omega
          · omega
      subst hn2
      have hpow3 : (k + k) ^ 2 - 1 ∣ 3 ^ (k + k) := by
        have hge : 1 ≤ (k + k) ^ 2 := by nlinarith
        have hcast : (((k + k) ^ 2 - 1 : ℕ) : ℤ) = ((k + k : ℕ) : ℤ) ^ 2 - 1 := by
          rw [Nat.cast_sub hge]; push_cast; rfl
        simp only [Nat.factorial_two, Nat.cast_ofNat, sub_self, zero_pow (by omega : k + k ≠ 0),
          add_zero] at hdvd
        rw [← hcast] at hdvd
        exact_mod_cast hdvd
      have hfac_m : (k + k - 1) * (k + k + 1) = (k + k) ^ 2 - 1 := by
        zify [show 1 ≤ k + k by omega, show 1 ≤ (k + k) ^ 2 by nlinarith]
        ring
      have hd1 : k + k - 1 ∣ 3 ^ (k + k) := dvd_trans (hfac_m ▸ dvd_mul_right _ _) hpow3
      have hd2 : k + k + 1 ∣ 3 ^ (k + k) := dvd_trans (hfac_m ▸ dvd_mul_left _ _) hpow3
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd1
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd2
      have hdiff : 3 ^ b = 3 ^ a + 2 := by omega
      have ha0 : a = 0 := by
        by_contra ha_ne
        have h3a : 3 ∣ 3 ^ a := dvd_pow_self 3 ha_ne
        have hb_ne : b ≠ 0 := by
          intro hb0; subst hb0; simp only [pow_zero] at hdiff; omega
        have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb_ne
        have h32 : 3 ∣ 2 := by
          have := (Nat.dvd_add_right h3a).mp (hdiff ▸ h3b)
          exact this
        omega
      subst ha0
      simp only [pow_zero] at ha
      exact ⟨by omega, rfl⟩
    · -- m = 2*k + 1 is odd, k ≥ 1
      have hk1 : 1 ≤ k := by omega
      have h8m : (8 : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) ^ 2 - 1 := by
        refine ⟨(k : ℤ) * (k + 1) / 2, ?_⟩
        have hev : Even ((k : ℤ) * (k + 1)) := by
          rcases Int.even_or_odd (k : ℤ) with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ⟨j * (k + 1), by rw [hj]; ring⟩
          · exact ⟨(k : ℤ) * (j + 1), by rw [hj]; ring⟩
        obtain ⟨t, ht⟩ := hev
        have hdiv : (k : ℤ) * (k + 1) / 2 = t := by omega
        rw [hdiv]
        push_cast
        linarith
      have h8sum : (8 : ℤ) ∣ (3 : ℤ) ^ (2 * k + 1) + ((n.factorial : ℤ) - 2) ^ (2 * k + 1) :=
        dvd_trans h8m hdvd
      have h3mod : (3 : ℤ) ^ (2 * k + 1) % 8 = 3 := three_pow_odd_mod_eight k
      by_cases hn1 : n = 1
      · subst hn1
        have hneg : ((-1 : ℤ) ^ (2 * k + 1)) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
        simp only [Nat.factorial_one, Nat.cast_one] at h8sum
        have : ((1 : ℤ) - 2) ^ (2 * k + 1) = -1 := by
          rw [show (1 : ℤ) - 2 = -1 by norm_num]; exact hneg
        rw [this] at h8sum
        omega
      · by_cases hn2 : n = 2
        · subst hn2
          simp only [Nat.factorial_two, Nat.cast_ofNat, sub_self,
            zero_pow (by omega : 2 * k + 1 ≠ 0), add_zero] at h8sum
          omega
        · have hn3 : 3 ≤ n := by omega
          have h2f : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
          have h2sub : (2 : ℤ) ∣ (n.factorial : ℤ) - 2 := by
            obtain ⟨q, hq⟩ := h2f
            refine ⟨(q : ℤ) - 1, ?_⟩
            have : (n.factorial : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hq
            omega
          have h8pow : (8 : ℤ) ∣ ((n.factorial : ℤ) - 2) ^ (2 * k + 1) := by
            have h1 : (2 : ℤ) ^ (2 * k + 1) ∣ ((n.factorial : ℤ) - 2) ^ (2 * k + 1) :=
              pow_dvd_pow_of_dvd h2sub _
            have h2 : (8 : ℤ) ∣ (2 : ℤ) ^ (2 * k + 1) := by
              rw [show (8 : ℤ) = 2 ^ 3 by norm_num]
              exact pow_dvd_pow (2 : ℤ) (by omega)
            exact dvd_trans h2 h1
          have h83 : (8 : ℤ) ∣ (3 : ℤ) ^ (2 * k + 1) := (dvd_add_left h8pow).mp h8sum
          omega
  · rintro ⟨rfl, rfl⟩
    norm_num

end MO16341

theorem OMA.solution : type_of% @OMA.S_mo_16341.main := MO16341.main
