import OMAStatements.S_oeis_a396969

namespace OMA.P_oeis_a396969

open UniqueFactorizationMonoid OMA.S_oeis_a396969

private theorem radical_dvd_self (k : ℕ) : radical k ∣ k :=
  UniqueFactorizationMonoid.radical_dvd_self

private theorem radical_eq_self_of_squarefree {k : ℕ} (hk : Squarefree k) :
    radical k = k := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hrad : IsRadical k := (isRadical_iff_squarefree_of_ne_zero hk0).mpr hk
  exact associated_iff_eq.mp (UniqueFactorizationMonoid.radical_associated hrad hk0)

private theorem prime_dvd_radical_iff {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p ∣ radical k ↔ p ∣ k :=
  UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hk

private theorem not_missing_of_squarefree {k : ℕ} (hsq : Squarefree k) : ¬ Missing k := by
  rintro ⟨hk, r, hrlt, hr_rad, hncop, hall⟩
  rw [radical_eq_self_of_squarefree hsq] at hr_rad
  have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hr_rad hrlt
  subst hr0
  have h1 := hall 1 (by omega)
  simp only [zero_add, mul_one] at h1
  exact h1 (radical_dvd_self k)

private theorem not_missing_one : ¬ Missing 1 := by
  rintro ⟨_, r, hrlt, _, hncop, _⟩
  exact hncop (Nat.coprime_one_right r)

private theorem not_missing_four : ¬ Missing 4 := by
  rintro ⟨_, r, hrlt, hr_rad, _, hall⟩
  have hrad2 : radical 2 = 2 := by
    rw [UniqueFactorizationMonoid.radical_of_prime Nat.prime_two.prime]
    simp
  have hrad4 : radical 4 = 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, UniqueFactorizationMonoid.radical_pow 2 (by norm_num), hrad2]
  rw [hrad4] at hr_rad
  have hrcases : r = 0 ∨ r = 2 := by omega
  rcases hrcases with rfl | rfl
  · have h := hall 1 (by omega)
    simp only [zero_add, mul_one, hrad4] at h
    exact h (by norm_num)
  · have h := hall 0 (by omega)
    simp only [mul_zero, add_zero] at h
    rw [hrad2] at h
    exact h (by norm_num)

private theorem missing_of_powerful {k : ℕ} (hp : Powerful k) (hne1 : k ≠ 1) (hne4 : k ≠ 4) :
    Missing k := by
  obtain ⟨hkpos, hrad2⟩ := hp
  set R : ℕ := radical k
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    rw [hR0, zero_pow (by norm_num), zero_dvd_iff] at hrad2
    omega
  have hR_ge2 : 2 ≤ R := by
    by_contra hlt
    have hR1 : R = 1 := by omega
    obtain ⟨p, hp_prime, hpk⟩ := Nat.exists_prime_and_dvd hne1
    have hpR : p ∣ R := (prime_dvd_radical_iff hp_prime (by omega)).mpr hpk
    rw [hR1] at hpR
    exact hp_prime.not_dvd_one hpR
  obtain ⟨q, hq⟩ := hrad2
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hR_lt_k : R < k := by
    have h1 : R ^ 2 ≤ k := by rw [hq]; exact Nat.le_mul_of_pos_right _ hq_pos
    nlinarith
  refine ⟨hkpos, k - R, by omega, ?_, ?_, ?_⟩
  · change R ∣ k - R
    have hk_eq : k = R * (R * q) := by rw [hq]; ring
    rw [hk_eq]
    refine ⟨R * q - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_one]
  · intro hcop
    obtain ⟨p, hp_prime, hpR⟩ := Nat.exists_prime_and_dvd (by omega : R ≠ 1)
    have hpk : p ∣ k := dvd_trans hpR (radical_dvd_self k)
    have hp_sub : p ∣ k - R := Nat.dvd_sub hpk hpR
    have hp1 : p ∣ 1 := by
      have hg : p ∣ Nat.gcd (k - R) k := Nat.dvd_gcd hp_sub hpk
      rwa [hcop.gcd_eq_one] at hg
    exact hp_prime.not_dvd_one hp1
  · intro t _ hrad_dvd
    set m : ℕ := R * q * (t + 1) - 1
    have hRqt_ge2 : 2 ≤ R * q * (t + 1) := by
      have : 2 ≤ R * q := by nlinarith
      nlinarith
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : R * q * (t + 1) = 2 := by omega
      have hRq_le2 : R * q ≤ 2 := by
        have : R * q ≤ R * q * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hR2 : R = 2 := by nlinarith
      have hq1 : q = 1 := by nlinarith
      have hk4 : k = 4 := by rw [hq, hR2, hq1]; norm_num
      exact hne4 hk4
    have hval : k - R + k * t = R * m := by
      have hk_eq : k = R * (R * q) := by rw [hq]; ring
      dsimp only [m]
      zify [show R ≤ k by omega, show 1 ≤ R * q * (t + 1) by omega]
      rw [hk_eq]
      push_cast
      ring
    obtain ⟨p, hp_prime, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hpm_val : p ∣ k - R + k * t := by
      rw [hval]
      exact dvd_mul_of_dvd_right hpm R
    have hval_ne : k - R + k * t ≠ 0 := by
      rw [hval]; positivity
    have hp_rad : p ∣ radical (k - R + k * t) :=
      (prime_dvd_radical_iff hp_prime hval_ne).mpr hpm_val
    have hpk : p ∣ k := dvd_trans hp_rad hrad_dvd
    have hpR : p ∣ R := (prime_dvd_radical_iff hp_prime (by omega)).mpr hpk
    have hp_prod : p ∣ R * q * (t + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpR q) (t + 1)
    have hp1 : p ∣ 1 := by
      have hsub : R * q * (t + 1) - m = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp_prod hpm
    exact hp_prime.not_dvd_one hp1

private theorem proof :
    {k : ℕ | Missing k} =
      {k : ℕ | Missing k ∧ ¬ Squarefree k ∧ ¬ Powerful k} ∪
      ({k : ℕ | Powerful k} \ {1, 4}) := by
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_diff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hm
    have hnsq : ¬ Squarefree k := fun hsq => not_missing_of_squarefree hsq hm
    by_cases hp : Powerful k
    · right
      refine ⟨hp, ?_⟩
      rintro (rfl | rfl)
      · exact not_missing_one hm
      · exact not_missing_four hm
    · left
      exact ⟨hm, hnsq, hp⟩
  · rintro (⟨hm, _, _⟩ | ⟨hp, hne⟩)
    · exact hm
    · push_neg at hne
      exact missing_of_powerful hp hne.1 hne.2

end OMA.P_oeis_a396969

theorem OMA.solution : type_of% @OMA.S_oeis_a396969.main := OMA.P_oeis_a396969.proof
