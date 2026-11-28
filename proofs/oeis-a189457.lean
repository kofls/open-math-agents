import OMAStatements.S_oeis_a189457

namespace OMA.P_oeis_a189457

open OMA.S_oeis_a189457

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private theorem nat_mul_sqrt2_ne_nat (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.sqrt 2 ≠ (k : ℝ) := by
  intro h
  have hsq : ((n : ℝ) * Real.sqrt 2) ^ 2 = (k : ℝ) ^ 2 := by rw [h]
  rw [mul_pow, sqrt2_sq] at hsq
  have hnat : 2 * n ^ 2 = k ^ 2 := by
    have : ((2 * n ^ 2 : ℕ) : ℝ) = ((k ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hr : Real.sqrt 2 = ((k : ℚ) / (n : ℚ) : ℚ) := by
    have hnR : (n : ℝ) ≠ 0 := by positivity
    push_cast
    exact (eq_div_iff hnR).mpr (by linarith)
  exact hirr ⟨(k : ℚ) / (n : ℚ), hr.symm⟩

private theorem floor_two_div_one_add_sqrt2 (n : ℕ) :
    ⌊(n : ℝ) * 2 / (1 + Real.sqrt 2)⌋₊ + 2 * n = ⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ := by
  have hpos : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_pos]
  have heq : (n : ℝ) * 2 / (1 + Real.sqrt 2) + (2 * n : ℕ) = 2 * (n : ℝ) * Real.sqrt 2 := by
    have h1 : (n : ℝ) * 2 / (1 + Real.sqrt 2) = 2 * (n : ℝ) * (Real.sqrt 2 - 1) := by
      rw [div_eq_iff hpos.ne']
      nlinarith [sqrt2_sq]
    rw [h1]
    push_cast
    ring
  rw [← heq]
  exact (Nat.floor_add_natCast (by positivity) (2 * n)).symm

private theorem floor_sqrt2_div_one_add_sqrt2 (n : ℕ) (hn : 1 ≤ n) :
    ⌊(n : ℝ) * Real.sqrt 2 / (1 + Real.sqrt 2)⌋₊ + ⌊(n : ℝ) * Real.sqrt 2⌋₊ + 1 = 2 * n := by
  have hpos : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_pos]
  have heq : (n : ℝ) * Real.sqrt 2 / (1 + Real.sqrt 2) = 2 * (n : ℝ) - (n : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff hpos.ne']
    nlinarith [sqrt2_sq]
  rw [heq]
  set x : ℝ := (n : ℝ) * Real.sqrt 2
  set k : ℕ := ⌊x⌋₊
  have hx_nonneg : 0 ≤ x := by positivity
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hne : x ≠ (k : ℝ) := nat_mul_sqrt2_ne_nat n k hn
  have hk_lt : (k : ℝ) < x := lt_of_le_of_ne hk_le hne.symm
  have hx_lt_2n : x < 2 * (n : ℝ) := by
    have hsqrt_lt2 : Real.sqrt 2 < 2 := by nlinarith [sqrt2_sq, sqrt2_pos]
    have hn_pos : (0 : ℝ) < n := by positivity
    nlinarith
  have hk_lt_2n : k < 2 * n := by
    have : (k : ℝ) < (2 * n : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hfl : ⌊2 * (n : ℝ) - x⌋₊ = 2 * n - 1 - k := by
    rw [Nat.floor_eq_iff (by linarith)]
    have hsub1 : ((2 * n - 1 - k : ℕ) : ℝ) = 2 * (n : ℝ) - 1 - (k : ℝ) := by
      have : k + 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hsub1]
    constructor <;> linarith
  rw [hfl]
  omega

private theorem floor_two_mul_sub_floor (x : ℝ) (hx : 0 ≤ x) :
    ⌊2 * x⌋₊ = ⌊x⌋₊ + (⌊2 * x⌋₊ + 1) / 2 := by
  set k : ℕ := ⌊x⌋₊
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have h2k_le : 2 * k ≤ ⌊2 * x⌋₊ := by
    rw [Nat.le_floor_iff (by linarith)]
    push_cast; linarith
  have hlt_2k2 : ⌊2 * x⌋₊ < 2 * k + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast; linarith
  omega

private theorem tri_lt_sq_iff (n i : ℕ) (hn : 1 ≤ n) :
    i * (i + 1) / 2 < n ^ 2 ↔ i ≤ (⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ - 1) / 2 := by
  have heven : 2 ∣ i * (i + 1) := Nat.even_mul_succ_self i |>.two_dvd
  have hdiv : i * (i + 1) / 2 < n ^ 2 ↔ i * (i + 1) < 2 * n ^ 2 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm]
    omega
  rw [hdiv]
  have hsq_iff : i * (i + 1) < 2 * n ^ 2 ↔ (2 * i + 1) ^ 2 < 8 * n ^ 2 := by
    have h4 : (2 * i + 1) ^ 2 = 4 * (i * (i + 1)) + 1 := by ring
    constructor
    · intro h; omega
    · intro h; omega
  rw [hsq_iff]
  have hreal_iff : (2 * i + 1) ^ 2 < 8 * n ^ 2 ↔ ((2 * i + 1 : ℕ) : ℝ) < 2 * (n : ℝ) * Real.sqrt 2 := by
    have hnonneg : 0 ≤ 2 * (n : ℝ) * Real.sqrt 2 := by positivity
    have hsqR : (2 * (n : ℝ) * Real.sqrt 2) ^ 2 = ((8 * n ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith [sqrt2_sq]
    constructor
    · intro h
      have hR : ((2 * i + 1 : ℕ) : ℝ) ^ 2 < (2 * (n : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [hsqR]
        have h' : (((2 * i + 1) ^ 2 : ℕ) : ℝ) < ((8 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
        simpa [Nat.cast_pow] using h'
      nlinarith
    · intro h
      have hR : ((2 * i + 1 : ℕ) : ℝ) ^ 2 < (2 * (n : ℝ) * Real.sqrt 2) ^ 2 := by nlinarith
      rw [hsqR] at hR
      have hR' : (((2 * i + 1) ^ 2 : ℕ) : ℝ) < ((8 * n ^ 2 : ℕ) : ℝ) := by
        simpa [Nat.cast_pow] using hR
      exact_mod_cast hR'
  rw [hreal_iff]
  have hne : 2 * (n : ℝ) * Real.sqrt 2 ≠ ((2 * i + 1 : ℕ) : ℝ) := by
    have := nat_mul_sqrt2_ne_nat (2 * n) (2 * i + 1) (by omega)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  have hle_iff : ((2 * i + 1 : ℕ) : ℝ) < 2 * (n : ℝ) * Real.sqrt 2 ↔
      2 * i + 1 ≤ ⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    constructor
    · exact le_of_lt
    · intro hle
      exact lt_of_le_of_ne hle hne.symm
  rw [hle_iff]
  have hfl_ge2 : 2 ≤ ⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt2_sq, sqrt2_pos]
    push_cast; nlinarith
  omega

private theorem proof : ∀ n : ℕ, 1 ≤ n → c n = A186222 n := by
  intro n hn
  unfold c A186222
  have hfl1 := floor_two_div_one_add_sqrt2 n
  have hfl2 := floor_sqrt2_div_one_add_sqrt2 n hn
  have hfl3 := floor_two_mul_sub_floor ((n : ℝ) * Real.sqrt 2) (by positivity)
  have h2eq : 2 * ((n : ℝ) * Real.sqrt 2) = 2 * (n : ℝ) * Real.sqrt 2 := by ring
  rw [h2eq] at hfl3
  have hfl_ge2 : 2 ≤ ⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt2_sq, sqrt2_pos]
    push_cast; nlinarith
  have hset : {i : ℕ | 1 ≤ i ∧ i * (i + 1) / 2 < n ^ 2} =
      (Finset.Icc 1 ((⌊2 * (n : ℝ) * Real.sqrt 2⌋₊ - 1) / 2) : Set ℕ) := by
    ext i
    simp [Finset.mem_Icc, tri_lt_sq_iff n i hn]
  rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
  omega

end OMA.P_oeis_a189457

theorem OMA.solution : type_of% @OMA.S_oeis_a189457.main := OMA.P_oeis_a189457.proof
