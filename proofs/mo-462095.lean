import OMAStatements.S_mo_462095

namespace OMA.S_mo_462095.Proof

private lemma diff_step (l : ℕ) (a : ℕ → ℕ)
    (hrec : ∀ i, i + 2 < 2 * l → a i + a (i + 2) = 2 * a (i + 1) + 2) :
    ∀ k, k + 1 < 2 * l →
      ((a (k + 1) : ℝ) - (a k : ℝ)) = ((a 1 : ℝ) - (a 0 : ℝ)) + 2 * (k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    ring
  | succ k ih =>
    intro hk
    have hk' : k + 1 < 2 * l := by omega
    have hr := hrec k (by omega)
    have hrR : (a k : ℝ) + (a (k + 2) : ℝ) = 2 * (a (k + 1) : ℝ) + 2 := by exact_mod_cast hr
    have ihk := ih hk'
    push_cast
    linarith

private lemma shift_diff (l : ℕ) (a : ℕ → ℕ)
    (hrec : ∀ i, i + 2 < 2 * l → a i + a (i + 2) = 2 * a (i + 1) + 2) :
    ∀ i, i + 1 < l →
      ((a (i + 1 + l) : ℝ) - (a (i + 1) : ℝ)) - ((a (i + l) : ℝ) - (a i : ℝ)) = 2 * (l : ℝ) := by
  intro i hi
  have h1 := diff_step l a hrec (i + l) (by omega)
  have h2 := diff_step l a hrec i (by omega)
  have hidx : i + l + 1 = i + 1 + l := by omega
  rw [hidx] at h1
  push_cast at h1
  linarith

private noncomputable def col (n : ℕ) : Fin 100 :=
  ⟨⌊(100 : ℝ) * Int.fract ((n : ℝ) * Real.sqrt 2)⌋₊, by
    have hlt : Int.fract ((n : ℝ) * Real.sqrt 2) < 1 := Int.fract_lt_one _
    have h100 : (100 : ℝ) * Int.fract ((n : ℝ) * Real.sqrt 2) < (100 : ℕ) := by
      push_cast
      linarith
    exact Nat.floor_lt' (by norm_num) |>.mpr h100⟩

private lemma fract_diff_of_col_eq {x y : ℕ} (h : col x = col y) :
    ∃ m : ℤ, |((y : ℝ) - (x : ℝ)) * Real.sqrt 2 - (m : ℝ)| < 1 / 100 := by
  have hval : ⌊(100 : ℝ) * Int.fract ((x : ℝ) * Real.sqrt 2)⌋₊ =
      ⌊(100 : ℝ) * Int.fract ((y : ℝ) * Real.sqrt 2)⌋₊ := congrArg Fin.val h
  set k := ⌊(100 : ℝ) * Int.fract ((x : ℝ) * Real.sqrt 2)⌋₊
  have hx0 : 0 ≤ (100 : ℝ) * Int.fract ((x : ℝ) * Real.sqrt 2) :=
    mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hy0 : 0 ≤ (100 : ℝ) * Int.fract ((y : ℝ) * Real.sqrt 2) :=
    mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hx_lo : (k : ℝ) ≤ (100 : ℝ) * Int.fract ((x : ℝ) * Real.sqrt 2) := Nat.floor_le hx0
  have hx_hi : (100 : ℝ) * Int.fract ((x : ℝ) * Real.sqrt 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy_lo : (k : ℝ) ≤ (100 : ℝ) * Int.fract ((y : ℝ) * Real.sqrt 2) := by
    rw [hval]; exact Nat.floor_le hy0
  have hy_hi : (100 : ℝ) * Int.fract ((y : ℝ) * Real.sqrt 2) < (k : ℝ) + 1 := by
    rw [hval]; exact Nat.lt_floor_add_one _
  refine ⟨⌊(y : ℝ) * Real.sqrt 2⌋ - ⌊(x : ℝ) * Real.sqrt 2⌋, ?_⟩
  have heq : ((y : ℝ) - (x : ℝ)) * Real.sqrt 2 -
      ((⌊(y : ℝ) * Real.sqrt 2⌋ - ⌊(x : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) =
      Int.fract ((y : ℝ) * Real.sqrt 2) - Int.fract ((x : ℝ) * Real.sqrt 2) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [heq, abs_lt]
  constructor <;> linarith

private lemma main_proof : ¬ ∀ k : ℕ, ∀ c : ℕ → Fin k, ∃ l : ℕ, 2 ≤ l ∧ ∃ a : ℕ → ℕ,
    (∀ i, i + 2 < 2 * l → a i + a (i + 2) = 2 * a (i + 1) + 2) ∧
    ∀ i < l, c (a i) = c (a (i + l)) := by
  intro hall
  rcases hall 100 col with ⟨l, hl, a, hrec, hcol⟩
  have hex : ∀ i : ℕ, ∃ m : ℤ, i < l →
      |((a (i + l) : ℝ) - (a i : ℝ)) * Real.sqrt 2 - (m : ℝ)| < 1 / 100 := by
    intro i
    by_cases hi : i < l
    · rcases fract_diff_of_col_eq (hcol i hi) with ⟨m, hm⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose m hm using hex
  set q : ℤ := m 1 - m 0
  have hstep_m : ∀ i, i + 1 < l → m (i + 1) - m i = q := by
    intro i hi
    have hδ1 := hm (i + 1) (by omega)
    have hδ0 := hm i (by omega)
    have hδ_0 := hm 0 (by omega)
    have hδ_1 := hm 1 (by omega)
    have hsh_i := shift_diff l a hrec i hi
    have hsh_0 := shift_diff l a hrec 0 (by omega)
    have hdiff_i : |2 * (l : ℝ) * Real.sqrt 2 - ((m (i + 1) - m i : ℤ) : ℝ)| < 1 / 50 := by
      have heq : 2 * (l : ℝ) * Real.sqrt 2 - ((m (i + 1) - m i : ℤ) : ℝ) =
          (((a (i + 1 + l) : ℝ) - (a (i + 1) : ℝ)) * Real.sqrt 2 - (m (i + 1) : ℝ)) -
          (((a (i + l) : ℝ) - (a i : ℝ)) * Real.sqrt 2 - (m i : ℝ)) := by
        push_cast
        have := congrArg (· * Real.sqrt 2) hsh_i
        linarith
      rw [heq]
      rw [abs_lt] at hδ1 hδ0 ⊢
      constructor <;> linarith
    have hdiff_0 : |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| < 1 / 50 := by
      have heq : 2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ) =
          (((a (0 + 1 + l) : ℝ) - (a (0 + 1) : ℝ)) * Real.sqrt 2 - (m 1 : ℝ)) -
          (((a (0 + l) : ℝ) - (a 0 : ℝ)) * Real.sqrt 2 - (m 0 : ℝ)) := by
        simp only [q, zero_add]
        push_cast
        have := congrArg (· * Real.sqrt 2) hsh_0
        simp only [zero_add] at this
        linarith
      rw [heq]
      rw [abs_lt] at hδ_1 hδ_0 ⊢
      constructor <;> linarith
    have hq_close : |((m (i + 1) - m i - q : ℤ) : ℝ)| < 1 := by
      push_cast at hdiff_i ⊢
      rw [abs_lt] at hdiff_i hdiff_0 ⊢
      constructor <;> linarith
    have hzero : m (i + 1) - m i - q = 0 := by
      by_contra hne
      have hge : (1 : ℝ) ≤ |((m (i + 1) - m i - q : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    omega
  have hm_lin : ∀ i, i < l → (m i : ℝ) = (m 0 : ℝ) + (i : ℝ) * (q : ℝ) := by
    intro i
    induction i with
    | zero => intro _; ring
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep_m i hi
      have h2R : (m (i + 1) : ℝ) - (m i : ℝ) = (q : ℝ) := by exact_mod_cast h2
      push_cast
      linarith
  have ha_lin : ∀ i, i < l →
      ((a (i + l) : ℝ) - (a i : ℝ)) = ((a l : ℝ) - (a 0 : ℝ)) + 2 * (l : ℝ) * (i : ℝ) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := shift_diff l a hrec i hi
      push_cast
      linarith
  have hδ_last := hm (l - 1) (by omega)
  have hδ_zero := hm 0 (by omega)
  have hm_last := hm_lin (l - 1) (by omega)
  have ha_last := ha_lin (l - 1) (by omega)
  have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hl_sub] at hm_last ha_last
  have hprod_bound : ((l : ℝ) - 1) * |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| < 1 / 50 := by
    have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have heq : ((l : ℝ) - 1) * (2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)) =
        (((a (l - 1 + l) : ℝ) - (a (l - 1) : ℝ)) * Real.sqrt 2 - (m (l - 1) : ℝ)) -
        (((a (0 + l) : ℝ) - (a 0 : ℝ)) * Real.sqrt 2 - (m 0 : ℝ)) := by
      simp only [zero_add]
      rw [ha_last, hm_last]
      ring
    have habs : |((l : ℝ) - 1) * (2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ))| < 1 / 50 := by
      rw [heq]
      rw [abs_lt] at hδ_last hδ_zero ⊢
      constructor <;> linarith
    rwa [abs_mul, abs_of_pos hl1_pos] at habs
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hdiff_lt : |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| < 1 / (25 * (l : ℝ)) := by
    have h1 : (l : ℝ) / 2 ≤ (l : ℝ) - 1 := by linarith
    have h2 : (l : ℝ) / 2 * |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| ≤
        ((l : ℝ) - 1) * |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 : (l : ℝ) / 2 * |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| < 1 / 50 := lt_of_le_of_lt h2 hprod_bound
    have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hsum_lt : |2 * (l : ℝ) * Real.sqrt 2 + (q : ℝ)| < 7 * (l : ℝ) := by
    have hq_diff : |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| < 1 := by
      have : 1 / (25 * (l : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    rw [abs_lt] at hq_diff ⊢
    constructor <;> nlinarith
  have hsq_lt : |8 * (l : ℝ) ^ 2 - (q : ℝ) ^ 2| < 1 := by
    have hfact : 8 * (l : ℝ) ^ 2 - (q : ℝ) ^ 2 =
        (2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)) * (2 * (l : ℝ) * Real.sqrt 2 + (q : ℝ)) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hfact, abs_mul]
    have hmul : |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| * |2 * (l : ℝ) * Real.sqrt 2 + (q : ℝ)| <
        (1 / (25 * (l : ℝ))) * (7 * (l : ℝ)) := by
      have h1_nonneg : 0 ≤ |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| := abs_nonneg _
      have h2_pos : 0 < 7 * (l : ℝ) := by positivity
      calc |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| * |2 * (l : ℝ) * Real.sqrt 2 + (q : ℝ)|
          ≤ |2 * (l : ℝ) * Real.sqrt 2 - (q : ℝ)| * (7 * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_lt.le h1_nonneg
        _ < (1 / (25 * (l : ℝ))) * (7 * (l : ℝ)) :=
            mul_lt_mul_of_pos_right hdiff_lt h2_pos
    have hsimp : (1 / (25 * (l : ℝ))) * (7 * (l : ℝ)) = 7 / 25 := by
      have hl_ne : (l : ℝ) ≠ 0 := by linarith
      field_simp [hl_ne]
    linarith
  have hint_eq : (8 : ℤ) * (l : ℤ) ^ 2 - q ^ 2 = 0 := by
    by_contra hne
    have hge : (1 : ℝ) ≤ |(((8 : ℤ) * (l : ℤ) ^ 2 - q ^ 2 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    push_cast at hge
    linarith
  have hsq_eq : (q : ℝ) ^ 2 = (2 * (l : ℝ) * Real.sqrt 2) ^ 2 := by
    have hR : (8 : ℝ) * (l : ℝ) ^ 2 - (q : ℝ) ^ 2 = 0 := by exact_mod_cast hint_eq
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hrat : Real.sqrt 2 = (q : ℝ) / (2 * (l : ℝ)) ∨ Real.sqrt 2 = -(q : ℝ) / (2 * (l : ℝ)) := by
    have h0 : ((q : ℝ) - 2 * (l : ℝ) * Real.sqrt 2) * ((q : ℝ) + 2 * (l : ℝ) * Real.sqrt 2) = 0 := by
      linarith
    have hl_ne : (2 * (l : ℝ)) ≠ 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; field_simp [hl_ne]; linarith
    · right; field_simp [hl_ne]; linarith
  rcases hrat with h1 | h2
  · have hq_rat : (((q : ℚ) / (2 * (l : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast; exact h1.symm
    exact irrational_sqrt_two ⟨(q : ℚ) / (2 * (l : ℚ)), hq_rat⟩
  · have hq_rat : (((-q : ℚ) / (2 * (l : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast; exact h2.symm
    exact irrational_sqrt_two ⟨(-q : ℚ) / (2 * (l : ℚ)), hq_rat⟩

end OMA.S_mo_462095.Proof

theorem OMA.solution : type_of% @OMA.S_mo_462095.main :=
  OMA.S_mo_462095.Proof.main_proof
