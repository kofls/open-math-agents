import OMAStatements.S_mo_490919

open OMA.S_mo_490919

namespace Mo490919Proof

private lemma norm_addChar_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) (x : G) : ‖ψ x‖ = 1 := by
  have hpow : (ψ x) ^ Fintype.card G = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖ψ x‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨x⟩
  have hle : ‖ψ x‖ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have : 1 < ‖ψ x‖ ^ Fintype.card G := one_lt_pow₀ hgt hpos.ne'
    linarith
  have hge : 1 ≤ ‖ψ x‖ := by
    by_contra hlt
    push_neg at hlt
    have : ‖ψ x‖ ^ Fintype.card G < 1 := pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
    linarith
  linarith

private lemma entropy_ge_neg_log_bound {ι : Type*} [Fintype ι] (p : ι → ℝ) (M : ℝ)
    (hM : 0 < M) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hpM : ∀ i, p i ≤ M) :
    -Real.log M ≤ entropy p := by
  have hsum : ∑ i, -(p i * Real.log M) ≤ ∑ i, Real.negMulLog (p i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases eq_or_lt_of_le (hp0 i) with hi | hi
    · rw [← hi]; simp [Real.negMulLog]
    · rw [Real.negMulLog]
      have hlog : Real.log (p i) ≤ Real.log M := Real.log_le_log hi (hpM i)
      have hmul : p i * Real.log (p i) ≤ p i * Real.log M :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hi)
      linarith
  calc -Real.log M
      = -((∑ i, p i) * Real.log M) := by rw [hp1, one_mul]
    _ = ∑ i, -(p i * Real.log M) := by rw [Finset.sum_mul, Finset.sum_neg_distrib]
    _ ≤ ∑ i, Real.negMulLog (p i) := hsum
    _ = entropy p := rfl

lemma solve (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) :
    Real.log (Fintype.card G) ≤
      entropy μ +
        entropy (fun ψ : AddChar G ℂ =>
          ‖fourierHat μ ψ‖ / ∑ χ : AddChar G ℂ, ‖fourierHat μ χ‖) := by
  classical
  have hGne : (Finset.univ : Finset G).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hμ1
    norm_num at hμ1
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ μ hGne
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hGne
  have hμx₀_pos : 0 < μ x₀ := by
    by_contra hle
    push_neg at hle
    have hsum_le : ∑ x : G, μ x ≤ 0 :=
      Finset.sum_nonpos fun x _ => le_trans (hx₀_max x (Finset.mem_univ x)) hle
    linarith
  have hHμ : -Real.log (μ x₀) ≤ entropy μ :=
    entropy_ge_neg_log_bound μ (μ x₀) hμx₀_pos hμ0 hμ1 (fun x => hx₀_max x (Finset.mem_univ x))
  set S : ℝ := ∑ χ : AddChar G ℂ, ‖fourierHat μ χ‖ with hS_def
  have hhat0 : fourierHat μ 0 = 1 := by
    simp only [fourierHat, AddChar.zero_apply, mul_one]
    exact_mod_cast hμ1
  have hS_ge_one : 1 ≤ S := by
    have hmem : (0 : AddChar G ℂ) ∈ (Finset.univ : Finset (AddChar G ℂ)) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun χ : AddChar G ℂ => ‖fourierHat μ χ‖)
      (fun χ _ => norm_nonneg _) hmem
    rw [hhat0, norm_one] at hle
    exact hle
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge_one
  have hhat_le_one : ∀ ψ : AddChar G ℂ, ‖fourierHat μ ψ‖ ≤ 1 := by
    intro ψ
    calc ‖fourierHat μ ψ‖
        = ‖∑ x : G, (μ x : ℂ) * ψ x‖ := rfl
      _ ≤ ∑ x : G, ‖(μ x : ℂ) * ψ x‖ := norm_sum_le _ _
      _ = ∑ x : G, μ x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 x), norm_addChar_apply, mul_one]
      _ = 1 := hμ1
  have hHq : Real.log S ≤ entropy (fun ψ : AddChar G ℂ => ‖fourierHat μ ψ‖ / S) := by
    have h1 := entropy_ge_neg_log_bound
      (fun ψ : AddChar G ℂ => ‖fourierHat μ ψ‖ / S) (1 / S) (div_pos zero_lt_one hS_pos)
      (fun ψ => div_nonneg (norm_nonneg _) (le_of_lt hS_pos))
      (by rw [← Finset.sum_div, ← hS_def, div_self hS_pos.ne'])
      (fun ψ => div_le_div_of_nonneg_right (hhat_le_one ψ) (le_of_lt hS_pos))
    simpa [Real.log_div, hS_pos.ne'] using h1
  have hinv : ∑ ψ : AddChar G ℂ, fourierHat μ ψ * ψ (-x₀) =
      (((Fintype.card G : ℝ) * μ x₀ : ℝ) : ℂ) := by
    simp only [fourierHat, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ x : G, ∑ ψ : AddChar G ℂ, (μ x : ℂ) * ψ x * ψ (-x₀) =
        if x = x₀ then (((Fintype.card G : ℝ) * μ x₀ : ℝ) : ℂ) else 0 := by
      intro x
      calc ∑ ψ : AddChar G ℂ, (μ x : ℂ) * ψ x * ψ (-x₀)
          = (μ x : ℂ) * ∑ ψ : AddChar G ℂ, ψ (x + -x₀) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [mul_assoc, ← AddChar.map_add_eq_mul]
        _ = (μ x : ℂ) * (if x + -x₀ = 0 then (Fintype.card G : ℂ) else 0) := by
            rw [AddChar.sum_apply_eq_ite]
        _ = if x = x₀ then (((Fintype.card G : ℝ) * μ x₀ : ℝ) : ℂ) else 0 := by
            by_cases hx : x = x₀
            · subst hx; simp [mul_comm]
            · have hne : x + -x₀ ≠ 0 := by
                intro h
                apply hx
                exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
              simp [hx, hne]
    simp [hterm]
  have hcard_mul_le : (Fintype.card G : ℝ) * μ x₀ ≤ S := by
    have hnn : 0 ≤ (Fintype.card G : ℝ) * μ x₀ := mul_nonneg (le_of_lt hcard_pos) (le_of_lt hμx₀_pos)
    calc (Fintype.card G : ℝ) * μ x₀
        = ‖(((Fintype.card G : ℝ) * μ x₀ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ ψ : AddChar G ℂ, fourierHat μ ψ * ψ (-x₀)‖ := by rw [← hinv]
      _ ≤ ∑ ψ : AddChar G ℂ, ‖fourierHat μ ψ * ψ (-x₀)‖ := norm_sum_le _ _
      _ = S := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [norm_mul, norm_addChar_apply, mul_one]
  have hlog_ineq : Real.log (Fintype.card G) ≤ Real.log S - Real.log (μ x₀) := by
    have hmul_log : Real.log ((Fintype.card G : ℝ) * μ x₀) ≤ Real.log S :=
      Real.log_le_log (mul_pos hcard_pos hμx₀_pos) hcard_mul_le
    rw [Real.log_mul hcard_pos.ne' hμx₀_pos.ne'] at hmul_log
    linarith
  linarith

end Mo490919Proof

theorem OMA.solution : type_of% @OMA.S_mo_490919.main :=
  Mo490919Proof.solve
