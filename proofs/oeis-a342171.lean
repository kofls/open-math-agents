import OMAStatements.S_oeis_a342171

namespace OMA.P_oeis_a342171

open OMA.S_oeis_a342171

private theorem proof : ∀ k : ℕ, (k : ℝ) < sec k * csc k →
    ∃ m : ℤ, (2 * (m : ℝ) < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1 / k) ∨
      (2 * (m : ℝ) + 1 - 1 / k < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1) := by
  intro k hk
  unfold sec csc at hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin2 : 1 / Real.cos (k : ℝ) * (1 / Real.sin (k : ℝ)) = 2 / Real.sin (2 * (k : ℝ)) := by
    rw [Real.sin_two_mul]
    by_cases hc : Real.cos (k : ℝ) = 0
    · simp [hc]
    · by_cases hs : Real.sin (k : ℝ) = 0
      · simp [hs]
      · field_simp [hc, hs]
  rw [hsin2] at hk
  have hk_ne : k ≠ 0 := by
    intro h0; subst h0; simp at hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
  have hsin_pos : 0 < Real.sin (2 * (k : ℝ)) := by
    by_contra hle
    push_neg at hle
    have : 2 / Real.sin (2 * (k : ℝ)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  have hsin_lt : Real.sin (2 * (k : ℝ)) < 2 / (k : ℝ) := by
    have h1 := (lt_div_iff₀ hsin_pos).mp hk
    exact (lt_div_iff₀ hk_pos).mpr (by linarith)
  let m : ℤ := ⌊(k : ℝ) / Real.pi⌋
  refine ⟨m, ?_⟩
  let θ : ℝ := 2 * (k : ℝ) - 2 * (m : ℝ) * Real.pi
  have hθ_lo : 0 ≤ θ := by
    have h1 : (m : ℝ) ≤ (k : ℝ) / Real.pi := Int.floor_le _
    have h2 : (m : ℝ) * Real.pi ≤ (k : ℝ) := (le_div_iff₀ hpi).mp h1
    dsimp only [θ]; linarith
  have hθ_hi : θ < 2 * Real.pi := by
    have h1 : (k : ℝ) / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : (k : ℝ) < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp h1
    dsimp only [θ]; linarith
  have hsin_eq : Real.sin θ = Real.sin (2 * (k : ℝ)) := by
    have heq : (2 * (k : ℝ)) = θ + (m : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  have hsinθ_pos : 0 < Real.sin θ := hsin_eq.symm ▸ hsin_pos
  have hsinθ_lt : Real.sin θ < 2 / (k : ℝ) := hsin_eq.symm ▸ hsin_lt
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_lo with h0 | hlt
    · exfalso; rw [← h0, Real.sin_zero] at hsinθ_pos; linarith
    · exact hlt
  have hθ_lt_pi : θ < Real.pi := by
    by_contra hge
    push_neg at hge
    have hnp : Real.sin θ ≤ 0 := by
      have h1 : Real.sin (θ - Real.pi) = - Real.sin θ := Real.sin_sub_pi θ
      have h2 : 0 ≤ Real.sin (θ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  have hdiv_eq : 2 * (k : ℝ) / Real.pi = 2 * (m : ℝ) + θ / Real.pi := by
    dsimp only [θ]; field_simp [ne_of_gt hpi]; ring
  by_cases hhalf : θ ≤ Real.pi / 2
  · left
    have hjord : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_lo hhalf
    have hlt1 : θ / Real.pi < 1 / (k : ℝ) := by
      have : (2 / Real.pi) * θ < 2 / (k : ℝ) := lt_of_le_of_lt hjord hsinθ_lt
      have h2 : θ / Real.pi = ((2 / Real.pi) * θ) / 2 := by ring
      have h3 : 1 / (k : ℝ) = (2 / (k : ℝ)) / 2 := by ring
      rw [h2, h3]; linarith
    rw [hdiv_eq]
    exact ⟨by have : 0 < θ / Real.pi := div_pos hθ_pos hpi; linarith, by linarith⟩
  · right
    push_neg at hhalf
    let φ : ℝ := Real.pi - θ
    have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
    have hφ_half : φ ≤ Real.pi / 2 := by dsimp only [φ]; linarith
    have hsinφ : Real.sin φ = Real.sin θ := Real.sin_pi_sub θ
    have hjord : (2 / Real.pi) * φ ≤ Real.sin φ := Real.mul_le_sin (le_of_lt hφ_pos) hφ_half
    have hlt1 : φ / Real.pi < 1 / (k : ℝ) := by
      have : (2 / Real.pi) * φ < 2 / (k : ℝ) := lt_of_le_of_lt hjord (hsinφ ▸ hsinθ_lt)
      have h2 : φ / Real.pi = ((2 / Real.pi) * φ) / 2 := by ring
      have h3 : 1 / (k : ℝ) = (2 / (k : ℝ)) / 2 := by ring
      rw [h2, h3]; linarith
    have hφ_div : θ / Real.pi = 1 - φ / Real.pi := by
      dsimp only [φ]; field_simp [ne_of_gt hpi]; ring
    rw [hdiv_eq, hφ_div]
    exact ⟨by linarith, by have : 0 < φ / Real.pi := div_pos hφ_pos hpi; linarith⟩

end OMA.P_oeis_a342171

theorem OMA.solution : type_of% @OMA.S_oeis_a342171.main := OMA.P_oeis_a342171.proof
