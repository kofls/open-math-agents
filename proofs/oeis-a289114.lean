import OMAStatements.S_oeis_a289114

namespace OMA.P_oeis_a289114

open OMA.S_oeis_a289114 Filter Topology

private theorem disproof : ¬ (∃ m : ℝ, (1.87 ≤ m ∧ m < 1.88) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < (a n : ℝ) / n ∧ (a n : ℝ) / n < 0) := by
  rintro ⟨m, _, _, hbd⟩
  have hlt := (hbd 1 le_rfl).2
  have hnn : (0 : ℝ) ≤ (a 1 : ℝ) / (1 : ℕ) := by positivity
  linarith

end OMA.P_oeis_a289114

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289114.main) := OMA.P_oeis_a289114.disproof
