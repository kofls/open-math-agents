import OMAStatements.S_oeis_a301674

namespace OMA.P_oeis_a301674

open OMA.S_oeis_a301674

private theorem disproof : ¬ (∀ n : ℕ, 1 ≤ n →
    9 * a n = 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n + 1) + 6 * A049347 n -
      4 * A049347 (n - 1)) := by
  intro h
  have h1 := h 1 le_rfl
  have hne : (9 * a 1 : ℤ) ≠ 40 * (1 : ℤ) - 18 * (-1) ^ 1 - 6 * (-1) ^ 1 * A076118 (1 + 1) +
      6 * A049347 1 - 4 * A049347 (1 - 1) := by decide
  exact hne h1

end OMA.P_oeis_a301674

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301674.main) := OMA.P_oeis_a301674.disproof
