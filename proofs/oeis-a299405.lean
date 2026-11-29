import OMAStatements.S_oeis_a299405

namespace OMA.P_oeis_a299405

open OMA.S_oeis_a299405

private theorem disproof : ¬ (∀ n : ℕ,
    (0 ≤ 17 * (n : ℤ) - 11 - 4 * (a n : ℤ) ∧ 17 * (n : ℤ) - 11 - 4 * (a n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * (n : ℤ) - 7 - 4 * (b n : ℤ) ∧ 17 * (n : ℤ) - 7 - 4 * (b n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * (n : ℤ) - 3 - 4 * (c n : ℤ) ∧ 17 * (n : ℤ) - 3 - 4 * (c n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * (n : ℤ) + 1 - 4 * (d n : ℤ) ∧ 17 * (n : ℤ) + 1 - 4 * (d n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * (n : ℤ) - 5 - (e n : ℤ) ∧ 17 * (n : ℤ) - 5 - (e n : ℤ) ≤ 3)) := by
  intro h
  have h0 := (h 0).1.1
  have ha0 : a 0 = 1 := rfl
  rw [ha0] at h0
  omega

end OMA.P_oeis_a299405

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299405.main) := OMA.P_oeis_a299405.disproof
