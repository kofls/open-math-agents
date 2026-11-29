import OMAStatements.S_oeis_a289175

namespace OMA.P_oeis_a289175

open OMA.S_oeis_a289175 Filter Topology

private theorem disproof : ¬ (∃ m : ℝ, (2.2 ≤ m ∧ m < 2.3) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < m - 1) := by
  rintro ⟨m, _, _, hbd⟩
  have hW0 : W 0 = 0 := by decide
  have hnth : Nat.nth (fun i => W i = 0) 0 = 0 := by
    have h0 : (0 : ℕ) = Nat.count (fun i => W i = 0) 0 := by simp
    rw [h0]
    exact Nat.nth_count hW0
  have ha1 : a 1 = 1 := by
    unfold a
    rw [Nat.sub_self, hnth]
  have h := (hbd 1 le_rfl).2
  rw [ha1] at h
  norm_num at h

end OMA.P_oeis_a289175

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289175.main) := OMA.P_oeis_a289175.disproof
