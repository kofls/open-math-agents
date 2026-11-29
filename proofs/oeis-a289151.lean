import OMAStatements.S_oeis_a289151

namespace OMA.P_oeis_a289151

open OMA.S_oeis_a289151 Filter Topology

private theorem disproof : ¬ (∃ m : ℝ, (1.56 ≤ m ∧ m < 1.57) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 2) := by
  rintro ⟨m, ⟨_, hmhi⟩, _, hbd⟩
  have hW : W 2 = 1 := by decide
  have hcnt : Nat.count (fun i => W i = 1) 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hnth : Nat.nth (fun i => W i = 1) 0 = 2 := by
    rw [← hcnt]
    exact Nat.nth_count hW
  have ha1 : a 1 = 3 := by
    unfold a
    rw [Nat.sub_self, hnth]
  have h := (hbd 1 le_rfl).1
  rw [ha1] at h
  norm_num at h
  linarith

end OMA.P_oeis_a289151

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289151.main) := OMA.P_oeis_a289151.disproof
