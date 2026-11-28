import OMAStatements.S_mo_503437

namespace OMA.S_mo_503437.Disproof

private def n0 : ℕ := 550830080000

private def d2 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def d3 : List ℕ :=
  [2, 0, 0, 0, 2, 1, 2, 2, 0, 2, 2, 2, 1, 2, 0, 0, 1, 2, 2, 2, 1, 1, 2, 2, 1]

private def d5 : List ℕ :=
  [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 3, 3]

private lemma digits2_eq : Nat.digits 2 n0 = d2 := by
  have hof : Nat.ofDigits 2 d2 = n0 := by decide
  rw [← hof]
  exact Nat.digits_ofDigits 2 (by decide) d2 (by decide) (by decide)

private lemma digits3_eq : Nat.digits 3 n0 = d3 := by
  have hof : Nat.ofDigits 3 d3 = n0 := by decide
  rw [← hof]
  exact Nat.digits_ofDigits 3 (by decide) d3 (by decide) (by decide)

private lemma digits5_eq : Nat.digits 5 n0 = d5 := by
  have hof : Nat.ofDigits 5 d5 = n0 := by decide
  rw [← hof]
  exact Nat.digits_ofDigits 5 (by decide) d5 (by decide) (by decide)

private lemma score_n0 : score n0 = -4 := by
  unfold score digitSum
  rw [digits5_eq, digits2_eq, digits3_eq]
  decide

private lemma not_main : ¬ (∀ n : ℕ, 0 < n → 0 ≤ score n ∧ (score n = 0 ↔ n = 19925000)) := by
  intro h
  have h0 := (h n0 (by decide)).1
  rw [score_n0] at h0
  omega

end OMA.S_mo_503437.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503437.main) :=
  OMA.S_mo_503437.Disproof.not_main
