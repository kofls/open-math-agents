import OMAStatements.S_oeis_a067433

namespace OMA.S_oeis_a067433

private lemma main_proof : ∀ n : ℕ, 0 < n → ∃ t : ℕ, (step^[t]) n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases h2 : n = 2
      · subst h2
        exact ⟨2, by decide⟩
      · by_cases h3 : n % 3 = 0
        · have hstep : step n = n / 3 := by simp [step, h3]
          obtain ⟨t, ht⟩ := ih (n / 3) (by omega) (by omega)
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, hstep, ht]⟩
        · have hstep1 : step n = 3 * (n / 3 + 1) := by simp [step, h3]
          have hmod : (3 * (n / 3 + 1)) % 3 = 0 := by omega
          have hstep2 : step (step n) = n / 3 + 1 := by
            rw [hstep1, step, if_pos hmod]
            omega
          obtain ⟨t, ht⟩ := ih (n / 3 + 1) (by omega) (by omega)
          exact ⟨t + 2, by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep2, ht]⟩

end OMA.S_oeis_a067433

theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main :=
  OMA.S_oeis_a067433.main_proof
