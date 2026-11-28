import OMAStatements.S_mo_178688

open scoped BigOperators

namespace OMA.S_mo_178688.Proof

private lemma main_proof : ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    Function.Injective x ∧
    ∀ (p : ℕ) (u v : Fin n → ℕ), SameLength p u → SameLength p v →
      combinationSum x u = combinationSum x v → u = v := by
  intro n x hx
  refine ⟨hx.injective, fun p u v _ _ hsum => ?_⟩
  have h0 : ∑ i : Fin n, ((u i : ℚ) - (v i : ℚ)) • x i = 0 := by
    have h1 : ∀ i : Fin n, ((u i : ℚ) - (v i : ℚ)) • x i =
        (u i : ℝ) * x i - (v i : ℝ) * x i := by
      intro i
      rw [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_mul]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hsum
  have hli := Fintype.linearIndependent_iff.mp hx (fun i => (u i : ℚ) - (v i : ℚ)) h0
  ext i
  have hi : (u i : ℚ) = (v i : ℚ) := sub_eq_zero.mp (hli i)
  exact_mod_cast hi

end OMA.S_mo_178688.Proof

theorem OMA.solution : type_of% @OMA.S_mo_178688.main :=
  OMA.S_mo_178688.Proof.main_proof
