import OMAStatements.S_mo_277756

namespace OMA.P_mo_277756

open Polynomial Matrix OMA.S_mo_277756
open scoped Matrix.Norms.Elementwise

private def Mt (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, 1; 0, 0]

private theorem Mt_zero_nilpotent : IsNilpotent (Matrix.toLinAlgEquiv' (Mt 0)) := by
  refine ⟨2, ?_⟩
  rw [← map_pow]
  have hsq : Mt 0 ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsq, map_zero]

private theorem Mt_semisimple_of_ne_zero {t : ℂ} (ht : t ≠ 0) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (Mt t)) := by
  let P : Polynomial ℂ := Polynomial.X * (Polynomial.X - Polynomial.C t)
  have hcop : IsCoprime (Polynomial.X : Polynomial ℂ) (Polynomial.X - Polynomial.C t) := by
    refine ⟨Polynomial.C t⁻¹, Polynomial.C (-t⁻¹), ?_⟩
    have h1 : Polynomial.C t⁻¹ * Polynomial.X +
        Polynomial.C (-t⁻¹) * (Polynomial.X - Polynomial.C t) =
        Polynomial.C (t⁻¹ * t) := by
      simp only [map_neg, map_mul]
      ring
    rw [h1, inv_mul_cancel₀ ht, map_one]
  have hsqfree : Squarefree P := by
    have h1 : Squarefree (Polynomial.X : Polynomial ℂ) :=
      (Polynomial.prime_X (R := ℂ)).squarefree
    have h2 : Squarefree (Polynomial.X - Polynomial.C t : Polynomial ℂ) :=
      (Polynomial.prime_X_sub_C t).squarefree
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, h1, h2⟩
  have haeval : Polynomial.aeval (Matrix.toLinAlgEquiv' (Mt t)) P = 0 := by
    dsimp only [P]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hmat : Mt t * (Mt t - t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : Matrix.toLinAlgEquiv' (Mt t) *
        (Matrix.toLinAlgEquiv' (Mt t) - algebraMap ℂ _ t) =
        Matrix.toLinAlgEquiv' (Mt t * (Mt t - t • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      simp [map_mul, map_sub, map_smul, Algebra.algebraMap_eq_smul_one]
    rw [h1, hmat, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqfree haeval

private theorem sigma_eq_unique {M S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : IsSemisimplePart M S₁) (h2 : IsSemisimplePart M S₂) : S₁ = S₂ := by
  have huniq := Module.End.isNilpotent_isSemisimple_unique
    h1.2.1 h1.1 h2.2.1 h2.1 h1.2.2 h2.2.2 (by abel)
  exact Matrix.toLinAlgEquiv'.injective huniq.2

private theorem disproof :
    ¬ (∀ n : ℕ, ∃ σ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ M, IsSemisimplePart M (σ M)) ∧ Differentiable ℂ σ) := by
  intro h
  obtain ⟨σ, hσ, hdiff⟩ := h 2
  have hσ0 : σ (Mt 0) = 0 := by
    refine sigma_eq_unique (hσ (Mt 0)) ?_
    refine ⟨?_, ?_, ?_⟩
    · rw [map_zero]; exact Module.End.isSemisimple_zero
    · rw [map_zero, sub_zero]; exact Mt_zero_nilpotent
    · rw [map_zero]; exact Commute.zero_right _
  have hσt : ∀ t : ℂ, t ≠ 0 → σ (Mt t) = Mt t := by
    intro t ht
    refine sigma_eq_unique (hσ (Mt t)) ?_
    refine ⟨Mt_semisimple_of_ne_zero ht, ?_, ?_⟩
    · rw [sub_self]; exact IsNilpotent.zero
    · rw [sub_self]; exact Commute.zero_left _
  have hcont_σ : Continuous σ := hdiff.continuous
  have hcont_Mt : Continuous Mt := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Mt]
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hcont_entry : Continuous (fun t : ℂ => σ (Mt t) 0 1) := by
    have h1 : Continuous (fun t : ℂ => σ (Mt t)) := hcont_σ.comp hcont_Mt
    exact ((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))).comp h1
  have htend_seq : Filter.Tendsto (fun k : ℕ => ((1 : ℂ) / ((k : ℂ) + 1))) Filter.atTop (nhds (0 : ℂ)) := by
    have hR : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
    simpa [Function.comp_def] using hC
  have htend_val : Filter.Tendsto (fun k : ℕ => σ (Mt ((1 : ℂ) / ((k : ℂ) + 1))) 0 1)
      Filter.atTop (nhds (σ (Mt 0) 0 1)) :=
    (hcont_entry.tendsto 0).comp htend_seq
  have hval0 : σ (Mt 0) 0 1 = 0 := by rw [hσ0]; rfl
  have hvalk : ∀ k : ℕ, σ (Mt ((1 : ℂ) / ((k : ℂ) + 1))) 0 1 = 1 := by
    intro k
    have hne : (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := by
      refine div_ne_zero one_ne_zero ?_
      exact_mod_cast (Nat.succ_ne_zero k)
    rw [hσt _ hne]
    simp [Mt]
  simp_rw [hvalk, hval0] at htend_val
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend_val
  exact one_ne_zero h10

end OMA.P_mo_277756

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277756.main) := OMA.P_mo_277756.disproof
