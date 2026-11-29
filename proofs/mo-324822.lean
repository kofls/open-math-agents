import OMAStatements.S_mo_324822

namespace OMA.P_mo_324822

open OMA.S_mo_324822

private theorem disproof : ¬ (∀ n k : ℕ, ∀ S : SimpleGraph (Fin k), S.Connected →
    ∃ coefficients : Fin k → Matrix (Fin n) (Fin n) ℝ,
      ∀ G : SimpleGraph (Fin n), (G.copyCount S : ℝ) = statistic coefficients G) := by
  intro h
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected := by
    refine ⟨fun u v => ?_⟩
    rw [Subsingleton.elim u v]
  obtain ⟨coeffs, hcoeffs⟩ := h 1 1 ⊥ hconn
  have hG := hcoeffs ⊥
  have hadj : adjacency (⊥ : SimpleGraph (Fin 1)) = 0 := by
    ext u v
    simp [adjacency, SimpleGraph.adjMatrix_apply]
  have hstat : statistic coeffs (⊥ : SimpleGraph (Fin 1)) = 0 := by
    unfold statistic
    rw [hadj]
    simp
  rw [SimpleGraph.copyCount_bot, hstat] at hG
  norm_num at hG

end OMA.P_mo_324822

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822.main) := OMA.P_mo_324822.disproof
