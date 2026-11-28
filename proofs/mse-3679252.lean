import OMAStatements.S_mse_3679252

/-!
Proof of Math StackExchange 3679252 (`mse-3679252`):
For any closed nowhere dense set `F` in a topological space `X`, `U = Fᶜ` is open and satisfies
`frontier U = closure Fᶜ \ interior Fᶜ = (interior F)ᶜ \ Fᶜ = univ \ Fᶜ = F`.
-/

namespace MSE3679252

theorem main : ∀ (X : Type) [TopologicalSpace X] (F : Set X),
    IsClosed F → IsNowhereDense F → ∃ U : Set X, IsOpen U ∧ frontier U = F := by
  intro X _ F hFcl hFnd
  refine ⟨Fᶜ, hFcl.isOpen_compl, ?_⟩
  have hint : interior F = ∅ := by
    rw [← hFcl.closure_eq]
    exact hFnd
  rw [frontier, closure_compl, hint, Set.compl_empty, hFcl.isOpen_compl.interior_eq,
    Set.diff_compl, Set.univ_inter]

end MSE3679252

theorem OMA.solution : type_of% @OMA.S_mse_3679252.main := MSE3679252.main
