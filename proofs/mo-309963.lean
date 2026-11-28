import OMAStatements.S_mo_309963

namespace OMA.P_mo_309963

open OMA.S_mo_309963

private theorem proof : ∀ (F E V : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [FiniteDimensional E V] (T : V →ₗ[E] V),
    LinearMap.det (T.restrictScalars F) = Algebra.norm F (LinearMap.det T) := by
  intro F E V _ _ _ _ _ _ _ _ _ _ T
  exact LinearMap.det_restrictScalars

end OMA.P_mo_309963

theorem OMA.solution : type_of% @OMA.S_mo_309963.main := OMA.P_mo_309963.proof
