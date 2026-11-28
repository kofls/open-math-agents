import OMAStatements.S_mo_251867

namespace OMA.S_mo_251867.Disproof

private lemma not_main : ¬ (∀ (p q : ℕ) (A : SimpleGraph (Fin p)) (B : SimpleGraph (Fin q))
      (a : Fin p → ℕ) (b : Fin q → ℕ),
      Nonempty (cliqueJoin A a ≃g cliqueJoin B b) →
      Nonempty (A ≃g B) ∧ Set.range a = Set.range b) := by
  intro h
  let A : SimpleGraph (Fin 1) := ⊥
  let B : SimpleGraph (Fin 2) := ⊤
  let a : Fin 1 → ℕ := fun _ => 2
  let b : Fin 2 → ℕ := fun _ => 1
  let e : cliqueJoin A a ≃g cliqueJoin B b :=
    { toFun := fun x => ⟨x.2, 0⟩
      invFun := fun y => ⟨0, y.1⟩
      left_inv := by
        rintro ⟨i, j⟩
        fin_cases i
        rfl
      right_inv := by
        rintro ⟨i, j⟩
        fin_cases j
        rfl
      map_rel_iff' := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        fin_cases i₁
        fin_cases i₂
        fin_cases j₁ <;> fin_cases j₂ <;> simp [cliqueJoin, A, B] }
  have ⟨⟨iso⟩, _⟩ := h 1 2 A B a b ⟨e⟩
  have hcard := Fintype.card_congr iso.toEquiv
  simp at hcard

end OMA.S_mo_251867.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251867.main) :=
  OMA.S_mo_251867.Disproof.not_main
