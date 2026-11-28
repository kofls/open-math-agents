import OMAStatements.S_mo_163114

namespace OMA.S_mo_163114.Proof

private def op0 : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 0

private lemma isBCL_op0 : IsBCL op0 0 := by
  unfold IsBCL
  decide

private lemma main_disproof : ¬ (∀ (A : Type) (op : A → A → A) (z : A), IsBCL op z →
    (∀ x, op x x = z) ∧ (∀ x y, op x y = z → op y x = z → x = y) ∧
      (∀ x y w, op x y = z → op y w = z → op x w = z)) := by
  intro h
  have htrans := (h (Fin 3) op0 0 isBCL_op0).2.2
  have h02 : op0 0 2 = 0 := htrans 0 1 2 rfl rfl
  exact absurd h02 (by decide)

end OMA.S_mo_163114.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163114.main) :=
  OMA.S_mo_163114.Proof.main_disproof
