import OMAStatements.S_mo_412446

/-!
Proof of MathOverflow 412446 (`mo-412446`):
For positive weights `w i = exp (-β * E i)` and a proper nonempty subset `S ⊂ univ`:
- `W_S = ∑ j ∈ S, w j < ∑ j ∈ univ, w j = W_U`, so `w i / W_U < w i / W_S` for all `i ∈ S`.
- For all `i ∈ univ \ S`, `0 < w i / W_U ≤ 1`.
Splitting `∏ i ∈ univ` into `S` and `univ \ S` immediately yields the strict inequality.
-/

namespace MO412446

open Finset

theorem main : ∀ (n : ℕ) (E : Fin n → ℝ) (β : ℝ) (S : Finset (Fin n)),
    S.Nonempty → S ≠ univ →
    (∏ i, OMA.S_mo_412446.boltzmann E β univ i) <
      ∏ i ∈ S, OMA.S_mo_412446.boltzmann E β S i := by
  intro n E β S hSne hSne_univ
  let w : Fin n → ℝ := fun i => Real.exp (-β * E i)
  have hw_pos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  have hWS_pos : 0 < ∑ j ∈ S, w j := Finset.sum_pos (fun j _ => hw_pos j) hSne
  have hcompl_ne : (univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hSne_univ
    ext x
    simp only [mem_univ, iff_true]
    by_contra hx
    have : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ x, hx⟩
    rw [hemp] at this
    exact notMem_empty x this
  have hWU_eq : ∑ j : Fin n, w j = (∑ j ∈ S, w j) + ∑ j ∈ univ \ S, w j := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
  have hWcompl_pos : 0 < ∑ j ∈ univ \ S, w j := Finset.sum_pos (fun j _ => hw_pos j) hcompl_ne
  have hWS_lt_WU : ∑ j ∈ S, w j < ∑ j : Fin n, w j := by linarith
  have hWU_pos : 0 < ∑ j : Fin n, w j := lt_trans hWS_pos hWS_lt_WU
  have hsplit : (∏ i : Fin n, OMA.S_mo_412446.boltzmann E β univ i) =
      (∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i) *
        (∏ i ∈ univ \ S, OMA.S_mo_412446.boltzmann E β univ i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
  have hprod_S : (∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i) <
      ∏ i ∈ S, OMA.S_mo_412446.boltzmann E β S i := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i _
      exact div_pos (hw_pos i) hWU_pos
    · intro i _
      exact div_lt_div_of_pos_left (hw_pos i) hWS_pos hWS_lt_WU
    · exact hSne
  have hprod_compl_le : (∏ i ∈ univ \ S, OMA.S_mo_412446.boltzmann E β univ i) ≤ 1 := by
    apply Finset.prod_le_one
    · intro i _
      exact le_of_lt (div_pos (hw_pos i) hWU_pos)
    · intro i _
      change w i / ∑ j : Fin n, w j ≤ 1
      rw [div_le_one hWU_pos]
      exact Finset.single_le_sum (fun j _ => le_of_lt (hw_pos j)) (mem_univ i)
  have hprod_S_pos : 0 < ∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i :=
    Finset.prod_pos (fun i _ => div_pos (hw_pos i) hWU_pos)
  rw [hsplit]
  calc (∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i) *
        (∏ i ∈ univ \ S, OMA.S_mo_412446.boltzmann E β univ i)
      ≤ (∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i) * 1 :=
        mul_le_mul_of_nonneg_left hprod_compl_le (le_of_lt hprod_S_pos)
    _ = ∏ i ∈ S, OMA.S_mo_412446.boltzmann E β univ i := mul_one _
    _ < ∏ i ∈ S, OMA.S_mo_412446.boltzmann E β S i := hprod_S

end MO412446

theorem OMA.solution : type_of% @OMA.S_mo_412446.main := MO412446.main
