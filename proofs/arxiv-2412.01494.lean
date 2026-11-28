import OMAStatements.S_arxiv_2412_01494

open OMA.S_arxiv_2412_01494 Matrix

namespace Arxiv241201494Disproof

noncomputable section

private def C1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1/2 : ℝ), 1/4; 1/2, 3/4]
private def C2 : Matrix (Fin 2) (Fin 2) ℝ := !![(3/4 : ℝ), 1/2; 1/4, 1/2]
private def M1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]
private def M2 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; -1, 1]
private def sVec : Fin 2 → ℝ := ![0, 3/4]
private def eqVec : Fin 2 → ℝ := ![1, -1/3]

private lemma valid_C1 : IsValidLBCollision C1 := by
  refine ⟨?_, ?_, M1, sVec, eqVec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [C1]
  · intro j; fin_cases j <;> simp [C1, Fin.sum_univ_two] <;> norm_num
  · rw [Matrix.det_fin_two]; simp [M1]; norm_num
  · intro j; fin_cases j <;> simp [M1]
  · simp [sVec]
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [sVec]; norm_num
  · simp [eqVec]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M1, C1, sVec, eqVec, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two] <;> norm_num

private lemma valid_C2 : IsValidLBCollision C2 := by
  refine ⟨?_, ?_, M2, sVec, eqVec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [C2]
  · intro j; fin_cases j <;> simp [C2, Fin.sum_univ_two] <;> norm_num
  · rw [Matrix.det_fin_two]; simp [M2]
  · intro j; fin_cases j <;> simp [M2]
  · simp [sVec]
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [sVec]; norm_num
  · simp [eqVec]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M2, C2, sVec, eqVec, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two] <;> norm_num

private lemma charpoly_eq (ξ : ℝ) (_hξ : ξ ≠ 0) :
    fdsCharPoly (fun _ : Fin 2 => (0 : ℤ)) C1 ξ =
      fdsCharPoly (fun _ : Fin 2 => (0 : ℤ)) C2 ξ := by
  have hdiag : Matrix.diagonal (fun _ : Fin 2 => ξ ^ (0 : ℤ)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  simp only [fdsCharPoly, hdiag, one_mul, Matrix.charpoly, Matrix.charmatrix]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, C1, C2, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.head_cons]
  ring

private lemma C1_ne_C2 : C1 ≠ C2 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [C1, C2] at h00
  norm_num at h00

end

end Arxiv241201494Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_01494.main) := by
  intro h
  exact Arxiv241201494Disproof.C1_ne_C2
    (h 2 (fun _ => 0) Arxiv241201494Disproof.C1 Arxiv241201494Disproof.C2
      Arxiv241201494Disproof.valid_C1 Arxiv241201494Disproof.valid_C2
      Arxiv241201494Disproof.charpoly_eq)
