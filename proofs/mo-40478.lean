import OMAStatements.S_mo_40478

/-!
Proof of MathOverflow 40478 (`mo-40478`):
Take `n = 3` and `A = !![1, 0, 0; 0, 0, 1; 0, -1, 0]`.
For any orthogonal `3 × 3` matrix `R` (`Rᵀ * R = 1`), let `a, b, c` be the rows of `R`
and `s = a 0 + a 1 + a 2`. By `R * Rᵀ = 1`, `a, b, c` are orthonormal, so `b × c = (det R) • a`
with `(det R)^2 = 1`. Computing the two nonzero cyclic diagonal sums of `B = Rᵀ * A * R` yields
  `v 1 + v 2 = s^2 - 1`  and  `v 1 - v 2 = 2 * (det R) * s`.
1. Thus `v = 0` would require both `s = 0` and `s^2 = 1`, impossible.
2. Taking `R₁ = 1` (`det = 1`, `v₁ = (1, -1)`) and `R₂ = diag(-1, -1, 1)` (`det = 1`, `v₂ = (-1, 1)`),
   their midpoint `(1/2) • v₁ + (1/2) • v₂ = 0` does not lie in `orthogonalCyclicImage A`,
   so `orthogonalCyclicImage A` is not convex.
-/

namespace MO40478

open Matrix Finset Set
open scoped BigOperators

private def A0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, 1; 0, -1, 0]

private lemma cyclic_A0_ne_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) :
    OMA.S_mo_40478.cyclicDiagonalSums (R.transpose * A0 * R) ≠ 0 := by
  intro hzero
  have hRR : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  have hdet2 : R.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    linarith [sq R.det]
  have h00 : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 := by
    have := congrFun (congrFun hRR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at this
    linarith [sq (R 0 0), sq (R 0 1), sq (R 0 2)]
  have h11 : R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1 := by
    have := congrFun (congrFun hRR 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at this
    linarith [sq (R 1 0), sq (R 1 1), sq (R 1 2)]
  have h22 : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hRR 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at this
    linarith [sq (R 2 0), sq (R 2 1), sq (R 2 2)]
  have h12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
    have := congrFun (congrFun hRR 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at this
    have hne : (1 : Fin 3) ≠ 2 := by decide
    simp only [Matrix.one_apply_ne hne] at this
    exact this
  let d0 : ℝ := R 1 1 * R 2 2 - R 1 2 * R 2 1
  let d1 : ℝ := R 1 2 * R 2 0 - R 1 0 * R 2 2
  let d2 : ℝ := R 1 0 * R 2 1 - R 1 1 * R 2 0
  have hdet_eq : R.det = R 0 0 * d0 + R 0 1 * d1 + R 0 2 * d2 := by
    rw [Matrix.det_fin_three]
    dsimp only [d0, d1, d2]
    ring
  have hd_norm : d0 ^ 2 + d1 ^ 2 + d2 ^ 2 = 1 := by
    have hlag : d0 ^ 2 + d1 ^ 2 + d2 ^ 2 =
        (R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2) * (R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2) -
        (R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2) ^ 2 := by
      dsimp only [d0, d1, d2]; ring
    rw [hlag, h11, h22, h12]
    norm_num
  have hsq_sum : (d0 - R.det * R 0 0) ^ 2 + (d1 - R.det * R 0 1) ^ 2 + (d2 - R.det * R 0 2) ^ 2 = 0 := by
    have hexp : (d0 - R.det * R 0 0) ^ 2 + (d1 - R.det * R 0 1) ^ 2 + (d2 - R.det * R 0 2) ^ 2 =
        (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) - 2 * R.det * (R 0 0 * d0 + R 0 1 * d1 + R 0 2 * d2) +
        R.det ^ 2 * (R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2) := by ring
    rw [hexp, hd_norm, ← hdet_eq, h00]
    nlinarith [hdet2]
  have hd0 : d0 = R.det * R 0 0 := by
    have h0 : (d0 - R.det * R 0 0) ^ 2 = 0 := by
      linarith only [hsq_sum, sq_nonneg (d0 - R.det * R 0 0),
        sq_nonneg (d1 - R.det * R 0 1), sq_nonneg (d2 - R.det * R 0 2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hd1 : d1 = R.det * R 0 1 := by
    have h1 : (d1 - R.det * R 0 1) ^ 2 = 0 := by
      linarith only [hsq_sum, sq_nonneg (d0 - R.det * R 0 0),
        sq_nonneg (d1 - R.det * R 0 1), sq_nonneg (d2 - R.det * R 0 2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hd2 : d2 = R.det * R 0 2 := by
    have h2 : (d2 - R.det * R 0 2) ^ 2 = 0 := by
      linarith only [hsq_sum, sq_nonneg (d0 - R.det * R 0 0),
        sq_nonneg (d1 - R.det * R 0 1), sq_nonneg (d2 - R.det * R 0 2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hB : ∀ j k : Fin 3, (R.transpose * A0 * R) j k =
      R 0 j * R 0 k + R 1 j * R 2 k - R 2 j * R 1 k := by
    intro j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, A0,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hv1 : (R.transpose * A0 * R) 0 1 + (R.transpose * A0 * R) 1 2 + (R.transpose * A0 * R) 2 0 = 0 := by
    have h := congrFun hzero ⟨1, by decide⟩
    simp only [OMA.S_mo_40478.cyclicDiagonalSums, Fin.sum_univ_three, Pi.zero_apply] at h
    rw [show (0 : Fin 3) + 1 = 1 from by decide,
        show (1 : Fin 3) + 1 = 2 from by decide,
        show (2 : Fin 3) + 1 = 0 from by decide] at h
    exact h
  have hv2 : (R.transpose * A0 * R) 0 2 + (R.transpose * A0 * R) 1 0 + (R.transpose * A0 * R) 2 1 = 0 := by
    have h := congrFun hzero ⟨2, by decide⟩
    simp only [OMA.S_mo_40478.cyclicDiagonalSums, Fin.sum_univ_three, Pi.zero_apply] at h
    rw [show (0 : Fin 3) + 2 = 2 from by decide,
        show (1 : Fin 3) + 2 = 0 from by decide,
        show (2 : Fin 3) + 2 = 1 from by decide] at h
    exact h
  rw [hB 0 1, hB 1 2, hB 2 0] at hv1
  rw [hB 0 2, hB 1 0, hB 2 1] at hv2
  have hv1_simp : (R 0 0 * R 0 1 + R 0 1 * R 0 2 + R 0 2 * R 0 0) + (d0 + d1 + d2) = 0 := by
    dsimp only [d0, d1, d2]; linarith
  have hv2_simp : (R 0 0 * R 0 1 + R 0 1 * R 0 2 + R 0 2 * R 0 0) - (d0 + d1 + d2) = 0 := by
    dsimp only [d0, d1, d2]; linarith
  set s : ℝ := R 0 0 + R 0 1 + R 0 2
  have hs_symm : R 0 0 * R 0 1 + R 0 1 * R 0 2 + R 0 2 * R 0 0 = 0 := by linarith
  have hs_skew : d0 + d1 + d2 = 0 := by linarith
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]
    linarith [h00, hs_symm,
      show (R 0 0 + R 0 1 + R 0 2) ^ 2 = (R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2) +
        2 * (R 0 0 * R 0 1 + R 0 1 * R 0 2 + R 0 2 * R 0 0) by ring]
  have hs_zero : R.det * s = 0 := by
    dsimp only [s]
    linarith [hd0, hd1, hd2, hs_skew]
  have h1 : (R.det * s) ^ 2 = 0 := by rw [hs_zero]; norm_num
  have h2 : (R.det * s) ^ 2 = R.det ^ 2 * s ^ 2 := by ring
  rw [h2, hdet2, one_mul, hs_sq] at h1
  norm_num at h1

theorem main :
    (¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), ∃ R : Matrix (Fin n) (Fin n) ℝ,
      R.transpose * R = 1 ∧ OMA.S_mo_40478.cyclicDiagonalSums (R.transpose * A * R) = 0)) ∧
    (¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Convex ℝ (OMA.S_mo_40478.orthogonalCyclicImage A))) := by
  constructor
  · intro H
    obtain ⟨R, hR, hzero⟩ := H 3 A0
    exact cyclic_A0_ne_zero R hR hzero
  · intro H
    have hconv := H 3 A0
    let R1 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R2 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
    have hR1_orth : R1.transpose * R1 = 1 := by simp [R1]
    have hR1_det : R1.det = 1 := by simp [R1]
    have hR2_orth : R2.transpose * R2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    have hR2_det : R2.det = 1 := by
      rw [Matrix.det_fin_three]; simp [R2]
    have hM1 : R1.transpose * A0 * R1 = A0 := by simp [R1]
    have hM2 : R2.transpose * A0 * R2 = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R2, A0, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    let v1 := OMA.S_mo_40478.cyclicDiagonalSums (R1.transpose * A0 * R1)
    let v2 := OMA.S_mo_40478.cyclicDiagonalSums (R2.transpose * A0 * R2)
    have hv1_mem : v1 ∈ OMA.S_mo_40478.orthogonalCyclicImage A0 := ⟨R1, hR1_orth, hR1_det, rfl⟩
    have hv2_mem : v2 ∈ OMA.S_mo_40478.orthogonalCyclicImage A0 := ⟨R2, hR2_orth, hR2_det, rfl⟩
    have hmid_mem : ((1 / 2 : ℝ) • v1 + (1 / 2 : ℝ) • v2) ∈ OMA.S_mo_40478.orthogonalCyclicImage A0 :=
      hconv hv1_mem hv2_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_zero : (1 / 2 : ℝ) • v1 + (1 / 2 : ℝ) • v2 = 0 := by
      ext ⟨i, hi⟩
      fin_cases i
      · exact (hi rfl).elim
      · change (1 / 2 : ℝ) * OMA.S_mo_40478.cyclicDiagonalSums (R1.transpose * A0 * R1) ⟨1, by decide⟩ +
            (1 / 2 : ℝ) * OMA.S_mo_40478.cyclicDiagonalSums (R2.transpose * A0 * R2) ⟨1, by decide⟩ = 0
        rw [hM1, hM2]
        simp [OMA.S_mo_40478.cyclicDiagonalSums, Fin.sum_univ_three, A0]
      · change (1 / 2 : ℝ) * OMA.S_mo_40478.cyclicDiagonalSums (R1.transpose * A0 * R1) ⟨2, by decide⟩ +
            (1 / 2 : ℝ) * OMA.S_mo_40478.cyclicDiagonalSums (R2.transpose * A0 * R2) ⟨2, by decide⟩ = 0
        rw [hM1, hM2]
        simp [OMA.S_mo_40478.cyclicDiagonalSums, Fin.sum_univ_three, A0]
    rw [hmid_zero] at hmid_mem
    obtain ⟨R, hR, _, hzero⟩ := hmid_mem
    exact cyclic_A0_ne_zero R hR hzero

end MO40478

theorem OMA.solution : type_of% @OMA.S_mo_40478.main := MO40478.main
