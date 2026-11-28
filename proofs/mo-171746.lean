import OMAStatements.S_mo_171746

namespace OMA.P_mo_171746

open Matrix Set OMA.S_mo_171746
open scoped ComplexOrder

private def Z0 : Matrix (Fin 4) (Fin 3 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i with
    | ⟨0, _⟩ => if j = (0, 0) then 1 else 0
    | ⟨1, _⟩ => if j = (1, 0) then 1 else 0
    | ⟨2, _⟩ => if j = (0, 1) then 1 else 0
    | ⟨3, _⟩ => if j = (1, 1) then 1 else 0

private def D0 : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i with
    | ⟨0, _⟩ => if j = (1, 1) then 3 else 0
    | ⟨1, _⟩ => if j = (0, 1) then 1 else 0
    | ⟨2, _⟩ => if j = (1, 0) then 1 else 0
    | ⟨3, _⟩ => if j = (0, 0) then 1 else 0

private noncomputable def Mz (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![z, 1]

private noncomputable def X0 : Matrix (Fin 2) (Fin 2) ℂ := Mz (1 + Complex.I)
private noncomputable def Y0 : Matrix (Fin 2) (Fin 2) ℂ := Mz (1 - Complex.I)

private theorem mix_X0_Y0 (t : ℝ) :
    mix X0 Y0 t = Mz (1 + ((1 - 2 * t : ℝ) : ℂ) * Complex.I) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mix, X0, Y0, Mz, Matrix.diagonal, Complex.real_smul] <;> ring

private theorem one_add_conjTranspose_mul_Mz (z : ℂ) :
    1 + (Mz z)ᴴ * Mz z = Matrix.diagonal ![1 + star z * z, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mz, Matrix.diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  norm_num

private theorem isUnit_diagonal_fin2 (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero ha hb)

private theorem isUnit_diagonal_fin4 (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) : IsUnit (Matrix.diagonal ![a, b, c, d]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_four]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)

private theorem inv_diagonal_fin2 (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private theorem inv_diagonal_fin4 (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    (Matrix.diagonal ![a, b, c, d])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹, d⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_four, ha, hb, hc, hd]

private theorem compressed_Mz (z : ℂ) (h1 : 1 + star z * z ≠ 0) :
    compressed (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 (Mz z) =
      Matrix.diagonal ![z * (1 + star z * z)⁻¹ * star z, z * (1 + star z * z)⁻¹ * star z,
        (2 : ℂ)⁻¹, (2 : ℂ)⁻¹] := by
  unfold compressed
  rw [one_add_conjTranspose_mul_Mz, inv_diagonal_fin2 _ _ h1 two_ne_zero]
  have hmid : Mz z * Matrix.diagonal ![(1 + star z * z)⁻¹, (2 : ℂ)⁻¹] * (Mz z)ᴴ =
      Matrix.diagonal ![z * (1 + star z * z)⁻¹ * star z, (2 : ℂ)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mz, Matrix.diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [hmid]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.diagonal,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem objective_Mz (z : ℂ) (hz : z ≠ 0) (h1 : 1 + star z * z ≠ 0) :
    objective (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 D0 (Mz z) =
      (9 * (z * (1 + star z * z)⁻¹ * star z)⁻¹ + 2 * (star z * z)).re := by
  unfold objective
  have hs : z * (1 + star z * z)⁻¹ * star z ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hz (inv_ne_zero h1)) ?_
    simpa [star_eq_zero] using hz
  rw [compressed_Mz z h1,
    inv_diagonal_fin4 _ _ _ _ hs hs (inv_ne_zero two_ne_zero) (inv_ne_zero two_ne_zero)]
  have hv : D0.mulVec (fun i : Fin 2 × Fin 2 => Mz z i.1 i.2) = ![3, 0, 0, z] := by
    ext i
    fin_cases i <;>
      simp [D0, Mz, Matrix.mulVec, dotProduct, Matrix.diagonal, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  rw [hv]
  congr 1
  simp [dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]
  ring

private theorem star_mul_self_real (x y : ℝ) :
    star ((x : ℂ) + (y : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem disproof : ¬ (∀ (m n q : ℕ) (T : Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin q) (Fin m × Fin n) ℂ)
    (D : Matrix (Fin q) (Fin n × Fin n) ℂ),
    q < m * n → T.PosDef →
    (∀ i j, Z i j = 0 ∨ Z i j = 1) →
    (∀ i, ∃! j, Z i j ≠ 0) →
    (∀ i, ∃! j, D i j ≠ 0) →
    (∀ j, ∃ i, D i j ≠ 0) →
    ∀ (X Y : Matrix (Fin n) (Fin n) ℂ),
      (∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + (mix X Y t)ᴴ * mix X Y t) ∧
        IsUnit (compressed T Z (mix X Y t))) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        objective T Z D (mix X Y t) ≤ max (objective T Z D X) (objective T Z D Y)) := by
  intro hmain
  have hspec := hmain 3 2 4 (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 D0 (by norm_num)
    Matrix.PosDef.one ?_ ?_ ?_ ?_ X0 Y0 ?_ (1 / 2) ⟨by norm_num, by norm_num⟩
  · have hmix_half : mix X0 Y0 (1 / 2 : ℝ) = Mz 1 := by
      rw [mix_X0_Y0]
      congr 1
      norm_num
    have h1_1 : (1 : ℂ) + star (1 : ℂ) * (1 : ℂ) ≠ 0 := by norm_num
    have hX_star : star (1 + Complex.I) * (1 + Complex.I) = (2 : ℂ) := by
      have h := star_mul_self_real 1 1
      have h1 : ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = 1 + Complex.I := by simp
      have h2 : (((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rwa [h1, h2] at h
    have hY_star : star (1 - Complex.I) * (1 - Complex.I) = (2 : ℂ) := by
      have h := star_mul_self_real 1 (-1)
      have h1 : ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I = 1 - Complex.I := by
        simp [sub_eq_add_neg]
      have h2 : (((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rwa [h1, h2] at h
    have h1_X : (1 : ℂ) + star (1 + Complex.I) * (1 + Complex.I) ≠ 0 := by
      rw [hX_star]; norm_num
    have h1_Y : (1 : ℂ) + star (1 - Complex.I) * (1 - Complex.I) ≠ 0 := by
      rw [hY_star]; norm_num
    have hX_ne : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; norm_num at this
    have hY_ne : (1 : ℂ) - Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; norm_num at this
    have hobj_half : objective (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 D0 (mix X0 Y0 (1 / 2)) = 20 := by
      rw [hmix_half, objective_Mz 1 one_ne_zero h1_1]
      norm_num
    have hobj_X : objective (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 D0 X0 = 35 / 2 := by
      rw [X0, objective_Mz (1 + Complex.I) hX_ne h1_X]
      have hcomm : (1 + Complex.I) * (1 + star (1 + Complex.I) * (1 + Complex.I))⁻¹ *
          star (1 + Complex.I) = 2 / 3 := by
        calc (1 + Complex.I) * (1 + star (1 + Complex.I) * (1 + Complex.I))⁻¹ * star (1 + Complex.I)
            = (star (1 + Complex.I) * (1 + Complex.I)) *
                (1 + star (1 + Complex.I) * (1 + Complex.I))⁻¹ := by ring
          _ = 2 * (1 + 2)⁻¹ := by rw [hX_star]
          _ = 2 / 3 := by norm_num
      rw [hcomm, hX_star]
      norm_num
    have hobj_Y : objective (1 : Matrix (Fin 3) (Fin 3) ℂ) Z0 D0 Y0 = 35 / 2 := by
      rw [Y0, objective_Mz (1 - Complex.I) hY_ne h1_Y]
      have hcomm : (1 - Complex.I) * (1 + star (1 - Complex.I) * (1 - Complex.I))⁻¹ *
          star (1 - Complex.I) = 2 / 3 := by
        calc (1 - Complex.I) * (1 + star (1 - Complex.I) * (1 - Complex.I))⁻¹ * star (1 - Complex.I)
            = (star (1 - Complex.I) * (1 - Complex.I)) *
                (1 + star (1 - Complex.I) * (1 - Complex.I))⁻¹ := by ring
          _ = 2 * (1 + 2)⁻¹ := by rw [hY_star]
          _ = 2 / 3 := by norm_num
      rw [hcomm, hY_star]
      norm_num
    rw [hobj_half, hobj_X, hobj_Y] at hspec
    norm_num at hspec
  · intro i j
    fin_cases i <;> dsimp [Z0] <;> split_ifs <;> simp
  · intro i
    fin_cases i
    · refine ⟨(0, 0), by simp [Z0], fun j hj => by simpa [Z0] using hj⟩
    · refine ⟨(1, 0), by simp [Z0], fun j hj => by simpa [Z0] using hj⟩
    · refine ⟨(0, 1), by simp [Z0], fun j hj => by simpa [Z0] using hj⟩
    · refine ⟨(1, 1), by simp [Z0], fun j hj => by simpa [Z0] using hj⟩
  · intro i
    fin_cases i
    · refine ⟨(1, 1), by simp [D0], fun j hj => by simpa [D0] using hj⟩
    · refine ⟨(0, 1), by simp [D0], fun j hj => by simpa [D0] using hj⟩
    · refine ⟨(1, 0), by simp [D0], fun j hj => by simpa [D0] using hj⟩
    · refine ⟨(0, 0), by simp [D0], fun j hj => by simpa [D0] using hj⟩
  · rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨3, by simp [D0]⟩
    · exact ⟨1, by simp [D0]⟩
    · exact ⟨2, by simp [D0]⟩
    · exact ⟨0, by simp [D0]⟩
  · intro t _
    rw [mix_X0_Y0]
    set z : ℂ := 1 + ((1 - 2 * t : ℝ) : ℂ) * Complex.I
    have hstar : star z * z = ((1 ^ 2 + (1 - 2 * t) ^ 2 : ℝ) : ℂ) := by
      simpa [z] using star_mul_self_real 1 (1 - 2 * t)
    have hpos_r : (0 : ℝ) < 1 ^ 2 + (1 - 2 * t) ^ 2 := by positivity
    have hpos1_r : (0 : ℝ) < 1 + (1 ^ 2 + (1 - 2 * t) ^ 2) := by positivity
    have hz : z ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp [z] at this
    have h1 : 1 + star z * z ≠ 0 := by
      rw [hstar]
      have hcast : (1 : ℂ) + ((1 ^ 2 + (1 - 2 * t) ^ 2 : ℝ) : ℂ) =
          ((1 + (1 ^ 2 + (1 - 2 * t) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      exact_mod_cast hpos1_r.ne'
    have hs : z * (1 + star z * z)⁻¹ * star z ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hz (inv_ne_zero h1)) ?_
      simpa [star_eq_zero] using hz
    constructor
    · rw [one_add_conjTranspose_mul_Mz]
      exact isUnit_diagonal_fin2 _ _ h1 two_ne_zero
    · rw [compressed_Mz z h1]
      exact isUnit_diagonal_fin4 _ _ _ _ hs hs (inv_ne_zero two_ne_zero) (inv_ne_zero two_ne_zero)

end OMA.P_mo_171746

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171746.main) := OMA.P_mo_171746.disproof
