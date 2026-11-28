import OMAStatements.S_mo_79461

open scoped ComplexOrder Matrix

namespace OMA.S_mo_79461.Proof

private def posDefCone (n : ℕ) : Set (Mat n) :=
  {A | A.PosDef}

private lemma star_dotProduct_hermitian_im_zero {n : ℕ} {H : Mat n} (hH : H.IsHermitian)
    (x : Fin (n + 2) → ℂ) : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hstar : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hHij : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq i) j
    rw [hHij]
    ring
  exact Complex.conj_eq_iff_im.mp hstar

private lemma herm_shift_posDef {n : ℕ} {H : Mat n} (hH : H.IsHermitian) :
    ∃ M : ℝ, 0 < M ∧ (H + M • (1 : Mat n)).PosDef := by
  let M : ℝ := 1 + ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ‖H i j‖
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ‖H i j‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    linarith
  refine ⟨M, hM_pos, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · have h1 : (M • (1 : Mat n)).IsHermitian :=
      (Matrix.PosDef.one.smul hM_pos).isHermitian
    exact hH.add h1
  · intro x hx
    have hM_im : (star x ⬝ᵥ ((H + M • (1 : Mat n)) *ᵥ x)).im = 0 :=
      star_dotProduct_hermitian_im_zero (hH.add (Matrix.PosDef.one.smul hM_pos).isHermitian) x
    have hnorm_sum : (star x ⬝ᵥ x).re = ∑ i : Fin (n + 2), ‖x i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsq : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
    have hnorm_pos : 0 < ∑ i : Fin (n + 2), ‖x i‖ ^ 2 := by
      have h1 : 0 < star x ⬝ᵥ ((1 : Mat n) *ᵥ x) := Matrix.PosDef.one.dotProduct_mulVec_pos hx
      rw [Matrix.one_mulVec] at h1
      rw [← hnorm_sum]
      exact (Complex.lt_def.mp h1).1
    have hbound : |(star x ⬝ᵥ (H *ᵥ x)).re| ≤
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ‖H i j‖) * (∑ k : Fin (n + 2), ‖x k‖ ^ 2) := by
      have h1 : |(star x ⬝ᵥ (H *ᵥ x)).re| ≤ ‖star x ⬝ᵥ (H *ᵥ x)‖ := Complex.abs_re_le_norm _
      refine le_trans h1 ?_
      have hexp : star x ⬝ᵥ (H *ᵥ x) =
          ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), star (x i) * H i j * x j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rw [hexp, Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
      rw [Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
      simp only [norm_mul, norm_star]
      have hxy : ‖x i‖ * ‖x j‖ ≤ ∑ k : Fin (n + 2), ‖x k‖ ^ 2 := by
        have ham : ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
        have hi : ‖x i‖ ^ 2 ≤ ∑ k : Fin (n + 2), ‖x k‖ ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i)
        have hj : ‖x j‖ ^ 2 ≤ ∑ k : Fin (n + 2), ‖x k‖ ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ j)
        linarith
      calc ‖x i‖ * ‖H i j‖ * ‖x j‖
          = ‖H i j‖ * (‖x i‖ * ‖x j‖) := by ring
        _ ≤ ‖H i j‖ * (∑ k : Fin (n + 2), ‖x k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    have hre : (star x ⬝ᵥ ((H + M • (1 : Mat n)) *ᵥ x)).re =
        (star x ⬝ᵥ (H *ᵥ x)).re + M * ∑ k : Fin (n + 2), ‖x k‖ ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hnorm_sum]
    have hre_pos : 0 < (star x ⬝ᵥ ((H + M • (1 : Mat n)) *ᵥ x)).re := by
      rw [hre]
      have hge : -(∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ‖H i j‖) * (∑ k : Fin (n + 2), ‖x k‖ ^ 2) ≤
          (star x ⬝ᵥ (H *ᵥ x)).re := by
        have := (abs_le.mp hbound).1
        linarith
      have hM_def : M = 1 + ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ‖H i j‖ := rfl
      nlinarith
    exact Complex.lt_def.mpr ⟨hre_pos, hM_im.symm⟩

private lemma spectrum_pos_of_posDef {n : ℕ} {A : Mat n} (hA : A.PosDef) :
    ∀ z ∈ spectrum ℂ A, 0 < z := by
  intro z hz
  rw [spectrum.mem_iff] at hz
  obtain ⟨a, ha_ne, ha_eq⟩ : ∃ a ≠ 0, (algebraMap ℂ (Mat n) z - A) *ᵥ a = 0 := by
    obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp <|
      Matrix.mulVec_injective_iff_isUnit.not.mpr hz
    exact ⟨u - v, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub, huv, sub_self]⟩
  have hAa : A *ᵥ a = z • a := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at ha_eq
    exact ha_eq.symm
  have hposA : 0 < star a ⬝ᵥ (A *ᵥ a) := hA.dotProduct_mulVec_pos ha_ne
  have hpos1 : 0 < star a ⬝ᵥ a := by
    simpa [Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos ha_ne
  rw [hAa, dotProduct_smul, smul_eq_mul] at hposA
  rcases Complex.lt_def.mp hposA with ⟨hA_re, hA_im⟩
  rcases Complex.lt_def.mp hpos1 with ⟨h1_re, h1_im⟩
  simp only [Complex.zero_re, Complex.zero_im] at hA_re hA_im h1_re h1_im
  have hz_im : z.im = 0 := by
    have hmul_im : (z * (star a ⬝ᵥ a)).im = z.re * (star a ⬝ᵥ a).im + z.im * (star a ⬝ᵥ a).re :=
      Complex.mul_im z (star a ⬝ᵥ a)
    rw [← h1_im, mul_zero, zero_add] at hmul_im
    have : z.im * (star a ⬝ᵥ a).re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (ne_of_gt h1_re)
  have hz_re : 0 < z.re := by
    have hmul_re : (z * (star a ⬝ᵥ a)).re = z.re * (star a ⬝ᵥ a).re - z.im * (star a ⬝ᵥ a).im :=
      Complex.mul_re z (star a ⬝ᵥ a)
    rw [← h1_im, mul_zero, sub_zero] at hmul_re
    nlinarith
  exact Complex.lt_def.mpr ⟨hz_re, hz_im.symm⟩

private lemma spectrum_nonempty_of_posDef {n : ℕ} {A : Mat n} (hA : A.PosDef) :
    ∃ z ∈ spectrum ℂ A, z ≠ 0 := by
  let z : ℂ := ((hA.isHermitian.eigenvalues 0 : ℝ) : ℂ)
  let v : Fin (n + 2) → ℂ := ⇑(hA.isHermitian.eigenvectorBasis 0)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖hA.isHermitian.eigenvectorBasis 0‖ = 1 :=
      hA.isHermitian.eigenvectorBasis.orthonormal.1 0
    have hv_zero : hA.isHermitian.eigenvectorBasis 0 = 0 := by
      ext i
      exact congr_fun hv0 i
    rw [hv_zero, norm_zero] at hnorm
    norm_num at hnorm
  have hAv : A *ᵥ v = z • v := by
    simpa [v, z] using hA.isHermitian.mulVec_eigenvectorBasis 0
  have hz_mem : z ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff]
    intro hunit
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have h0 : (algebraMap ℂ (Mat n) z - A) *ᵥ v = (algebraMap ℂ (Mat n) z - A) *ᵥ 0 := by
      rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
    exact hv_ne (hinj h0)
  exact ⟨z, hz_mem, (spectrum_pos_of_posDef hA z hz_mem).ne'⟩

private lemma posDefCone_conditions (n : ℕ) : ConeConditions (posDefCone n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA B hB
    exact hA.add hB
  · intro r hr A hA
    exact hA.smul hr
  · intro A hA
    exact ⟨fun z hz => (spectrum_pos_of_posDef hA z hz).le, spectrum_nonempty_of_posDef hA⟩
  · intro X
    let H1 : Mat n := ((1 / 2 : ℝ) : ℂ) • (X + Xᴴ)
    let H2 : Mat n := (-((1 / 2 : ℝ) : ℂ) * Complex.I) • (X - Xᴴ)
    have hH1 : H1.IsHermitian := by
      change H1ᴴ = H1
      simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, add_comm]
    have hH2 : H2.IsHermitian := by
      change H2ᴴ = H2
      simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_I]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    obtain ⟨M1, hM1_pos, hA⟩ := herm_shift_posDef hH1
    obtain ⟨M2, hM2_pos, hD⟩ := herm_shift_posDef hH2
    refine ⟨H1 + M1 • (1 : Mat n), hA, M1 • (1 : Mat n), Matrix.PosDef.one.smul hM1_pos,
      H2 + M2 • (1 : Mat n), hD, M2 • (1 : Mat n), Matrix.PosDef.one.smul hM2_pos, ?_⟩
    have h1 : (H1 + M1 • (1 : Mat n)) - M1 • (1 : Mat n) = H1 := add_sub_cancel_right _ _
    have h2 : Complex.I • (H2 + M2 • (1 : Mat n)) - Complex.I • (M2 • (1 : Mat n)) =
        Complex.I • H2 := by
      rw [smul_add, add_sub_cancel_right]
    rw [h1, add_sub_assoc, h2]
    ext i j
    simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 2 : ℂ) * (X i j - Xᴴ i j)) * hI2

private lemma posDefCone_ne_conj (n : ℕ) (U : (Mat n)ˣ) :
    posDefCone n ≠
      (fun A : Mat n => (U : Mat n) * A * (↑U⁻¹ : Mat n)) '' referenceCone n := by
  intro heq
  let E0 : Mat n := Matrix.of fun i j => if i = 0 ∧ j = 0 then (1 : ℂ) else 0
  have hE0_psd : E0.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · change E0ᴴ = E0
      ext i j
      simp only [E0, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : i = 0 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (j = 0 ∧ i = 0) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
        simp [h, h']
    · intro x
      have hval : star x ⬝ᵥ (E0 *ᵥ x) = star (x 0) * x 0 := by
        simp only [dotProduct, Matrix.mulVec, E0, Matrix.of_apply, Pi.star_apply]
        rw [Finset.sum_eq_single (0 : Fin (n + 2))]
        · rw [Finset.sum_eq_single (0 : Fin (n + 2))]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          have h0 : ∑ j : Fin (n + 2), (if i = 0 ∧ j = 0 then (1 : ℂ) else 0) * x j = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            simp [hi]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval]
      exact star_mul_self_nonneg (x 0)
  have hE0_ne : E0 ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [E0] at h00
  have hmem : (U : Mat n) * E0 * (↑U⁻¹ : Mat n) ∈ posDefCone n := by
    rw [heq]
    exact ⟨E0, ⟨hE0_psd, hE0_ne⟩, rfl⟩
  let e1 : Fin (n + 2) → ℂ := Pi.single 1 1
  let v : Fin (n + 2) → ℂ := (U : Mat n) *ᵥ e1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have he1 : e1 = 0 := by
      calc e1 = ((1 : Mat n)) *ᵥ e1 := (Matrix.one_mulVec e1).symm
        _ = ((↑U⁻¹ : Mat n) * (U : Mat n)) *ᵥ e1 := by rw [Units.inv_mul]
        _ = (↑U⁻¹ : Mat n) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    have h1 := congr_fun he1 1
    simp [e1] at h1
  have hE0_e1 : E0 *ᵥ e1 = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, E0, Matrix.of_apply, e1, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j = 1
    · subst hj
      have h10 : (1 : Fin (n + 2)) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp [h10]
    · simp [Pi.single_eq_of_ne hj]
  have hAv : ((U : Mat n) * E0 * (↑U⁻¹ : Mat n)) *ᵥ v = 0 := by
    calc ((U : Mat n) * E0 * (↑U⁻¹ : Mat n)) *ᵥ ((U : Mat n) *ᵥ e1)
        = ((U : Mat n) * E0 * ((↑U⁻¹ : Mat n) * (U : Mat n))) *ᵥ e1 := by
            rw [Matrix.mulVec_mulVec, mul_assoc ((U : Mat n) * E0)]
      _ = ((U : Mat n) * E0) *ᵥ e1 := by rw [Units.inv_mul, mul_one]
      _ = (U : Mat n) *ᵥ (E0 *ᵥ e1) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hE0_e1, Matrix.mulVec_zero]
  have hpos := hmem.dotProduct_mulVec_pos hv_ne
  rw [hAv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma main_proof : ∀ n : ℕ, ∃ C : Set (Mat n), ConeConditions C ∧
    ∀ U : (Mat n)ˣ, C ≠
      (fun A : Mat n => (U : Mat n) * A * (↑U⁻¹ : Mat n)) '' referenceCone n :=
  fun n => ⟨posDefCone n, posDefCone_conditions n, posDefCone_ne_conj n⟩

end OMA.S_mo_79461.Proof

theorem OMA.solution : type_of% @OMA.S_mo_79461.main :=
  OMA.S_mo_79461.Proof.main_proof
