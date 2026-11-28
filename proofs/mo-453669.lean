import OMAStatements.S_mo_453669

open Matrix

namespace OMA.S_mo_453669.Proof

private noncomputable def v0 : Fin 4 → Fin 2 → ℂ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![(3 : ℂ) / 5, (4 : ℂ) / 5]
  | 3 => ![(3 : ℂ) / 5, (4 : ℂ) / 5 * Complex.I]

private lemma v0_unit (i : Fin 4) : star (v0 i) ⬝ᵥ v0 i = 1 := by
  fin_cases i
  · simp [v0, dotProduct, Fin.sum_univ_two]
  · simp [v0, dotProduct, Fin.sum_univ_two]
  · simp only [v0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_ofNat]
    norm_num
  · simp only [v0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_mul', star_div₀, star_ofNat,
      Complex.star_def, map_div₀, map_mul, map_ofNat, Complex.conj_I]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-16 / 25 : ℂ) * hI

private lemma trace_conjTranspose_mul_self_eq_zero {N : ℕ} (D : Mat N)
    (h : (Dᴴ * D).trace = 0) : D = 0 := by
  have hre : (∑ i : Fin N, ∑ j : Fin N, ‖D j i‖ ^ 2) = 0 := by
    have htr : (Dᴴ * D).trace = ∑ i : Fin N, ∑ j : Fin N, ((‖D j i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htr] at h
    have hre' := congrArg Complex.re h
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre'
    exact hre'
  ext j i
  have hsum_i : (∑ j' : Fin N, ‖D j' i‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => sq_nonneg _))).mp hre i (Finset.mem_univ i)
  have hsq : ‖D j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hsum_i j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma linear_comb_zero {N : ℕ} (hN : 0 < N)
    (U : Fin 4 → Matrix.unitaryGroup (Fin N) ℂ)
    (hinner : ∀ i j, (((U i : Mat N)ᴴ * (U j : Mat N)).trace / (N : ℂ)) = star (v0 i) ⬝ᵥ v0 j)
    (k : Fin 4) (a b : ℂ) (hv : v0 k = a • v0 0 + b • v0 1) :
    (U k : Mat N) = a • (U 0 : Mat N) + b • (U 1 : Mat N) := by
  set D : Mat N := (U k : Mat N) - a • (U 0 : Mat N) - b • (U 1 : Mat N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htr_eq : ∀ i j : Fin 4, ((U i : Mat N)ᴴ * (U j : Mat N)).trace =
      (N : ℂ) * (star (v0 i) ⬝ᵥ v0 j) := by
    intro i j
    have h1 := hinner i j
    rw [div_eq_iff hN_ne] at h1
    rw [h1, mul_comm]
  have hD_tr : (Dᴴ * D).trace = 0 := by
    have hexp : Dᴴ * D =
        (U k : Mat N)ᴴ * (U k : Mat N) -
        a • ((U k : Mat N)ᴴ * (U 0 : Mat N)) -
        b • ((U k : Mat N)ᴴ * (U 1 : Mat N)) -
        star a • ((U 0 : Mat N)ᴴ * (U k : Mat N)) +
        (star a * a) • ((U 0 : Mat N)ᴴ * (U 0 : Mat N)) +
        (star a * b) • ((U 0 : Mat N)ᴴ * (U 1 : Mat N)) -
        star b • ((U 1 : Mat N)ᴴ * (U k : Mat N)) +
        (star b * a) • ((U 1 : Mat N)ᴴ * (U 0 : Mat N)) +
        (star b * b) • ((U 1 : Mat N)ᴴ * (U 1 : Mat N)) := by
      dsimp only [D]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm a (star a), mul_comm a (star b), mul_comm b (star a), mul_comm b (star b)]
      abel
    rw [hexp]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_eq]
    have hdot : ∀ i : Fin 4, star (v0 i) ⬝ᵥ v0 k =
        a * (star (v0 i) ⬝ᵥ v0 0) + b * (star (v0 i) ⬝ᵥ v0 1) := by
      intro i
      rw [hv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hdot_l : ∀ j : Fin 4, star (v0 k) ⬝ᵥ v0 j =
        star a * (star (v0 0) ⬝ᵥ v0 j) + star b * (star (v0 1) ⬝ᵥ v0 j) := by
      intro j
      rw [hv, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
    rw [hdot k, hdot 0, hdot 1, hdot_l 0, hdot_l 1]
    ring
  have hD0 := trace_conjTranspose_mul_self_eq_zero D hD_tr
  exact sub_eq_zero.mp (by simpa [D, sub_sub] using hD0)

private lemma main_proof : ∃ v : Fin 4 → Fin 2 → ℂ,
    (∀ i, star (v i) ⬝ᵥ v i = 1) ∧ ∀ N : ℕ, 0 < N →
      ¬ ∃ U : Fin 4 → Matrix.unitaryGroup (Fin N) ℂ, ∀ i j,
        (((U i : Mat N)ᴴ * (U j : Mat N)).trace / (N : ℂ)) = star (v i) ⬝ᵥ v j := by
  refine ⟨v0, v0_unit, fun N hN ⟨U, hinner⟩ => ?_⟩
  have hv2 : v0 2 = ((3 : ℂ) / 5) • v0 0 + ((4 : ℂ) / 5) • v0 1 := by
    ext i; fin_cases i <;> simp [v0]
  have hv3 : v0 3 = ((3 : ℂ) / 5) • v0 0 + ((4 : ℂ) / 5 * Complex.I) • v0 1 := by
    ext i; fin_cases i <;> simp [v0]
  have hU2 : (U 2 : Mat N) = ((3 : ℂ) / 5) • (U 0 : Mat N) + ((4 : ℂ) / 5) • (U 1 : Mat N) :=
    linear_comb_zero hN U hinner 2 ((3 : ℂ) / 5) ((4 : ℂ) / 5) hv2
  have hU3 : (U 3 : Mat N) =
      ((3 : ℂ) / 5) • (U 0 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • (U 1 : Mat N) :=
    linear_comb_zero hN U hinner 3 ((3 : ℂ) / 5) ((4 : ℂ) / 5 * Complex.I) hv3
  set W : Mat N := (U 0 : Mat N)ᴴ * (U 1 : Mat N)
  have hU_unit : ∀ i : Fin 4, (U i : Mat N)ᴴ * (U i : Mat N) = 1 := fun i =>
    Unitary.star_mul_self_of_mem (U i).2
  have hU0_mul : (U 0 : Mat N) * (U 0 : Mat N)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (U 0).2
  have hW_unit : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U 0 : Mat N), hU0_mul, Matrix.one_mul, hU_unit 1]
  have hW2 : (U 0 : Mat N)ᴴ * (U 2 : Mat N) = ((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5) • W := by
    rw [hU2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hU_unit 0]
  have hW3 : (U 0 : Mat N)ᴴ * (U 3 : Mat N) =
      ((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • W := by
    rw [hU3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hU_unit 0]
  have hW2_unit : (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5) • W)ᴴ *
      (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5) • W) = 1 := by
    rw [← hW2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U 0 : Mat N), hU0_mul, Matrix.one_mul, hU_unit 2]
  have hW3_unit : (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • W)ᴴ *
      (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • W) = 1 := by
    rw [← hW3, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U 0 : Mat N), hU0_mul, Matrix.one_mul, hU_unit 3]
  have hadd0 : W + Wᴴ = 0 := by
    have h1 : (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5) • W)ᴴ *
        (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5) • W) =
        (1 : Mat N) + ((12 : ℂ) / 25) • (W + Wᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hW_unit, smul_smul, star_div₀, star_ofNat]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1] at hW2_unit
    have h2 : ((12 : ℂ) / 25) • (W + Wᴴ) = 0 := by
      have := congrArg (fun M : Mat N => M - 1) hW2_unit
      simpa using this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsub0 : W - Wᴴ = 0 := by
    have h1 : (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • W)ᴴ *
        (((3 : ℂ) / 5) • (1 : Mat N) + ((4 : ℂ) / 5 * Complex.I) • W) =
        (1 : Mat N) + ((12 : ℂ) / 25 * Complex.I) • (W - Wᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hW_unit, smul_smul, star_mul', star_div₀, star_ofNat, Complex.star_def, Complex.conj_I]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(16 / 25 : ℂ) * (1 : Mat N) i j) * hI
    rw [h1] at hW3_unit
    have h2 : ((12 : ℂ) / 25 * Complex.I) • (W - Wᴴ) = 0 := by
      have := congrArg (fun M : Mat N => M - 1) hW3_unit
      simpa using this
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hW0 : W = 0 := by
    ext i j
    have ha := congr_fun (congr_fun hadd0 i) j
    have hs := congr_fun (congr_fun hsub0 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at ha hs ⊢
    linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hs
  rw [hW0, Matrix.mul_zero] at hW_unit
  have h01 := congr_fun (congr_fun hW_unit ⟨0, hN⟩) ⟨0, hN⟩
  simp at h01

end OMA.S_mo_453669.Proof

theorem OMA.solution : type_of% @OMA.S_mo_453669.main :=
  OMA.S_mo_453669.Proof.main_proof
