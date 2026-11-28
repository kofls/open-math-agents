import OMAStatements.S_mo_297709

/-!
Disproof of MathOverflow 297709 (`mo-297709`):
Take `n = 2` and the rank-1 positive semidefinite matrix
`M = !![1, 1/2; 1/2, 1/4] = v v^*` with `v = ![1, 1/2]`.
1. `M ≠ 0` and `M ∈ BoundedDiagonalPSD 2` (`M 0 0 = 1 ≤ 1`, `M 1 1 = 1/4 ≤ 1`).
2. `M` is an extreme point of `BoundedDiagonalPSD 2`: if `M = (1 - t) • A + t • B` with
   `A, B ∈ BoundedDiagonalPSD 2`, `0 < t < 1`, testing the null vector `u = ![1, -2]`
   forces `u^* A u = 0` and `u^* B u = 0`, hence `A = (A 0 0).re • M` and `B = (B 0 0).re • M`.
   Then `1 = (M 0 0).re = (1 - t) * (A 0 0).re + t * (B 0 0).re` with `(A 0 0).re, (B 0 0).re ≤ 1`
   forces `(A 0 0).re = 1`, hence `A = M`.
3. Yet `M 1 1 = 1/4`, which is neither `0` nor `1`.
-/

namespace MO297709

open Set Matrix
open scoped ComplexOrder

private noncomputable def M0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 4 : ℂ)]

private lemma M0_ne_zero : M0 ≠ 0 := by
  intro h
  have h00 : M0 0 0 = 0 := by rw [h]; rfl
  norm_num [M0] at h00

private lemma M0_herm : M0.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M0, conjTranspose_apply]

private lemma M0_psd : M0.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨M0_herm, fun x => ?_⟩
  have hcalc : star x ⬝ᵥ M0 *ᵥ x =
      star (x 0 + (1 / 2 : ℂ) * x 1) * (x 0 + (1 / 2 : ℂ) * x 1) := by
    simp [dotProduct, mulVec, M0, Fin.sum_univ_two]
    ring
  rw [hcalc]
  exact star_mul_self_nonneg _

private lemma M0_mem : M0 ∈ OMA.S_mo_297709.BoundedDiagonalPSD 2 := by
  refine ⟨M0_psd, fun i => ?_⟩
  fin_cases i <;> norm_num [M0]

/-- For a 2x2 complex PSD matrix `A`, if `u^* A u = 0` for `u = ![1, -2]`, then
`A = (A 0 0).re • M0`. -/
private lemma psd_eq_smul_M0 (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef)
    (hnull : star (![(1 : ℂ), -2]) ⬝ᵥ A *ᵥ ![(1 : ℂ), -2] = 0) :
    A = ((A 0 0).re : ℝ) • M0 := by
  have hAdot : ∀ x : Fin 2 → ℂ, 0 ≤ star x ⬝ᵥ A *ᵥ x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have h10 : A 1 0 = star (A 0 1) := by
    have := congrFun (congrFun hA.isHermitian 1) 0
    simpa [conjTranspose_apply] using this.symm
  have h00_im : (A 0 0).im = 0 := by
    have := congrFun (congrFun hA.isHermitian 0) 0
    have hre : star (A 0 0) = A 0 0 := by simpa [conjTranspose_apply] using this
    exact Complex.conj_eq_iff_im.mp hre
  have hAu_zero : ∀ w : Fin 2 → ℂ, (star w ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]).re = 0 := by
    intro w
    let u : Fin 2 → ℂ := ![(1 : ℂ), -2]
    have hlin : ∀ t : ℝ, 0 ≤ (star (u + (t : ℂ) • w) ⬝ᵥ A *ᵥ (u + (t : ℂ) • w)).re := by
      intro t
      exact (Complex.le_def.mp (hAdot (u + (t : ℂ) • w))).1
    have hexp : ∀ t : ℝ,
        (star (u + (t : ℂ) • w) ⬝ᵥ A *ᵥ (u + (t : ℂ) • w)).re =
          2 * t * (star w ⬝ᵥ A *ᵥ u).re + t ^ 2 * (star w ⬝ᵥ A *ᵥ w).re := by
      intro t
      have hsym : star u ⬝ᵥ A *ᵥ w = star (star w ⬝ᵥ A *ᵥ u) := by
        calc star u ⬝ᵥ A *ᵥ w = star u ⬝ᵥ Aᴴ *ᵥ w := by rw [hA.isHermitian]
          _ = star (star w ⬝ᵥ A *ᵥ u) := by
            simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
              star_add, star_mul, star_star]
            ring
      have hquad : star (u + (t : ℂ) • w) ⬝ᵥ A *ᵥ (u + (t : ℂ) • w) =
          (star u ⬝ᵥ A *ᵥ u) + (t : ℂ) * (star u ⬝ᵥ A *ᵥ w + star w ⬝ᵥ A *ᵥ u) +
          ((t : ℂ) ^ 2) * (star w ⬝ᵥ A *ᵥ w) := by
        simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
          star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two]
        ring
      rw [hquad, hnull, zero_add, hsym]
      set z : ℂ := star w ⬝ᵥ A *ᵥ u
      have hadd : (star z + z).re = 2 * z.re := by
        simp [Complex.add_re]; ring
      have hadd_im : (star z + z).im = 0 := by
        simp [Complex.add_im]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hadd, sq, Complex.mul_im, add_zero]
      ring
    set b := (star w ⬝ᵥ A *ᵥ u).re
    set c := (star w ⬝ᵥ A *ᵥ w).re
    by_contra hb
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c := fun t => by
      rw [← hexp t]; exact hlin t
    by_cases hc : c ≤ 0
    · have h1 := hq (-b)
      have h2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith
    · have hcpos : 0 < c := not_le.mp hc
      have h1 := hq (-b / c)
      have h2 : 2 * (-b / c) * b + (-b / c) ^ 2 * c = -(b ^ 2 / c) := by
        field_simp [hcpos.ne']; ring
      rw [h2] at h1
      have h3 : 0 < b ^ 2 / c := div_pos (sq_pos_of_ne_zero hb) hcpos
      linarith
  have hAu0 : (A *ᵥ ![(1 : ℂ), -2]) 0 = 0 := by
    apply Complex.ext
    · have h1 := hAu_zero ![(1 : ℂ), 0]
      simpa [dotProduct, Fin.sum_univ_two] using h1
    · have h2 := hAu_zero ![Complex.I, 0]
      have hcalc : (star ![Complex.I, (0 : ℂ)] ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]).re =
          ((A *ᵥ ![(1 : ℂ), -2]) 0).im := by
        simp [dotProduct, Fin.sum_univ_two]
      simpa using hcalc.symm.trans h2
  have hAu1 : (A *ᵥ ![(1 : ℂ), -2]) 1 = 0 := by
    apply Complex.ext
    · have h1 := hAu_zero ![0, (1 : ℂ)]
      simpa [dotProduct, Fin.sum_univ_two] using h1
    · have h2 := hAu_zero ![0, Complex.I]
      have hcalc : (star ![(0 : ℂ), Complex.I] ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]).re =
          ((A *ᵥ ![(1 : ℂ), -2]) 1).im := by
        simp [dotProduct, Fin.sum_univ_two]
      simpa using hcalc.symm.trans h2
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hAu0 hAu1
  have h00_eq : A 0 0 = ((A 0 0).re : ℂ) := by
    apply Complex.ext <;> simp [h00_im]
  have h01_eq : A 0 1 = ((A 0 0).re : ℂ) * (1 / 2 : ℂ) := by
    rw [← h00_eq]
    linear_combination -((1 / 2 : ℂ) * hAu0)
  have h10_eq : A 1 0 = ((A 0 0).re : ℂ) * (1 / 2 : ℂ) := by
    rw [h10, h01_eq]
    simp
  have h11_eq : A 1 1 = ((A 0 0).re : ℂ) * (1 / 4 : ℂ) := by
    linear_combination -((1 / 2 : ℂ) * hAu1) + (1 / 2 : ℂ) * h10_eq
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0 = ((A 0 0).re : ℂ) * M0 0 0
    simp only [M0, Matrix.of_apply, Matrix.cons_val_zero, mul_one]; exact h00_eq
  · change A 0 1 = ((A 0 0).re : ℂ) * M0 0 1
    simp only [M0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; exact h01_eq
  · change A 1 0 = ((A 0 0).re : ℂ) * M0 1 0
    simp only [M0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; exact h10_eq
  · change A 1 1 = ((A 0 0).re : ℂ) * M0 1 1
    simp only [M0, Matrix.of_apply, Matrix.cons_val_one]; exact h11_eq

private lemma M0_extreme : M0 ∈ (OMA.S_mo_297709.BoundedDiagonalPSD 2).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨M0_mem, fun A hA B hB hseg => ?_⟩
  rw [openSegment_eq_image'] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg
  have hcomb' : (1 - t) • A + t • B = M0 := by
    rw [← hcomb]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hnull_M0 : star (![(1 : ℂ), -2]) ⬝ᵥ M0 *ᵥ ![(1 : ℂ), -2] = 0 := by
    simp [dotProduct, mulVec, M0, Fin.sum_univ_two]
    ring
  have hcomb_val : star (![(1 : ℂ), -2]) ⬝ᵥ M0 *ᵥ ![(1 : ℂ), -2] =
      ((1 - t : ℝ) : ℂ) * (star (![(1 : ℂ), -2]) ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]) +
      (t : ℂ) * (star (![(1 : ℂ), -2]) ⬝ᵥ B *ᵥ ![(1 : ℂ), -2]) := by
    rw [← hcomb']
    simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Fin.sum_univ_two]
    ring
  have hcomb_re :
      (star (![(1 : ℂ), -2]) ⬝ᵥ M0 *ᵥ ![(1 : ℂ), -2]).re =
        (1 - t) * (star (![(1 : ℂ), -2]) ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]).re +
        t * (star (![(1 : ℂ), -2]) ⬝ᵥ B *ᵥ ![(1 : ℂ), -2]).re := by
    rw [hcomb_val]
    simp
  rw [hnull_M0, Complex.zero_re] at hcomb_re
  have hA_nn := Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.1).2 ![(1 : ℂ), -2])
  have hB_nn := Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.1).2 ![(1 : ℂ), -2])
  rw [Complex.zero_re] at hA_nn hB_nn
  have hA_re0 : (star (![(1 : ℂ), -2]) ⬝ᵥ A *ᵥ ![(1 : ℂ), -2]).re = 0 := by nlinarith
  have hA_null : star (![(1 : ℂ), -2]) ⬝ᵥ A *ᵥ ![(1 : ℂ), -2] = 0 := by
    apply Complex.ext
    · exact hA_re0
    · simpa using hA_nn.2.symm
  have hA_eq := psd_eq_smul_M0 A hA.1 hA_null
  have h00_comb : (M0 0 0).re = (1 - t) * (A 0 0).re + t * (B 0 0).re := by
    have := congrFun (congrFun hcomb' 0) 0
    have hre := congrArg Complex.re this
    simpa [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] using hre.symm
  have hM0_00 : (M0 0 0).re = 1 := by norm_num [M0]
  have hA_le : (A 0 0).re ≤ 1 := hA.2 0
  have hB_le : (B 0 0).re ≤ 1 := hB.2 0
  have hA_1 : (A 0 0).re = 1 := by nlinarith
  rw [hA_eq, hA_1, one_smul]

lemma disproof : ¬ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    M ≠ 0 → M ∈ (OMA.S_mo_297709.BoundedDiagonalPSD n).extremePoints ℝ →
    ∀ i, M i i = 0 ∨ M i i = 1) := by
  intro H
  have h := H 2 M0 M0_ne_zero M0_extreme 1
  norm_num [M0] at h

end MO297709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297709.main) := MO297709.disproof
