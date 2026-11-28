import OMAStatements.S_mo_208955

/-!
Proof of MathOverflow 208955 (`mo-208955`):
For `n > 0` and `a : Fin n → ℝ` with `a j ≥ 0`, the L2 operator norm of the
row-circulant matrix `RowCirculant a` equals `∑ j, a j`.
- Upper bound: `RowCirculant a = ∑ k, (a k : ℂ) • P_k`, where each cyclic shift
  permutation matrix `P_k` is an isometry on `EuclideanSpace ℂ (Fin n)` (hence `‖P_k‖ ≤ 1`),
  so by the triangle inequality `‖RowCirculant a‖ ≤ ∑ k, a k`.
- Lower bound: The all-ones vector `v` satisfies `(RowCirculant a) *ᵥ v = (∑ k, a k) • v`,
  and `‖v‖ > 0` since `n > 0`, giving `∑ k, a k ≤ ‖RowCirculant a‖`.
-/

namespace MO208955

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

private def shiftMat {n : ℕ} (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j - i = k then 1 else 0

private lemma rowCirculant_eq_sum {n : ℕ} (a : Fin n → ℝ) :
    OMA.S_mo_208955.RowCirculant a = ∑ k : Fin n, (a k : ℂ) • shiftMat k := by
  ext i j
  simp only [OMA.S_mo_208955.RowCirculant, shiftMat, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma shiftMat_norm_le_one {n : ℕ} [NeZero n] (k : Fin n) : ‖shiftMat k‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hmul : ∀ i : Fin n, (shiftMat k *ᵥ x.ofLp) i = x.ofLp (i + k) := by
    intro i
    simp only [mulVec, dotProduct, shiftMat, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (i + k)]
    · rw [if_pos (add_sub_cancel_left i k)]
    · intro j _ hj
      rw [if_neg]
      intro hsub
      exact hj (eq_add_of_sub_eq' hsub).symm.symm
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hnorm : ‖((toEuclideanLin (𝕜 := ℂ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap (shiftMat k)) x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hcomp : ∀ i : Fin n,
        (((toEuclideanLin (𝕜 := ℂ) (m := Fin n) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap (shiftMat k)) x).ofLp i = x.ofLp (i + k) := by
      intro i
      simpa [Matrix.toLpLin_apply] using hmul i
    simp_rw [hcomp]
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)
  exact le_of_eq hnorm

theorem main : ∀ (n : ℕ), 0 < n →
    ∀ a : Fin n → ℝ, (∀ j, 0 ≤ a j) →
      ‖OMA.S_mo_208955.RowCirculant a‖ = ∑ j, a j := by
  intro n hn a ha
  haveI : NeZero n := ⟨hn.ne'⟩
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, a j := Finset.sum_nonneg (fun j _ => ha j)
  apply le_antisymm
  · rw [rowCirculant_eq_sum]
    calc ‖∑ k : Fin n, (a k : ℂ) • shiftMat k‖
        ≤ ∑ k : Fin n, ‖(a k : ℂ) • shiftMat k‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, ‖(a k : ℂ)‖ * ‖shiftMat k‖ := by
          congr 1; ext k; exact norm_smul (a k : ℂ) (shiftMat k)
      _ ≤ ∑ k : Fin n, a k := by
          apply Finset.sum_le_sum
          intro k _
          have hnorm_ak : ‖(a k : ℂ)‖ = a k := by
            rw [Complex.norm_real, Real.norm_of_nonneg (ha k)]
          rw [hnorm_ak]
          exact mul_le_of_le_one_right (ha k) (shiftMat_norm_le_one k)
  · let v : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm (fun _ => 1)
    have hv_ofLp : v.ofLp = fun _ => (1 : ℂ) := rfl
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : v.ofLp ⟨0, hn⟩ = 0 := by rw [h0]; rfl
      rw [hv_ofLp] at h1
      exact one_ne_zero h1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hmv : OMA.S_mo_208955.RowCirculant a *ᵥ v.ofLp =
        fun _ => ((∑ k : Fin n, a k : ℝ) : ℂ) := by
      ext i
      rw [hv_ofLp]
      simp only [mulVec, dotProduct, OMA.S_mo_208955.RowCirculant, mul_one, Complex.ofReal_sum]
      exact Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
    have hbound := Matrix.l2_opNorm_mulVec (OMA.S_mo_208955.RowCirculant a) v
    have hsmul : (EuclideanSpace.equiv (Fin n) ℂ).symm
        (OMA.S_mo_208955.RowCirculant a *ᵥ v.ofLp) =
        ((∑ k : Fin n, a k : ℝ) : ℂ) • v := by
      ext i
      change (OMA.S_mo_208955.RowCirculant a *ᵥ v.ofLp) i = ((∑ k : Fin n, a k : ℝ) : ℂ) * v.ofLp i
      rw [hmv, hv_ofLp, mul_one]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg] at hbound
    exact le_of_mul_le_mul_right hbound hv_pos

end MO208955

theorem OMA.solution : type_of% @OMA.S_mo_208955.main := MO208955.main
