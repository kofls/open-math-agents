import OMAStatements.S_mo_353633

/-!
Proof of MathOverflow 353633 (`mo-353633`):
For any vector `x : Fin n → K` over a field `K`, the rank of the Vandermonde
matrix `Matrix.vandermonde x` equals the cardinality of the image `Finset.univ.image x`.
- Upper bound: every row of `vandermonde x` depends only on `x i`, so the row space
  (range of `(vandermonde x)ᵀ.mulVecLin`) is spanned by at most `(univ.image x).card` vectors.
- Lower bound: selecting one index per distinct value yields an `m × m` Vandermonde
  submatrix with nonzero determinant (`Matrix.det_vandermonde`), hence rank `m`.
-/

namespace MO353633
open Matrix Finset

lemma main_proof : ∀ (K : Type) [Field K] [DecidableEq K] (n k : ℕ) (x : Fin n → K),
    (Matrix.vandermonde x).rank = k → (Finset.univ.image x).card = k := by
  intro K _ _ n k x hrank
  rw [← hrank]
  let S : Finset K := Finset.univ.image x
  let m : ℕ := S.card
  have hle : (Matrix.vandermonde x).rank ≤ m := by
    rw [← Matrix.rank_transpose]
    change Module.finrank K (LinearMap.range (Matrix.vandermonde x)ᵀ.mulVecLin) ≤ m
    let f : K → (Fin n → K) := fun a j => a ^ j.val
    have hrange : LinearMap.range (Matrix.vandermonde x)ᵀ.mulVecLin ≤
        Submodule.span K ((S.image f : Finset (Fin n → K)) : Set (Fin n → K)) := by
      rintro _ ⟨v, rfl⟩
      have hsum : (Matrix.vandermonde x)ᵀ.mulVecLin v =
          ∑ i : Fin n, v i • f (x i) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), rfl⟩))
    calc Module.finrank K (LinearMap.range (Matrix.vandermonde x)ᵀ.mulVecLin)
        ≤ Module.finrank K (Submodule.span K ((S.image f : Finset (Fin n → K)) : Set (Fin n → K))) :=
          Submodule.finrank_mono hrange
      _ ≤ (S.image f).card := by simpa using finrank_span_le_card ((S.image f : Finset (Fin n → K)) : Set (Fin n → K))
      _ ≤ S.card := Finset.card_image_le
  have hge : m ≤ (Matrix.vandermonde x).rank := by
    have hm_le : m ≤ n := by
      calc m = (Finset.univ.image x).card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    let e : Fin m ≃ S := (Fintype.equivOfCardEq (by simp [m])).symm
    let y : Fin m → K := fun r => (e r).1
    have hy_inj : Function.Injective y := fun r₁ r₂ h =>
      e.injective (Subtype.ext h)
    have hidx : ∀ r : Fin m, ∃ i : Fin n, x i = y r := fun r => by
      have hm : y r ∈ Finset.univ.image x := (e r).2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact ⟨i, hi⟩
    let idx : Fin m → Fin n := fun r => (hidx r).choose
    have hidx_eq : ∀ r : Fin m, x (idx r) = y r := fun r => (hidx r).choose_spec
    let B : Matrix (Fin m) (Fin m) K :=
      (Matrix.vandermonde x).submatrix idx (Fin.castLE hm_le)
    have hB_eq : B = Matrix.vandermonde y := by
      ext r c
      simp only [B, Matrix.submatrix_apply, Matrix.vandermonde_apply, Fin.val_castLE, hidx_eq]
    have hdet_ne : B.det ≠ 0 := by
      rw [hB_eq, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (fun h => hij (hy_inj h.symm))
    have hB_rank : B.rank = m := by
      rw [Matrix.rank_of_isUnit B (Matrix.isUnit_iff_isUnit_det B |>.mpr (isUnit_iff_ne_zero.mpr hdet_ne))]
      simp
    have hsub : B.rank ≤ (Matrix.vandermonde x).rank := Matrix.rank_submatrix_le _ _ _
    omega
  exact le_antisymm hge hle

end MO353633

theorem OMA.solution : type_of% @OMA.S_mo_353633.main := MO353633.main_proof
