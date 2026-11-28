import OMAStatements.S_mo_161728

/-!
Proof of MathOverflow 161728 (`mo-161728`):
For `d × d` row-stochastic matrices `M` and `seq n` with elementwise sup-norm distance
`‖seq n - M‖ ≤ α^n` (`0 < α < 1`):
1. Powers of row-stochastic matrices are row-stochastic.
2. For row-stochastic `P, Q` and any `E`, `‖P * E‖ ≤ ‖E‖` and `‖E * Q‖ ≤ d * ‖E‖`.
3. By telescoping `A^n - B^n = ∑_{k < n} A^k * (A - B) * B^(n - 1 - k)`,
   `‖(seq n)^n - M^n‖ ≤ n * d * ‖seq n - M‖ ≤ d * n * α^n → 0`.
-/

namespace MO161728

open Finset Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise

private lemma rowStochastic_one {d : ℕ} : OMA.S_mo_161728.RowStochastic (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

private lemma rowStochastic_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : OMA.S_mo_161728.RowStochastic A) (hB : OMA.S_mo_161728.RowStochastic B) :
    OMA.S_mo_161728.RowStochastic (A * B) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j))
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.2, mul_one]
    exact hA.2 i

private lemma rowStochastic_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : OMA.S_mo_161728.RowStochastic A) (k : ℕ) :
    OMA.S_mo_161728.RowStochastic (A ^ k) := by
  induction k with
  | zero => exact rowStochastic_one
  | succ m ih => rw [pow_succ]; exact rowStochastic_mul ih hA

private lemma rowStochastic_entry_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : OMA.S_mo_161728.RowStochastic A) (i j : Fin d) : A i j ≤ 1 := by
  rw [← hA.2 i]
  exact Finset.single_le_sum (fun k _ => hA.1 i k) (Finset.mem_univ j)

private lemma norm_mul_left_stochastic {d : ℕ} {P E : Matrix (Fin d) (Fin d) ℝ}
    (hP : OMA.S_mo_161728.RowStochastic P) : ‖P * E‖ ≤ ‖E‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg E)]
  intro i j
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin d, P i k * E k j‖
      ≤ ∑ k : Fin d, ‖P i k * E k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin d, P i k * ‖E k j‖ := by
        congr 1; ext k; rw [norm_mul, Real.norm_of_nonneg (hP.1 i k)]
    _ ≤ ∑ k : Fin d, P i k * ‖E‖ :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm E) (hP.1 i k))
    _ = (∑ k : Fin d, P i k) * ‖E‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖E‖ := by rw [hP.2 i, one_mul]

private lemma norm_mul_right_stochastic {d : ℕ} {E Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : OMA.S_mo_161728.RowStochastic Q) : ‖E * Q‖ ≤ (d : ℝ) * ‖E‖ := by
  rw [Matrix.norm_le_iff (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg E))]
  intro i j
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin d, E i k * Q k j‖
      ≤ ∑ k : Fin d, ‖E i k * Q k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin d, ‖E i k‖ * Q k j := by
        congr 1; ext k; rw [norm_mul, Real.norm_of_nonneg (hQ.1 k j)]
    _ ≤ ∑ _k : Fin d, ‖E‖ := by
        apply Finset.sum_le_sum
        intro k _
        calc ‖E i k‖ * Q k j ≤ ‖E‖ * 1 :=
              mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm E) (rowStochastic_entry_le_one hQ k j)
                (hQ.1 k j) (norm_nonneg E)
          _ = ‖E‖ := mul_one _
    _ = (d : ℝ) * ‖E‖ := by simp

private lemma pow_sub_pow_bound {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : OMA.S_mo_161728.RowStochastic A) (hB : OMA.S_mo_161728.RowStochastic B) (n : ℕ) :
    ‖A ^ n - B ^ n‖ ≤ (n : ℝ) * (d : ℝ) * ‖A - B‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : A ^ (m + 1) - B ^ (m + 1) =
        A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have h1 : ‖A * (A ^ m - B ^ m)‖ ≤ ‖A ^ m - B ^ m‖ := norm_mul_left_stochastic hA
    have h2 : ‖(A - B) * B ^ m‖ ≤ (d : ℝ) * ‖A - B‖ :=
      norm_mul_right_stochastic (rowStochastic_pow hB m)
    have htri : ‖A * (A ^ m - B ^ m) + (A - B) * B ^ m‖ ≤
        ‖A * (A ^ m - B ^ m)‖ + ‖(A - B) * B ^ m‖ := norm_add_le _ _
    push_cast
    linarith

theorem main : ∀ (d : ℕ) (α : ℝ), 0 < α → α < 1 →
    ∀ (M : OMA.S_mo_161728.RealMatrix d) (seq : ℕ → OMA.S_mo_161728.RealMatrix d),
      OMA.S_mo_161728.RowStochastic M →
      (∀ n, OMA.S_mo_161728.RowStochastic (seq n)) →
      (∀ n, ‖seq n - M‖ ≤ α ^ n) →
      Tendsto (fun n => ‖seq n ^ n - M ^ n‖) atTop (𝓝 0) := by
  intro d α hα0 hα1 M seq hM hseq hdist
  have hbound : ∀ n : ℕ, ‖seq n ^ n - M ^ n‖ ≤ (d : ℝ) * ((n : ℝ) * α ^ n) := by
    intro n
    have h1 := pow_sub_pow_bound (hseq n) hM n
    have h2 : (n : ℝ) * (d : ℝ) * ‖seq n - M‖ ≤ (n : ℝ) * (d : ℝ) * α ^ n :=
      mul_le_mul_of_nonneg_left (hdist n) (by positivity)
    linarith
  have htend_rhs : Tendsto (fun n : ℕ => (d : ℝ) * ((n : ℝ) * α ^ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) * α ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hα0.le hα1
    simpa using hpow.const_mul (d : ℝ)
  exact squeeze_zero (fun n => norm_nonneg _) hbound htend_rhs

end MO161728

theorem OMA.solution : type_of% @OMA.S_mo_161728.main := MO161728.main
