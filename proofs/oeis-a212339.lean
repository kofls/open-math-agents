import OMAStatements.S_oeis_a212339

namespace OMA.S_oeis_a212339

open PowerSeries

private noncomputable def D : PowerSeries ℚ := 1 - X - X ^ 2 - 2 * X ^ 3

private lemma D_eq_mul : D = (1 - 2 * X) * (1 + X + X ^ 2) := by
  unfold D
  ring

private lemma D_mul_mk_shortBranches (f : ℕ → ℚ) :
    D * mk (shortBranches f) = mk f := by
  ext n
  have hD : D * mk (shortBranches f) =
      mk (shortBranches f) - X * mk (shortBranches f) -
        X ^ 2 * mk (shortBranches f) - C (2 : ℚ) * (X ^ 3 * mk (shortBranches f)) := by
    unfold D
    rw [show (2 : PowerSeries ℚ) = C 2 by rfl]
    ring
  rw [hD, map_sub, map_sub, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  match n with
  | 0 =>
    simp [shortBranches]
  | 1 =>
    simp [shortBranches, coeff_succ_X_mul]
  | 2 =>
    simp [shortBranches, coeff_succ_X_mul]
    ring
  | n + 3 =>
    have h2 : 2 ≤ n + 3 := by omega
    have h3 : 3 ≤ n + 3 := by omega
    simp only [h2, h3, ↓reduceIte, coeff_mk, coeff_succ_X_mul]
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega, shortBranches]
    ring

private lemma main_proof :
    (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 * mk a =
      X ^ 4 * (5 + 4 * X + 4 * X ^ 2) := by
  have hzm : D * zeroMarks = 1 := by
    unfold zeroMarks
    rw [D_mul_mk_shortBranches]
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  have ha : D * mk a = markedRoot := by
    unfold a
    rw [D_mul_mk_shortBranches]
    ext n
    simp
  have hkey : D ^ 3 * mk a = X * (1 - D * shortLeft) := by
    calc D ^ 3 * mk a
        = D ^ 2 * (D * mk a) := by ring
      _ = D ^ 2 * markedRoot := by rw [ha]
      _ = X * ((D * zeroMarks - D * shortLeft) * (D * zeroMarks)) := by
            unfold markedRoot; ring
      _ = X * ((1 - D * shortLeft) * 1) := by rw [hzm]
      _ = X * (1 - D * shortLeft) := by ring
  have hD3 : (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 = D ^ 3 := by
    rw [D_eq_mul]; ring
  rw [hD3, hkey]
  unfold D shortLeft
  ring

end OMA.S_oeis_a212339

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main :=
  OMA.S_oeis_a212339.main_proof
