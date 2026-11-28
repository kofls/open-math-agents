import OMAStatements.S_oeis_a080894
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

namespace OMA.P_oeis_a080894

open OMA.S_oeis_a080894 PowerSeries

private lemma d_mul (f g : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f * g) =
      PowerSeries.derivative ℚ f * g + f * PowerSeries.derivative ℚ g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma deriv_X_pow (k : ℕ) :
    PowerSeries.derivative ℚ (PowerSeries.X ^ k : PowerSeries ℚ) =
      (k : PowerSeries ℚ) * PowerSeries.X ^ (k - 1) := by
  induction k with
  | zero => simp [PowerSeries.derivative_one]
  | succ k ih =>
    rw [pow_succ, d_mul, PowerSeries.derivative_X, ih]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show (PowerSeries.X : PowerSeries ℚ) ^ (k' + 1) = PowerSeries.X ^ k' * PowerSeries.X by rw [pow_succ]]
      ring

private lemma coeff_deriv_iter2 (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F)) =
      PowerSeries.coeff (m + 2) F * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  push_cast
  ring

private lemma coeff_deriv_iter3 (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F))) =
      PowerSeries.coeff (m + 3) F * ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_derivative, coeff_deriv_iter2]
  have h3 : m + 1 + 2 = m + 3 := by omega
  rw [h3]
  push_cast
  ring

private lemma ode_holds (M : PowerSeries ℚ) (hM : M = 1 + PowerSeries.X * M + PowerSeries.X ^ 2 * M ^ 2) :
    let F := (PowerSeries.exp ℚ).subst (PowerSeries.X * M)
    let F1 := PowerSeries.derivative ℚ F
    let F2 := PowerSeries.derivative ℚ F1
    let F3 := PowerSeries.derivative ℚ F2
    (-2 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 5) * F3 +
      (-2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + 26 * PowerSeries.X ^ 3 + 39 * PowerSeries.X ^ 4) * F2 +
      (1 + 4 * PowerSeries.X + 27 * PowerSeries.X ^ 2 + 42 * PowerSeries.X ^ 3) * F1 - F = 0 := by
  dsimp only
  set F : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (PowerSeries.X * M)
  set W : PowerSeries ℚ := PowerSeries.derivative ℚ (PowerSeries.X * M)
  set W1 : PowerSeries ℚ := PowerSeries.derivative ℚ W
  set W2 : PowerSeries ℚ := PowerSeries.derivative ℚ W1
  set M1 : PowerSeries ℚ := PowerSeries.derivative ℚ M
  set X : PowerSeries ℚ := PowerSeries.X
  set D : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2
  have hE : X ^ 2 * M ^ 2 + (X - 1) * M + 1 = 0 := by
    linear_combination -hM
  have hsubst : PowerSeries.HasSubst (X * M) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    dsimp only [X]
    have hX0 : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℚ) = 0 :=
      PowerSeries.constantCoeff_X
    rw [map_mul, hX0, zero_mul]
  have hF1 : PowerSeries.derivative ℚ F = W * F := by
    dsimp only [F, W, X]
    rw [PowerSeries.derivative_subst hsubst, PowerSeries.derivative_exp ℚ, mul_comm]
  have hF2 : PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F) = (W1 + W ^ 2) * F := by
    rw [hF1, d_mul, hF1]
    dsimp only [W1]; ring
  have hF3 : PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ F)) =
      (W2 + 3 * W * W1 + W ^ 3) * F := by
    rw [hF2, d_mul, map_add, PowerSeries.derivative_pow, hF1]
    dsimp only [W2, W1]; ring
  have hW_eq : W = M + X * M1 := by
    dsimp only [W, M1, X]
    rw [d_mul, PowerSeries.derivative_X, one_mul]
  have hM1_eq : (1 - X - 2 * X ^ 2 * M) * M1 = M + 2 * X * M ^ 2 := by
    have hd := congrArg (PowerSeries.derivative ℚ) hM
    have hX2 : PowerSeries.derivative ℚ (X ^ 2) = 2 * X := by simpa [X] using deriv_X_pow 2
    have hM2 : PowerSeries.derivative ℚ (M ^ 2) = 2 * M * M1 := by
      rw [sq, d_mul]; dsimp only [M1]; ring
    rw [map_add, map_add, PowerSeries.derivative_one, zero_add, d_mul, PowerSeries.derivative_X,
      one_mul, d_mul, hX2, hM2] at hd
    dsimp only [M1, X] at hd ⊢
    linear_combination hd
  have hDW : D * W = 2 - (1 - X) * M := by
    have h1 : (1 - X - 2 * X ^ 2 * M) * W = M := by
      linear_combination (1 - X - 2 * X ^ 2 * M) * hW_eq + X * hM1_eq
    have h2 : (1 - X - 2 * X ^ 2 * M) ^ 2 = D := by
      dsimp only [D]; linear_combination 4 * X ^ 2 * hE
    calc
      D * W = (1 - X - 2 * X ^ 2 * M) * ((1 - X - 2 * X ^ 2 * M) * W) := by
        rw [← mul_assoc, ← sq, h2]
      _ = (1 - X - 2 * X ^ 2 * M) * M := by rw [h1]
      _ = 2 - (1 - X) * M := by linear_combination -2 * hE
  have hd2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 2]; exact PowerSeries.derivative_C
  have hd3 : PowerSeries.derivative ℚ (3 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 3]; exact PowerSeries.derivative_C
  have hd6 : PowerSeries.derivative ℚ (6 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 6]; exact PowerSeries.derivative_C
  have hd12 : PowerSeries.derivative ℚ (12 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 12]; exact PowerSeries.derivative_C
  set A1 : PowerSeries ℚ := -2 + 6 * X + 12 * X ^ 2
  set B1 : PowerSeries ℚ := 2 - 6 * X - 6 * X ^ 2 + 6 * X ^ 3
  have hXD2W1 : X * D ^ 2 * W1 = A1 + B1 * M := by
    have hd := congrArg (PowerSeries.derivative ℚ) hDW
    have hD_deriv : PowerSeries.derivative ℚ D = -2 - 6 * X := by
      dsimp only [D]
      have hX2 : PowerSeries.derivative ℚ (X ^ 2) = 2 * X := by simpa [X] using deriv_X_pow 2
      rw [map_sub, map_sub, PowerSeries.derivative_one, d_mul, d_mul, hd2, hd3,
        PowerSeries.derivative_X, hX2]
      ring
    have hrhs_deriv : PowerSeries.derivative ℚ (2 - (1 - X) * M) = M - (1 - X) * M1 := by
      rw [map_sub, hd2, d_mul, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
      change 0 - ((0 - 1) * M + (1 - X) * M1) = M - (1 - X) * M1
      ring
    rw [d_mul, hD_deriv, hrhs_deriv] at hd
    change (-2 - 6 * X) * W + D * W1 = M - (1 - X) * M1 at hd
    dsimp only [A1, B1, D]
    linear_combination X * D * hd + (-1 + 3 * X + 6 * X ^ 2) * hDW + (1 - X) * D * hW_eq
  have hX2D3W2 : X ^ 2 * D ^ 3 * W2 =
      X * D * ((6 + 24 * X) + (-6 - 12 * X + 18 * X ^ 2) * M) +
      B1 * (2 - (1 - X) * M) - B1 * D * M - (1 - 6 * X - 15 * X ^ 2) * (A1 + B1 * M) := by
    have hd := congrArg (PowerSeries.derivative ℚ) hXD2W1
    have hD_deriv : PowerSeries.derivative ℚ D = -2 - 6 * X := by
      dsimp only [D]
      have hX2 : PowerSeries.derivative ℚ (X ^ 2) = 2 * X := by simpa [X] using deriv_X_pow 2
      rw [map_sub, map_sub, PowerSeries.derivative_one, d_mul,
        d_mul, hd2, hd3, PowerSeries.derivative_X, hX2]
      ring
    have hA1_deriv : PowerSeries.derivative ℚ A1 = 6 + 24 * X := by
      dsimp only [A1]
      have hX2 : PowerSeries.derivative ℚ (X ^ 2) = 2 * X := by simpa [X] using deriv_X_pow 2
      rw [map_add, map_add, map_neg, hd2, d_mul, d_mul, hd6, hd12,
        PowerSeries.derivative_X, hX2]
      ring
    have hB1_deriv : PowerSeries.derivative ℚ B1 = -6 - 12 * X + 18 * X ^ 2 := by
      dsimp only [B1]
      have hX2 : PowerSeries.derivative ℚ (X ^ 2) = 2 * X := by simpa [X] using deriv_X_pow 2
      have hX3 : PowerSeries.derivative ℚ (X ^ 3) = 3 * X ^ 2 := by simpa [X] using deriv_X_pow 3
      rw [map_add, map_sub, map_sub, hd2, d_mul, d_mul, d_mul, hd6,
        PowerSeries.derivative_X, hX2, hX3]
      ring
    rw [d_mul, d_mul, PowerSeries.derivative_X, one_mul,
      PowerSeries.derivative_pow, hD_deriv, map_add, hA1_deriv, d_mul,
      hB1_deriv] at hd
    change (D ^ 2 + X * (2 * D ^ 1 * (-2 - 6 * X))) * W1 + X * D ^ 2 * W2 =
      (6 + 24 * X) + ((-6 - 12 * X + 18 * X ^ 2) * M + B1 * M1) at hd
    have hDrel : D + 2 * X * (-2 - 6 * X) = 1 - 6 * X - 15 * X ^ 2 := by dsimp only [D]; ring
    linear_combination X * D * hd + B1 * hDW - B1 * D * hW_eq - (1 - 6 * X - 15 * X ^ 2) * hXD2W1 +
      W1 * X * D * hDrel
  rw [hF3, hF2, hF1]
  set L : PowerSeries ℚ :=
    (-2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5) * (W2 + 3 * W * W1 + W ^ 3) +
      (-2 * X - 3 * X ^ 2 + 26 * X ^ 3 + 39 * X ^ 4) * (W1 + W ^ 2) +
      (1 + 4 * X + 27 * X ^ 2 + 42 * X ^ 3) * W - 1
  have hgoal : (-2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5) * ((W2 + 3 * W * W1 + W ^ 3) * F) +
      (-2 * X - 3 * X ^ 2 + 26 * X ^ 3 + 39 * X ^ 4) * ((W1 + W ^ 2) * F) +
      (1 + 4 * X + 27 * X ^ 2 + 42 * X ^ 3) * (W * F) - F = L * F := by
    dsimp only [L]; ring
  rw [hgoal]
  have hD3L : D ^ 3 * L = 0 := by
    have hQ3 : -2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5 = -2 * X ^ 3 * D := by dsimp only [D]; ring
    have hLHS : D ^ 3 * L =
        (-2 * X * D) * (X ^ 2 * D ^ 3 * W2) +
        (-6 * X ^ 2 * D) * (D * W) * (X * D ^ 2 * W1) +
        (-2 * X ^ 3 * D) * (D * W) ^ 3 +
        (-2 - 3 * X + 26 * X ^ 2 + 39 * X ^ 3) * D * (X * D ^ 2 * W1) +
        X * (-2 - 3 * X + 26 * X ^ 2 + 39 * X ^ 3) * D * (D * W) ^ 2 +
        (1 + 4 * X + 27 * X ^ 2 + 42 * X ^ 3) * D ^ 2 * (D * W) - D ^ 3 := by
      dsimp only [L]
      rw [hQ3]
      ring
    rw [hLHS, hX2D3W2, hXD2W1, hDW]
    set Qpoly : PowerSeries ℚ :=
      (5 - 28 * X + 21 * X ^ 2 + 64 * X ^ 3 - 17 * X ^ 4 - 36 * X ^ 5 - 9 * X ^ 6) +
      (2 * X - 10 * X ^ 2 + 12 * X ^ 3 + 4 * X ^ 4 - 14 * X ^ 5 + 6 * X ^ 6) * M
    dsimp only [D, A1, B1, Qpoly]
    linear_combination Qpoly * hE
  have hD_unit : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D, X, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]
  have hL0 : L = 0 := (hD_unit.pow 3).mul_left_cancel (by rw [hD3L, mul_zero])
  rw [hL0, zero_mul]

private theorem proof : ∀ M : PowerSeries ℚ, M = 1 + PowerSeries.X * M + PowerSeries.X ^ 2 * M ^ 2 →
    ∀ n : ℕ, 3 ≤ n →
    (-2 * (n : ℚ) + 3) * a M n + (-2 * (n : ℚ) ^ 3 + 9 * (n : ℚ) ^ 2 - 9 * n + 1) * a M (n - 1) +
    ((n : ℚ) - 1) * (n - 2) * (4 * (n : ℚ) ^ 2 - 2 * n - 3) * a M (n - 2) +
    3 * ((n : ℚ) - 1) * (n - 3) * (2 * n - 1) * (n - 2) ^ 2 * a M (n - 3) = 0 := by
  intro M hM n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hode := ode_holds M hM
  dsimp only at hode
  set F : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (PowerSeries.X * M)
  set F1 := PowerSeries.derivative ℚ F
  set F2 := PowerSeries.derivative ℚ F1
  set F3 := PowerSeries.derivative ℚ F2
  have hc := congrArg (PowerSeries.coeff (m + 2)) hode
  rw [map_zero] at hc
  have hpow : ∀ (k : ℕ) (g : PowerSeries ℚ),
      PowerSeries.coeff (m + 2) (PowerSeries.X ^ k * g) =
        if k ≤ m + 2 then PowerSeries.coeff (m + 2 - k) g else 0 :=
    fun k g => PowerSeries.coeff_X_pow_mul' g k (m + 2)
  have hexp :
      ((-2 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 5) * F3 +
        (-2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + 26 * PowerSeries.X ^ 3 + 39 * PowerSeries.X ^ 4) * F2 +
        (1 + 4 * PowerSeries.X + 27 * PowerSeries.X ^ 2 + 42 * PowerSeries.X ^ 3) * F1 - F : PowerSeries ℚ) =
      PowerSeries.C (-2) * (PowerSeries.X ^ 3 * F3) + PowerSeries.C 4 * (PowerSeries.X ^ 4 * F3) +
        PowerSeries.C 6 * (PowerSeries.X ^ 5 * F3) +
      PowerSeries.C (-2) * (PowerSeries.X ^ 1 * F2) + PowerSeries.C (-3) * (PowerSeries.X ^ 2 * F2) +
        PowerSeries.C 26 * (PowerSeries.X ^ 3 * F2) + PowerSeries.C 39 * (PowerSeries.X ^ 4 * F2) +
      F1 + PowerSeries.C 4 * (PowerSeries.X ^ 1 * F1) + PowerSeries.C 27 * (PowerSeries.X ^ 2 * F1) +
        PowerSeries.C 42 * (PowerSeries.X ^ 3 * F1) - F := by
    simp only [map_neg, map_ofNat]; ring
  rw [hexp] at hc
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hpow] at hc
  have hfac1 : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac2 : ((m + 2).factorial : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfac1]; ring
  have hfac3 : ((m + 3).factorial : ℚ) =
      ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfac2]; ring
  have ha0 : a M m = (m.factorial : ℚ) * PowerSeries.coeff m F := rfl
  have ha1 : a M (m + 1) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * PowerSeries.coeff (m + 1) F := by
    unfold a; rw [hfac1]
  have ha2 : a M (m + 2) = ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * PowerSeries.coeff (m + 2) F := by
    unfold a; rw [hfac2]
  have ha3 : a M (m + 3) =
      ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * PowerSeries.coeff (m + 3) F := by
    unfold a; rw [hfac3]
  have hs1 : m + 3 - 1 = m + 2 := by omega
  have hs2 : m + 3 - 2 = m + 1 := by omega
  have hs3 : m + 3 - 3 = m := by omega
  rw [hs1, hs2, hs3, ha0, ha1, ha2, ha3]
  match m with
  | 0 =>
    simp only [Nat.zero_add, show ¬ (3 : ℕ) ≤ 2 by omega, show ¬ (4 : ℕ) ≤ 2 by omega,
      show ¬ (5 : ℕ) ≤ 2 by omega, show (1 : ℕ) ≤ 2 by omega, show (2 : ℕ) ≤ 2 by omega,
      ↓reduceIte, Nat.sub_self, show 2 - 1 = 1 by rfl, F1, F2, PowerSeries.coeff_derivative,
      coeff_deriv_iter2] at hc
    norm_num at hc ⊢
    linear_combination 2 * hc
  | 1 =>
    simp only [show 1 + 2 = 3 by rfl, show (3 : ℕ) ≤ 3 by omega, show ¬ (4 : ℕ) ≤ 3 by omega,
      show ¬ (5 : ℕ) ≤ 3 by omega, show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega,
      ↓reduceIte, Nat.sub_self, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, F1, F2, F3,
      PowerSeries.coeff_derivative, coeff_deriv_iter2, coeff_deriv_iter3] at hc
    norm_num at hc ⊢
    linear_combination 6 * hc
  | 2 =>
    simp only [show 2 + 2 = 4 by rfl, show (3 : ℕ) ≤ 4 by omega, show (4 : ℕ) ≤ 4 by omega,
      show ¬ (5 : ℕ) ≤ 4 by omega, show (1 : ℕ) ≤ 4 by omega, show (2 : ℕ) ≤ 4 by omega,
      ↓reduceIte, Nat.sub_self, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      F1, F2, F3, PowerSeries.coeff_derivative, coeff_deriv_iter2, coeff_deriv_iter3] at hc
    norm_num at hc ⊢
    linear_combination 24 * hc
  | k + 3 =>
    simp only [show 3 ≤ k + 3 + 2 by omega, show 4 ≤ k + 3 + 2 by omega,
      show 5 ≤ k + 3 + 2 by omega, show 1 ≤ k + 3 + 2 by omega, show 2 ≤ k + 3 + 2 by omega,
      ↓reduceIte, show k + 3 + 2 - 1 = k + 4 by omega, show k + 3 + 2 - 2 = k + 3 by omega,
      show k + 3 + 2 - 3 = k + 2 by omega, show k + 3 + 2 - 4 = k + 1 by omega,
      show k + 3 + 2 - 5 = k by omega, F1, F2, F3, PowerSeries.coeff_derivative,
      coeff_deriv_iter2, coeff_deriv_iter3] at hc
    push_cast at hc ⊢
    linear_combination ((k + 5 : ℚ) * (k + 4) * ((k + 3).factorial : ℚ)) * hc

end OMA.P_oeis_a080894

theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := OMA.P_oeis_a080894.proof
