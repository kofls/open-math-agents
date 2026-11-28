import OMAStatements.S_mo_481528
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.P_mo_481528

open OMA.S_mo_481528

private theorem coeff_derivative_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (R := ℚ) (PowerSeries.X * f)) =
      PowerSeries.coeff n f * ((n : ℚ) + 1) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]

private theorem proof :
    ∀ A : PowerSeries ℚ, A.constantCoeff = 1 →
      let B := PowerSeries.derivative (R := ℚ) A
      B * (A - 2 * PowerSeries.X * B) = A * (A - PowerSeries.X * B) →
        ∀ n : ℕ, (R n 0 : ℚ) = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) A := by
  intro A hA0 B hODE
  have hB0 : B.constantCoeff = 1 := by
    have hc := congr_arg PowerSeries.constantCoeff hODE
    simp [hA0] at hc
    exact hc
  have hBunit : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hB0]; exact isUnit_one)
  obtain ⟨uB, huB⟩ := hBunit
  let S : PowerSeries ℚ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (B - A)
  have hXS : PowerSeries.X * S = B - A := by
    ext n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0]
    | succ n =>
      simp [S, PowerSeries.coeff_succ_X_mul]
  let r : PowerSeries ℚ := S * (↑uB⁻¹ : PowerSeries ℚ)
  have hXrB : PowerSeries.X * r * B = B - A := by
    calc PowerSeries.X * r * B
        = PowerSeries.X * S * ((↑uB⁻¹ : PowerSeries ℚ) * (↑uB : PowerSeries ℚ)) := by
            simp only [r, huB]; ring
      _ = PowerSeries.X * S := by simp
      _ = B - A := hXS
  have hXquad : PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) = 0 := by
    have hmul : PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) * B ^ 2 = 0 := by
      have h1 : PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) * B ^ 2 =
          (PowerSeries.X * r * B) ^ 2 + (PowerSeries.X - 1) * (PowerSeries.X * r * B) * B +
            PowerSeries.X * B ^ 2 := by ring
      rw [h1, hXrB]
      have h2 : (B - A) ^ 2 + (PowerSeries.X - 1) * (B - A) * B + PowerSeries.X * B ^ 2 =
          A * (A - PowerSeries.X * B) - B * (A - 2 * PowerSeries.X * B) := by ring
      rw [h2, hODE, sub_self]
    have hinv : PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) =
        PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) * B ^ 2 *
          (↑uB⁻¹ : PowerSeries ℚ) ^ 2 := by
      have hu : (B * (↑uB⁻¹ : PowerSeries ℚ)) = 1 := by rw [← huB]; exact Units.mul_inv uB
      calc PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1)
          = PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) *
              (B * (↑uB⁻¹ : PowerSeries ℚ)) ^ 2 := by rw [hu, one_pow, mul_one]
        _ = PowerSeries.X * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) * B ^ 2 *
              (↑uB⁻¹ : PowerSeries ℚ) ^ 2 := by ring
    rw [hinv, hmul, zero_mul]
  have hquad : PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1 = 0 := by
    ext n
    have h := congr_arg (PowerSeries.coeff (n + 1)) hXquad
    simpa [PowerSeries.coeff_succ_X_mul] using h
  have hr0 : r.constantCoeff = 1 := by
    have hc := congr_arg PowerSeries.constantCoeff hquad
    simp at hc
    linarith
  let H : ℕ → PowerSeries ℚ := fun q => B * r ^ q
  have hH0_const : ∀ q, (H q).constantCoeff = 1 := by
    intro q
    simp [H, hB0, hr0]
  have hrec0 : ∀ n : ℕ,
      ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (H 0) =
        (n.factorial : ℚ) * PowerSeries.coeff n (H 0) +
          ((n + 1 : ℕ) : ℚ) * ((n.factorial : ℚ) * PowerSeries.coeff n (H 1)) := by
    intro n
    have hXH1 : PowerSeries.X * H 1 = B - A := by
      have : PowerSeries.X * H 1 = PowerSeries.X * r * B := by simp only [H, pow_one]; ring
      rw [this, hXrB]
    have hD := congr_arg (fun f => PowerSeries.coeff n (PowerSeries.derivative (R := ℚ) f)) hXH1
    rw [coeff_derivative_X_mul, map_sub, map_sub, PowerSeries.coeff_derivative] at hD
    have hDA : PowerSeries.coeff n (PowerSeries.derivative (R := ℚ) A) = PowerSeries.coeff n B := rfl
    rw [hDA] at hD
    have hH0_eq : H 0 = B := by simp [H]
    rw [hH0_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hmul := congr_arg (fun t => (n.factorial : ℚ) * t) hD
    linarith
  have hrec_succ : ∀ n q : ℕ,
      ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (H (q + 1)) =
        ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (H q) +
          ((n + 1 : ℕ) : ℚ) * ((n.factorial : ℚ) * PowerSeries.coeff n (H (q + 1)) +
            (n.factorial : ℚ) * PowerSeries.coeff n (H (q + 2))) := by
    intro n q
    have hdiff : PowerSeries.X * (H (q + 1) + H (q + 2)) = H (q + 1) - H q := by
      have h1 : PowerSeries.X * (H (q + 1) + H (q + 2)) - (H (q + 1) - H q) =
          B * r ^ q * (PowerSeries.X * r ^ 2 + (PowerSeries.X - 1) * r + 1) := by
        simp only [H]; ring
      rw [hquad, mul_zero] at h1
      exact sub_eq_zero.mp h1
    have hD := congr_arg (fun f => PowerSeries.coeff n (PowerSeries.derivative (R := ℚ) f)) hdiff
    rw [coeff_derivative_X_mul, map_add, map_sub, map_sub,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hD
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hmul := congr_arg (fun t => (n.factorial : ℚ) * t) hD
    linarith
  have hmain : ∀ n q : ℕ, (R n q : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n (H q) := by
    intro n
    induction n with
    | zero =>
      intro q
      simp [R, PowerSeries.coeff_zero_eq_constantCoeff, hH0_const]
    | succ n ihn =>
      intro q
      induction q with
      | zero =>
        simp only [R, Nat.cast_add, Nat.cast_mul, ihn 0, ihn 1]
        simpa [Nat.cast_add, Nat.cast_one] using (hrec0 n).symm
      | succ q ihq =>
        simp only [R, Nat.cast_add, Nat.cast_mul, ihq, ihn (q + 1), ihn (q + 2)]
        simpa [Nat.cast_add, Nat.cast_one] using (hrec_succ n q).symm
  intro n
  rw [hmain n 0]
  have hH0_eq : H 0 = B := by simp [H]
  rw [hH0_eq]
  have hBcoeff : PowerSeries.coeff n B = PowerSeries.coeff (n + 1) A * ((n : ℚ) + 1) := by
    simpa [B] using PowerSeries.coeff_derivative A n
  rw [hBcoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

end OMA.P_mo_481528

theorem OMA.solution : type_of% @OMA.S_mo_481528.main := OMA.P_mo_481528.proof
