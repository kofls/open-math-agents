import OMAStatements.S_oeis_a143412
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace OMA.Proof_oeis_a143412

open MeasureTheory ProbabilityTheory Polynomial Real

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)) := by
  have hpos : IntegrableOn (fun x : ℝ => x ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi 0) := by
    have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (k : ℝ)) hk
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by
    ext x; simp
  rw [hpre]
  have hneg : IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ k * (x ^ k * rexp (-(1 / 2 : ℝ) * x ^ 2)))
      (Set.Ioi 0) := hpos.const_mul ((-1 : ℝ) ^ k)
  refine hneg.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Function.comp_def, neg_sq]
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2 : ℝ) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma integrable_pow_mul_pdf (k : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k) := by
  have h := (integrable_pow_mul_exp_neg_half_sq k).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gaussianPDFReal_std_eq]
  ring

private lemma integrable_pdf_mul_poly (P : ℝ[X]) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Polynomial.eval_add, mul_add]
  | monomial n c =>
    have h := (integrable_pow_mul_pdf n).const_mul c
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    simp only [Polynomial.eval_monomial]
    ring

private lemma integrable_poly_gaussian (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have h := integrable_pdf_mul_poly P
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul]
  ring

private lemma hasDerivAt_pdf_std (x : ℝ) :
    HasDerivAt (fun t : ℝ => gaussianPDFReal 0 1 t) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : (fun t : ℝ => gaussianPDFReal 0 1 t) =
      fun t : ℝ => (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t
    exact gaussianPDFReal_std_eq t
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2)
      (-(1 / 2 : ℝ) * (2 * x ^ (2 - 1))) x := h1.const_mul (-(1 / 2 : ℝ))
  have h3 : HasDerivAt (fun t : ℝ => rexp (-(1 / 2 : ℝ) * t ^ 2))
      (rexp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x ^ (2 - 1)))) x := h2.exp
  have h4 := h3.const_mul (√(2 * Real.pi))⁻¹
  have hval : (√(2 * Real.pi))⁻¹ * (rexp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x ^ (2 - 1)))) =
      -x * gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_std_eq]
    ring
  rw [← hval]
  exact h4

private lemma stein_poly (P : ℝ[X]) :
    (∫ x : ℝ, (X * P).eval x ∂(gaussianReal 0 1)) =
      (∫ x : ℝ, P.derivative.eval x ∂(gaussianReal 0 1)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have huv' : Integrable ((fun x : ℝ => P.eval x) * (fun x : ℝ => -x * gaussianPDFReal 0 1 x)) := by
    have h := (integrable_pdf_mul_poly (X * P)).neg
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.neg_apply, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hu'v : Integrable ((fun x : ℝ => P.derivative.eval x) * (fun x : ℝ => gaussianPDFReal 0 1 x)) := by
    have h := integrable_pdf_mul_poly P.derivative
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have huv : Integrable ((fun x : ℝ => P.eval x) * (fun x : ℝ => gaussianPDFReal 0 1 x)) := by
    have h := integrable_pdf_mul_poly P
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => P.eval x)
    (u' := fun x : ℝ => P.derivative.eval x)
    (v := fun x : ℝ => gaussianPDFReal 0 1 x)
    (v' := fun x : ℝ => -x * gaussianPDFReal 0 1 x)
    (fun x _ => P.hasDerivAt x)
    (fun x _ => hasDerivAt_pdf_std x)
    huv' hu'v huv
  have hlhs : (∫ x : ℝ, gaussianPDFReal 0 1 x • (X * P).eval x) =
      -(∫ x : ℝ, P.eval x * (-x * gaussianPDFReal 0 1 x)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hrhs : (∫ x : ℝ, gaussianPDFReal 0 1 x • P.derivative.eval x) =
      (∫ x : ℝ, P.derivative.eval x * gaussianPDFReal 0 1 x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  rw [hlhs, hrhs, hibp, neg_neg]

private lemma integral_one_gaussian :
    (∫ x : ℝ, (1 : ℝ[X]).eval x ∂(gaussianReal 0 1)) = 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa [smul_eq_mul] using integral_gaussianPDFReal_eq_one 0 one_ne_zero

private noncomputable def I (m : ℤ) : ℝ :=
  ∫ x : ℝ, (Polynomial.Chebyshev.U ℝ m).eval x ∂(gaussianReal 0 1)

private lemma I_add_two_add (m : ℤ) :
    I (m + 2) + I m = 2 * (∫ x : ℝ, (Polynomial.Chebyshev.U ℝ (m + 1)).derivative.eval x ∂(gaussianReal 0 1)) := by
  have hU : Polynomial.Chebyshev.U ℝ (m + 2) + Polynomial.Chebyshev.U ℝ m =
      (2 : ℝ[X]) * (X * Polynomial.Chebyshev.U ℝ (m + 1)) := by
    rw [Polynomial.Chebyshev.U_add_two ℝ m]
    ring
  have h1 : I (m + 2) + I m =
      ∫ x : ℝ, (Polynomial.Chebyshev.U ℝ (m + 2) + Polynomial.Chebyshev.U ℝ m).eval x ∂(gaussianReal 0 1) := by
    simp only [I, Polynomial.eval_add]
    exact (integral_add (integrable_poly_gaussian _) (integrable_poly_gaussian _)).symm
  rw [h1, hU]
  have h2 : (∫ x : ℝ, ((2 : ℝ[X]) * (X * Polynomial.Chebyshev.U ℝ (m + 1))).eval x ∂(gaussianReal 0 1)) =
      2 * (∫ x : ℝ, (X * Polynomial.Chebyshev.U ℝ (m + 1)).eval x ∂(gaussianReal 0 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  rw [h2, stein_poly]

private lemma I_recurrence (n : ℕ) :
    I (2 * ((n + 2 : ℕ) : ℤ)) = 4 * (2 * (n : ℝ) + 3) * I (2 * ((n + 1 : ℕ) : ℤ)) + I (2 * (n : ℤ)) := by
  have hhi := I_add_two_add (2 * (n : ℤ) + 2)
  have hlo := I_add_two_add (2 * (n : ℤ))
  have hdiff : I (2 * (n : ℤ) + 4) - I (2 * (n : ℤ)) =
      2 * (∫ x : ℝ, ((Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 3) -
          Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1)).derivative).eval x ∂(gaussianReal 0 1)) := by
    have hsub : (∫ x : ℝ, (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 3)).derivative.eval x ∂(gaussianReal 0 1)) -
        (∫ x : ℝ, (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1)).derivative.eval x ∂(gaussianReal 0 1)) =
        ∫ x : ℝ, ((Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 3) -
          Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1)).derivative).eval x ∂(gaussianReal 0 1) := by
      rw [← integral_sub (integrable_poly_gaussian _) (integrable_poly_gaussian _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_sub, Polynomial.eval_sub]
    have hring1 : (2 * (n : ℤ) + 2) + 2 = 2 * (n : ℤ) + 4 := by ring
    have hring2 : (2 * (n : ℤ) + 2) + 1 = 2 * (n : ℤ) + 3 := by ring
    rw [hring1, hring2] at hhi
    linarith
  have hT : Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 3) - Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1) =
      2 * Polynomial.Chebyshev.T ℝ (2 * (n : ℤ) + 3) := by
    have h := Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (2 * (n : ℤ) + 1)
    have h3 : (2 * (n : ℤ) + 1) + 2 = 2 * (n : ℤ) + 3 := by ring
    rw [h3] at h
    exact h.symm
  have hderiv : (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 3) -
      Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 1)).derivative =
      Polynomial.C (2 * (2 * (n : ℝ) + 3)) * Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 2) := by
    rw [hT, show (2 : ℝ[X]) = Polynomial.C (2 : ℝ) from (map_ofNat Polynomial.C 2).symm,
      Polynomial.derivative_C_mul, Polynomial.Chebyshev.T_derivative_eq_U]
    have hsub1 : (2 * (n : ℤ) + 3) - 1 = 2 * (n : ℤ) + 2 := by ring
    rw [hsub1]
    have hC : ((2 * (n : ℤ) + 3 : ℤ) : ℝ[X]) = Polynomial.C (2 * (n : ℝ) + 3) := by
      rw [map_add, map_mul, map_ofNat, map_ofNat, map_natCast]
      push_cast
      rfl
    rw [hC, ← mul_assoc, ← map_mul]
  rw [hderiv] at hdiff
  have hint : (∫ x : ℝ, (Polynomial.C (2 * (2 * (n : ℝ) + 3)) *
      Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) + 2)).eval x ∂(gaussianReal 0 1)) =
      2 * (2 * (n : ℝ) + 3) * I (2 * (n : ℤ) + 2) := by
    simp only [I, Polynomial.eval_mul, Polynomial.eval_C]
    exact integral_const_mul _ _
  rw [hint] at hdiff
  have ha : 2 * ((n + 2 : ℕ) : ℤ) = 2 * (n : ℤ) + 4 := by push_cast; ring
  have hb : 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
  rw [ha, hb]
  linarith

private lemma I_zero : I 0 = 1 := by
  simp only [I, Polynomial.Chebyshev.U_zero]
  exact integral_one_gaussian

private lemma I_two : I 2 = 3 := by
  have h := I_add_two_add 0
  have h02 : (0 : ℤ) + 2 = 2 := by ring
  have h01 : (0 : ℤ) + 1 = 1 := by ring
  rw [h02, h01, I_zero, Polynomial.Chebyshev.U_one] at h
  have hd : (2 * X : ℝ[X]).derivative = Polynomial.C (2 : ℝ) := by
    rw [show (2 : ℝ[X]) = Polynomial.C (2 : ℝ) from (map_ofNat Polynomial.C 2).symm,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  rw [hd] at h
  have hint : (∫ x : ℝ, (Polynomial.C (2 : ℝ)).eval x ∂(gaussianReal 0 1)) = 2 := by
    have h1 := integral_one_gaussian
    rw [show (∫ x : ℝ, (Polynomial.C (2 : ℝ)).eval x ∂(gaussianReal 0 1)) =
        2 * (∫ x : ℝ, (1 : ℝ[X]).eval x ∂(gaussianReal 0 1)) by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp]
    rw [h1]
    ring
  rw [hint] at h
  linarith

private lemma I_eq_a_pair (n : ℕ) :
    I (2 * (n : ℤ)) = (OMA.S_oeis_a143412.a n : ℝ) ∧
    I (2 * ((n + 1 : ℕ) : ℤ)) = (OMA.S_oeis_a143412.a (n + 1) : ℝ) := by
  induction n with
  | zero =>
    constructor
    · simpa [OMA.S_oeis_a143412.a] using I_zero
    · simpa [OMA.S_oeis_a143412.a] using I_two
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [I_recurrence n, ih.1, ih.2]
    simp only [OMA.S_oeis_a143412.a]
    push_cast
    ring

theorem solved : ∀ n : ℕ,
    (∫ x : ℝ, (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x ∂(gaussianReal 0 1)) =
      (OMA.S_oeis_a143412.a n : ℝ) :=
  fun n => (I_eq_a_pair n).1

end OMA.Proof_oeis_a143412

theorem OMA.solution : type_of% @OMA.S_oeis_a143412.main :=
  OMA.Proof_oeis_a143412.solved
