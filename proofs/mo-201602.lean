import OMAStatements.S_mo_201602

/-!
Proof of MathOverflow 201602 (`mo-201602`):
Weak convergence of probability measures on `ℝ` implies pointwise convergence
of their characteristic functions, because for each `t : ℝ`,
`x ↦ exp (t * x * I)` is a bounded continuous `ℂ`-valued function of norm `1`.
-/

namespace MO201602

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

theorem main : ∀ (laws : ℕ → ProbabilityMeasure ℝ) (law : ProbabilityMeasure ℝ),
    Tendsto laws atTop (𝓝 law) →
    ∀ t : ℝ, Tendsto (fun n => charFun (laws n : Measure ℝ) t) atTop
      (𝓝 (charFun (law : Measure ℝ) t)) := by
  intro laws law htend t
  let f : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
    (by fun_prop)
    1
    (fun x => by
      have h : (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [h, Complex.norm_exp_ofReal_mul_I])
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp htend f
  simpa only [charFun_apply_real, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using h

end MO201602

theorem OMA.solution : type_of% @OMA.S_mo_201602.main := MO201602.main
