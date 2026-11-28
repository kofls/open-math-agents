import OMAStatements.S_mo_346020

/-!
Disproof of MathOverflow 346020 (`mo-346020`):
Take `n = 1, m = 1` and the real-analytic polynomial map `f x _ = (x 0)^3 - 3 * (x 0)`.
- On the positive-measure set `S₁ = {p | 2 < p 0 < 3}`, `AnalyticFibre f p = {p}` has
  cardinality `1`.
- On the positive-measure set `S₂ = {q | 0 < q 0 < 1}`, `AnalyticFibre f q` contains both
  `q` and the distinct point `fun _ => (-q 0 - √(12 - 3 * (q 0)^2)) / 2`, so its
  cardinality is strictly greater than `1`.
Any full-measure set `U` (`volume Uᶜ = 0`) intersects both `S₁` and `S₂`, contradiction.
-/

namespace MO346020

open Set MeasureTheory

private def f0 : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun x _ => (x 0) ^ 3 - 3 * (x 0)

private lemma f0_analytic : AnalyticOnNhd ℝ f0 univ := by
  have hproj : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ => x 0) univ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).analyticOnNhd univ
  have hpoly : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ => (x 0) ^ 3 - 3 * (x 0)) univ :=
    (hproj.pow 3).sub (analyticOnNhd_const.mul hproj)
  have heq : f0 = fun x => ((x 0) ^ 3 - 3 * (x 0)) • (fun _ : Fin 1 => (1 : ℝ)) := by
    ext x i
    simp [f0]
  rw [heq]
  exact hpoly.smul analyticOnNhd_const

private lemma fibre_card_one (p : Fin 1 → ℝ) (hp : 2 < p 0) :
    Cardinal.mk (OMA.S_mo_346020.AnalyticFibre f0 p) = 1 := by
  have hset : OMA.S_mo_346020.AnalyticFibre f0 p = {p} := by
    ext q
    simp only [OMA.S_mo_346020.AnalyticFibre, mem_setOf_eq, mem_singleton_iff]
    constructor
    · intro h
      have h0 : (q 0) ^ 3 - 3 * (q 0) = (p 0) ^ 3 - 3 * (p 0) := congrFun h 0
      have hfac : (q 0 - p 0) * ((q 0) ^ 2 + q 0 * p 0 + (p 0) ^ 2 - 3) = 0 := by linarith
      have hpos : 0 < (q 0) ^ 2 + q 0 * p 0 + (p 0) ^ 2 - 3 := by
        have hsq : 0 ≤ (q 0 + p 0 / 2) ^ 2 := sq_nonneg _
        nlinarith
      have hqp : q 0 = p 0 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · linarith
        · linarith
      ext i
      fin_cases i
      exact hqp
    · rintro rfl; rfl
  rw [hset, Cardinal.mk_singleton]

private lemma fibre_card_ne_one (q : Fin 1 → ℝ) (hq0 : 0 < q 0) (hq1 : q 0 < 1) :
    Cardinal.mk (OMA.S_mo_346020.AnalyticFibre f0 q) ≠ 1 := by
  let a : ℝ := q 0
  have hdisc : 0 ≤ 12 - 3 * a ^ 2 := by nlinarith
  let t : ℝ := (-a - Real.sqrt (12 - 3 * a ^ 2)) / 2
  let q' : Fin 1 → ℝ := fun _ => t
  have hq_mem : q ∈ OMA.S_mo_346020.AnalyticFibre f0 q := rfl
  have hq'_mem : q' ∈ OMA.S_mo_346020.AnalyticFibre f0 q := by
    ext i
    fin_cases i
    change t ^ 3 - 3 * t = a ^ 3 - 3 * a
    have hsq : Real.sqrt (12 - 3 * a ^ 2) ^ 2 = 12 - 3 * a ^ 2 := Real.sq_sqrt hdisc
    have hquad : t ^ 2 + t * a + (a ^ 2 - 3) = 0 := by
      dsimp only [t]
      linear_combination hsq / 4
    linear_combination (t - a) * hquad
  have hne : q' ≠ q := by
    intro h
    have ht : t = a := congrFun h 0
    have hsqrt : 0 ≤ Real.sqrt (12 - 3 * a ^ 2) := Real.sqrt_nonneg _
    dsimp only [t, a] at ht
    linarith
  intro hcard1
  have hsub : Subsingleton (OMA.S_mo_346020.AnalyticFibre f0 q) :=
    Cardinal.le_one_iff_subsingleton.mp (le_of_eq hcard1)
  have := Subsingleton.elim (⟨q', hq'_mem⟩ : OMA.S_mo_346020.AnalyticFibre f0 q) ⟨q, hq_mem⟩
  exact hne (congrArg Subtype.val this)

private lemma exists_mem_inter_of_compl_zero {U S : Set (Fin 1 → ℝ)}
    (hU : volume Uᶜ = 0) (hS : volume S ≠ 0) : ∃ x ∈ U, x ∈ S := by
  by_contra h
  have hsub : S ⊆ Uᶜ := fun x hxS hxU => h ⟨x, hxU, hxS⟩
  have hle : volume S ≤ volume Uᶜ := measure_mono hsub
  rw [hU] at hle
  exact hS (nonpos_iff_eq_zero.mp hle)

lemma disproof : ¬ (∀ (n m : ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ)),
    AnalyticOnNhd ℝ f univ →
    ∃ U : Set (Fin n → ℝ), volume Uᶜ = 0 ∧
      ∀ p ∈ U, ∀ q ∈ U,
        Cardinal.mk (OMA.S_mo_346020.AnalyticFibre f p) =
        Cardinal.mk (OMA.S_mo_346020.AnalyticFibre f q)) := by
  intro H
  obtain ⟨U, hU, hcard⟩ := H 1 1 f0 f0_analytic
  let S1 : Set (Fin 1 → ℝ) := Set.univ.pi (fun _ => Ioo (2 : ℝ) 3)
  let S2 : Set (Fin 1 → ℝ) := Set.univ.pi (fun _ => Ioo (0 : ℝ) 1)
  have hS1 : volume S1 ≠ 0 := by
    dsimp only [S1]
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
    norm_num
  have hS2 : volume S2 ≠ 0 := by
    dsimp only [S2]
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  obtain ⟨p, hpU, hpS⟩ := exists_mem_inter_of_compl_zero hU hS1
  obtain ⟨q, hqU, hqS⟩ := exists_mem_inter_of_compl_zero hU hS2
  have hp2 : 2 < p 0 := (hpS 0 (mem_univ 0)).1
  have hq0 : 0 < q 0 := (hqS 0 (mem_univ 0)).1
  have hq1 : q 0 < 1 := (hqS 0 (mem_univ 0)).2
  have h1 := fibre_card_one p hp2
  have h2 := fibre_card_ne_one q hq0 hq1
  exact h2 ((hcard p hpU q hqU).symm.trans h1)

end MO346020

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346020.main) := MO346020.disproof
