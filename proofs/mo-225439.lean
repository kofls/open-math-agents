import OMAStatements.S_mo_225439

open Set Matrix
open scoped BigOperators

namespace OMA.S_mo_225439.Disproof

private noncomputable def p0 : Fin 3 → ℝ := ![3 / 5, 2 / 5, 0]
private def b0 : Fin 3 → ℝ := ![1, 0, 0]
private def c0 : Fin 3 → ℝ := ![0, 0, 1]
private noncomputable def S0 : Finset (Fin 3 → ℝ) := {p0, b0, c0}

private lemma mem_simplex_p0 : p0 ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [p0] <;> norm_num
  · simp [Fin.sum_univ_three, p0]; norm_num

private lemma mem_simplex_b0 : b0 ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [b0]
  · simp [Fin.sum_univ_three, b0]

private lemma mem_simplex_c0 : c0 ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [c0]
  · simp [Fin.sum_univ_three, c0]

private lemma hull_sub_simplex : convexHull ℝ (S0 : Set (Fin 3 → ℝ)) ⊆ stdSimplex ℝ (Fin 3) := by
  refine convexHull_min ?_ (convex_stdSimplex ℝ (Fin 3))
  intro x hx
  simp only [S0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_simplex_p0
  · exact mem_simplex_b0
  · exact mem_simplex_c0

private lemma coord1_le_and_eq :
    ∀ x ∈ convexHull ℝ (S0 : Set (Fin 3 → ℝ)),
      x 1 ≤ 2 / 5 ∧ (x 1 = 2 / 5 → x = p0) := by
  intro x hx
  have hsub : convexHull ℝ (S0 : Set (Fin 3 → ℝ)) ⊆
      {y : Fin 3 → ℝ | y 1 ≤ 2 / 5 ∧ (y 1 = 2 / 5 → y = p0)} := by
    refine convexHull_min ?_ ?_
    · intro y hy
      simp only [S0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨le_rfl, fun _ => rfl⟩
      · refine ⟨by simp [b0]; norm_num, fun h => ?_⟩
        simp [b0] at h
        norm_num at h
      · refine ⟨by simp [c0]; norm_num, fun h => ?_⟩
        simp [c0] at h
        norm_num at h
    · intro y hy z hz a b ha hb hab
      obtain ⟨hy1, hyeq⟩ := hy
      obtain ⟨hz1, hzeq⟩ := hz
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · intro h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        have ha_case : a = 0 ∨ y 1 = 2 / 5 := by
          by_contra h'
          push_neg at h'
          have h1 : a * y 1 < a * (2 / 5) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_ne hy1 h'.2) (lt_of_le_of_ne ha (Ne.symm h'.1))
          have h2 : b * z 1 ≤ b * (2 / 5) := mul_le_mul_of_nonneg_left hz1 hb
          linarith
        have hb_case : b = 0 ∨ z 1 = 2 / 5 := by
          by_contra h'
          push_neg at h'
          have h1 : b * z 1 < b * (2 / 5) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_ne hz1 h'.2) (lt_of_le_of_ne hb (Ne.symm h'.1))
          have h2 : a * y 1 ≤ a * (2 / 5) := mul_le_mul_of_nonneg_left hy1 ha
          linarith
        rcases ha_case with rfl | hy'
        · have hb1 : b = 1 := by linarith
          subst hb1
          have hz' : z 1 = 2 / 5 := by linarith
          simp [hzeq hz']
        · rcases hb_case with rfl | hz'
          · have ha1 : a = 1 := by linarith
            subst ha1
            simp [hyeq hy']
          · rw [hyeq hy', hzeq hz', ← add_smul, hab, one_smul]
  exact hsub hx

private lemma p0_mem_extreme : p0 ∈ (convexHull ℝ (S0 : Set (Fin 3 → ℝ))).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ (by simp [S0]), ?_⟩
  intro x hx y hy hmem
  rw [openSegment_eq_image'] at hmem
  rcases hmem with ⟨t, ⟨ht0, ht1⟩, hteq⟩
  have h1 : (1 - t) * x 1 + t * y 1 = 2 / 5 := by
    have := congr_fun hteq 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, p0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  obtain ⟨hx1, hxeq⟩ := coord1_le_and_eq x hx
  obtain ⟨hy1, _⟩ := coord1_le_and_eq y hy
  have hx_eq : x 1 = 2 / 5 := by
    by_contra hne
    have hlt : x 1 < 2 / 5 := lt_of_le_of_ne hx1 hne
    have : (1 - t) * x 1 + t * y 1 < (1 - t) * (2 / 5) + t * (2 / 5) := by
      have h1' : (1 - t) * x 1 < (1 - t) * (2 / 5) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have h2' : t * y 1 ≤ t * (2 / 5) :=
        mul_le_mul_of_nonneg_left hy1 (le_of_lt ht0)
      linarith
    linarith
  exact hxeq hx_eq

private lemma not_main : ¬ (∀ (d : ℕ) (S : Finset (Fin d → ℝ)),
      let H := convexHull ℝ (S : Set (Fin d → ℝ))
      H ⊆ stdSimplex ℝ (Fin d) →
        ∀ p ∈ H.extremePoints ℝ, radialPlaneSupports H p) := by
  intro h
  have hsup := h 3 S0 hull_sub_simplex p0 p0_mem_extreme
  have hb_mem : b0 ∈ convexHull ℝ (S0 : Set (Fin 3 → ℝ)) :=
    subset_convexHull ℝ _ (by simp [S0])
  have hc_mem : c0 ∈ convexHull ℝ (S0 : Set (Fin 3 → ℝ)) :=
    subset_convexHull ℝ _ (by simp [S0])
  rcases hsup with hle | hge
  · have h1 := hle b0 hb_mem
    simp only [dotProduct, Fin.sum_univ_three, p0, b0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    norm_num at h1
  · have h2 := hge c0 hc_mem
    simp only [dotProduct, Fin.sum_univ_three, p0, c0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    norm_num at h2

end OMA.S_mo_225439.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225439.main) :=
  OMA.S_mo_225439.Disproof.not_main
