import OMAStatements.S_mo_104224

open Filter Metric Set
open scoped Topology

namespace OMA.S_mo_104224.Proof

private lemma circle_coe_norm (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private lemma circle_coe_sq (z : Circle) : ((z ^ 2 : Circle) : ℂ) = (z : ℂ) ^ 2 := by
  simp [sq]

private lemma circle_coe_neg (z : Circle) : ((-z : Circle) : ℂ) = -(z : ℂ) := rfl

private lemma roots_pair (x : Circle) : ∃ u : Circle, roots x = {u, -u} ∧ u ≠ -u := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective x
  refine ⟨Circle.exp (θ / 2), ?_, ?_⟩
  · ext z
    simp only [roots, mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    have hu2 : (Circle.exp (θ / 2)) ^ 2 = x := by
      rw [sq, ← Circle.exp_add, add_halves, hθ]
    constructor
    · intro hz
      have hsq : (z : ℂ) ^ 2 = (Circle.exp (θ / 2) : ℂ) ^ 2 := by
        rw [← circle_coe_sq, ← circle_coe_sq, hz, hu2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · rintro (rfl | rfl)
      · exact hu2
      · apply Subtype.ext
        rw [circle_coe_sq, circle_coe_neg, neg_sq, ← circle_coe_sq, hu2]
  · intro heq
    have hc : (Circle.exp (θ / 2) : ℂ) = -(Circle.exp (θ / 2) : ℂ) := congrArg Subtype.val heq
    have h0 : (Circle.exp (θ / 2) : ℂ) = 0 := by
      have : (2 : ℂ) * (Circle.exp (θ / 2) : ℂ) = 0 := by linear_combination hc
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have h1 := circle_coe_norm (Circle.exp (θ / 2))
    rw [h0, norm_zero] at h1
    norm_num at h1

private lemma circle_dist_eq (u v : Circle) : dist u v = ‖(u : ℂ) - (v : ℂ)‖ :=
  dist_eq_norm (u : ℂ) (v : ℂ)

private lemma exists_root_dist_le (x y : Circle) (u : Circle) (hu : u ∈ roots x) :
    ∃ v ∈ roots y, dist u v ≤ dist x y / Real.sqrt 2 := by
  obtain ⟨w, hw_eq, _⟩ := roots_pair y
  have hw_mem : w ∈ roots y := by rw [hw_eq]; simp
  have hnw_mem : -w ∈ roots y := by rw [hw_eq]; simp
  have hprod : dist u w * dist u (-w) = dist x y := by
    rw [circle_dist_eq, circle_dist_eq, circle_dist_eq, circle_coe_neg, sub_neg_eq_add, ← norm_mul]
    have hmul : ((u : ℂ) - (w : ℂ)) * ((u : ℂ) + (w : ℂ)) = (x : ℂ) - (y : ℂ) := by
      have hu2 : (u : ℂ) ^ 2 = (x : ℂ) := by rw [← circle_coe_sq, hu]
      have hw2 : (w : ℂ) ^ 2 = (y : ℂ) := by rw [← circle_coe_sq, hw_mem]
      linear_combination hu2 - hw2
    rw [hmul]
  have hpara : dist u w ^ 2 + dist u (-w) ^ 2 = 4 := by
    rw [circle_dist_eq, circle_dist_eq, circle_coe_neg, sub_neg_eq_add,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hu1 : Complex.normSq (u : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, circle_coe_norm, one_pow]
    have hw1 : Complex.normSq (w : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, circle_coe_norm, one_pow]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im] at hu1 hw1 ⊢
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hle : dist u w ≤ dist u (-w)
  · refine ⟨w, hw_mem, ?_⟩
    have hge : Real.sqrt 2 ≤ dist u (-w) := by
      have hsq : Real.sqrt 2 ^ 2 ≤ dist u (-w) ^ 2 := by
        have : dist u w ^ 2 ≤ dist u (-w) ^ 2 := by nlinarith [dist_nonneg (x := u) (y := w)]
        nlinarith
      nlinarith [dist_nonneg (x := u) (y := -w)]
    rw [le_div_iff₀ hsqrt2_pos]
    calc dist u w * Real.sqrt 2
        ≤ dist u w * dist u (-w) := mul_le_mul_of_nonneg_left hge dist_nonneg
      _ = dist x y := hprod
  · refine ⟨-w, hnw_mem, ?_⟩
    have hge : Real.sqrt 2 ≤ dist u w := by
      have hsq : Real.sqrt 2 ^ 2 ≤ dist u w ^ 2 := by
        have : dist u (-w) ^ 2 ≤ dist u w ^ 2 := by nlinarith [dist_nonneg (x := u) (y := -w)]
        nlinarith
      nlinarith [dist_nonneg (x := u) (y := w)]
    rw [le_div_iff₀ hsqrt2_pos]
    calc dist u (-w) * Real.sqrt 2
        ≤ dist u (-w) * dist u w := mul_le_mul_of_nonneg_left hge dist_nonneg
      _ = dist x y := by rw [mul_comm, hprod]

private lemma hausdorffDist_roots_le (x y : Circle) :
    Metric.hausdorffDist (roots x) (roots y) ≤ dist x y / Real.sqrt 2 := by
  have hnn : 0 ≤ dist x y / Real.sqrt 2 :=
    div_nonneg dist_nonneg (Real.sqrt_nonneg 2)
  have hed : Metric.hausdorffEDist (roots x) (roots y) ≤ ENNReal.ofReal (dist x y / Real.sqrt 2) := by
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro u hu
      obtain ⟨v, hv, hdist⟩ := exists_root_dist_le x y u hu
      exact ⟨v, hv, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist⟩
    · intro v hv
      obtain ⟨u, hu, hdist⟩ := exists_root_dist_le y x v hv
      refine ⟨u, hu, ?_⟩
      rw [edist_dist]
      rw [dist_comm y x] at hdist
      exact ENNReal.ofReal_le_ofReal hdist
  unfold Metric.hausdorffDist
  exact ENNReal.toReal_le_of_le_ofReal hnn hed

private lemma upperHemicontinuous_roots : UpperHemicontinuous roots := by
  apply UpperHemicontinuous.of_forall_isOpen
  intro x U hU hsub
  obtain ⟨u, hu_eq, _⟩ := roots_pair x
  have huU : u ∈ U := hsub (by rw [hu_eq]; simp)
  have hnuU : -u ∈ U := hsub (by rw [hu_eq]; simp)
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.isOpen_iff.mp hU u huU
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.isOpen_iff.mp hU (-u) hnuU
  let ε : ℝ := min r1 r2
  have hε_pos : 0 < ε := lt_min hr1_pos hr2_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε * Real.sqrt 2, mul_pos hε_pos hsqrt2_pos, ?_⟩
  intro y hy v hv
  obtain ⟨w, hw, hdist⟩ := exists_root_dist_le y x v hv
  have hdist_lt : dist v w < ε := by
    have h1 : dist y x / Real.sqrt 2 < ε := (div_lt_iff₀ hsqrt2_pos).mpr hy
    linarith
  rw [hu_eq, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact hr1 (lt_of_lt_of_le hdist_lt (min_le_left _ _))
  · exact hr2 (lt_of_lt_of_le hdist_lt (min_le_right _ _))

private lemma lowerHemicontinuous_roots : LowerHemicontinuous roots := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [Metric.isOpen_iff]
  intro x hx
  rcases hx with ⟨u, hu_roots, hu_U⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU u hu_U
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨r * Real.sqrt 2, mul_pos hr_pos hsqrt2_pos, ?_⟩
  intro y hy
  obtain ⟨v, hv_roots, hdist⟩ := exists_root_dist_le x y u hu_roots
  have hdist_lt : dist v u < r := by
    rw [dist_comm]
    have hy' : dist x y < r * Real.sqrt 2 := by rw [dist_comm]; exact hy
    have h1 : dist x y / Real.sqrt 2 < r := (div_lt_iff₀ hsqrt2_pos).mpr hy'
    linarith
  exact ⟨v, hv_roots, hr hdist_lt⟩

private lemma no_continuous_selection :
    ¬ ∃ g : Circle → Circle, Continuous g ∧ ∀ x, g x ∈ roots x := by
  rintro ⟨g, hg_cont, hg_mem⟩
  let h : ℝ → ℂ := fun t => (g (Circle.exp t) : ℂ) / Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))
  have hh_cont : Continuous h := by
    refine Continuous.div ?_ ?_ (fun t => Complex.exp_ne_zero _)
    · exact continuous_subtype_val.comp (hg_cont.comp Circle.exp.continuous)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))
  have hh_sq : ∀ t : ℝ, h t ^ 2 = 1 := by
    intro t
    dsimp only [h]
    rw [div_pow, ← circle_coe_sq, hg_mem (Circle.exp t), ← Complex.exp_nat_mul]
    have hexp_eq : ((Circle.exp t : Circle) : ℂ) = Complex.exp (Complex.I * (t : ℂ)) := by
      simp [Circle.coe_exp, mul_comm]
    have harg : (2 : ℕ) * (Complex.I * ((t / 2 : ℝ) : ℂ)) = Complex.I * (t : ℂ) := by
      push_cast; ring
    rw [hexp_eq, harg, div_self (Complex.exp_ne_zero _)]
  have hh_pm : ∀ t : ℝ, h t = 1 ∨ h t = -1 := fun t => by
    have := hh_sq t
    exact sq_eq_one_iff.mp this
  have hh_2pi : h (2 * Real.pi) = -h 0 := by
    dsimp only [h]
    have hexp2pi : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
      rw [Circle.exp_two_pi, Circle.exp_zero]
    rw [hexp2pi]
    have hden0 : Complex.exp (Complex.I * (((0 : ℝ) / 2 : ℝ) : ℂ)) = 1 := by
      simp
    have hden2pi : Complex.exp (Complex.I * ((2 * Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      have : (2 * Real.pi / 2 : ℝ) = Real.pi := by ring
      rw [this, mul_comm, Complex.exp_pi_mul_I]
    rw [hden0, hden2pi, div_one, div_neg, div_one]
  have hf_cont : ContinuousOn (fun t : ℝ => (h t).re) (Set.Icc 0 (2 * Real.pi)) :=
    (Complex.continuous_re.comp hh_cont).continuousOn
  have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hzero_val : ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (h t).re = 0 := by
    rcases hh_pm 0 with h0 | h0
    · have h2p : h (2 * Real.pi) = -1 := by rw [hh_2pi, h0]
      have hmem : (0 : ℝ) ∈ Set.Icc (h (2 * Real.pi)).re (h 0).re := by
        rw [h0, h2p]; norm_num
      exact intermediate_value_Icc' hpi_nn hf_cont hmem
    · have h2p : h (2 * Real.pi) = 1 := by rw [hh_2pi, h0]; norm_num
      have hmem : (0 : ℝ) ∈ Set.Icc (h 0).re (h (2 * Real.pi)).re := by
        rw [h0, h2p]; norm_num
      exact intermediate_value_Icc hpi_nn hf_cont hmem
  rcases hzero_val with ⟨t, _, ht⟩
  rcases hh_pm t with h1 | hm1
  · rw [h1, Complex.one_re] at ht; norm_num at ht
  · rw [hm1, Complex.neg_re, Complex.one_re] at ht; norm_num at ht

private lemma main_proof :
    (∀ x : Circle, ∃ u : Circle, roots x = {u, -u} ∧ u ≠ -u) ∧
    UpperHemicontinuous roots ∧ LowerHemicontinuous roots ∧
    (∀ x y : Circle, Metric.hausdorffDist (roots x) (roots y) ≤ dist x y / Real.sqrt 2) ∧
    ¬ ∃ g : Circle → Circle, Continuous g ∧ ∀ x, g x ∈ roots x :=
  ⟨roots_pair, upperHemicontinuous_roots, lowerHemicontinuous_roots,
    hausdorffDist_roots_le, no_continuous_selection⟩

end OMA.S_mo_104224.Proof

theorem OMA.solution : type_of% @OMA.S_mo_104224.main :=
  OMA.S_mo_104224.Proof.main_proof
