import OMAStatements.S_mo_156321

open Set Filter Topology

namespace OMA.S_mo_156321.Disproof

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private lemma two_ne_top : (2 : ENNReal) ≠ ⊤ := by norm_num

private lemma two_pos : (0 : ENNReal) < 2 := by norm_num

private noncomputable def basis (n : ℕ) : H := lp.single 2 n (1 : ℝ)

private lemma norm_basis (n : ℕ) : ‖basis n‖ = 1 := by
  simp [basis, lp.norm_single]

private lemma basis_apply (n m : ℕ) : (basis n : ℕ → ℝ) m = if m = n then 1 else 0 := by
  simp [basis, lp.single_apply, Pi.single_apply, eq_comm]

private lemma separable_H : TopologicalSpace.SeparableSpace H := by
  let f : (ℕ →₀ ℚ) → H := fun q => q.sum fun n r => (r : ℝ) • basis n
  refine ⟨⟨Set.range f, Set.countable_range f, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hhas : HasSum (fun n : ℕ => lp.single 2 n ((x : ℕ → ℝ) n)) x :=
    lp.hasSum_single two_ne_top x
  have htend := hhas.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (by linarith)
  have hN0 := hN N le_rfl
  rw [dist_eq_norm] at hN0
  have hrat : ∀ n : ℕ, ∃ r : ℚ, |(r : ℝ) - (x : ℕ → ℝ) n| < ε / (2 * (N + 1 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ) < ε / (2 * (N + 1 : ℝ)) := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (x : ℕ → ℝ) n - ε / (2 * (N + 1 : ℝ)) <
      (x : ℕ → ℝ) n + ε / (2 * (N + 1 : ℝ)) by linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hrat
  let q : ℕ →₀ ℚ := ∑ n ∈ Finset.range N, Finsupp.single n (r n)
  have hfq : f q = ∑ n ∈ Finset.range N, ((r n : ℝ) • basis n) := by
    dsimp only [f, q]
    have hlin : ∀ (s : Finset ℕ),
        (∑ n ∈ s, Finsupp.single n (r n)).sum (fun n (c : ℚ) => (c : ℝ) • basis n) =
        ∑ n ∈ s, (r n : ℝ) • basis n := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [Finsupp.sum_add_index']
        · rw [Finsupp.sum_single_index (by simp), ih]
        · intro _; simp
        · intro _ _ _; rw [Rat.cast_add, add_smul]
    exact hlin (Finset.range N)
  have hsingle : ∀ n : ℕ, lp.single 2 n ((x : ℕ → ℝ) n) = ((x : ℕ → ℝ) n) • basis n := by
    intro n
    ext m
    simp [basis, lp.coeFn_smul, lp.single_apply, Pi.single_apply]
  have hdiff : ‖f q - ∑ n ∈ Finset.range N, lp.single 2 n ((x : ℕ → ℝ) n)‖ < ε / 2 := by
    rw [hfq]
    simp_rw [hsingle]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.range N, ((r n : ℝ) • basis n - ((x : ℕ → ℝ) n) • basis n)‖
        ≤ ∑ n ∈ Finset.range N, ‖(r n : ℝ) • basis n - ((x : ℕ → ℝ) n) • basis n‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, |(r n : ℝ) - (x : ℕ → ℝ) n| := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_basis, mul_one]
      _ ≤ ∑ _n ∈ Finset.range N, (ε / (2 * (N + 1 : ℝ))) :=
          Finset.sum_le_sum fun n _ => (hr n).le
      _ = (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) := by simp
      _ < ε / 2 := by
          have hpos : (0 : ℝ) < 2 * (N + 1 : ℝ) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
          nlinarith
  refine ⟨f q, ?_, Set.mem_range_self q⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖f q - x‖
      = ‖(f q - ∑ n ∈ Finset.range N, lp.single 2 n ((x : ℕ → ℝ) n)) +
          ((∑ n ∈ Finset.range N, lp.single 2 n ((x : ℕ → ℝ) n)) - x)‖ := by
        congr 1; abel
    _ ≤ ‖f q - ∑ n ∈ Finset.range N, lp.single 2 n ((x : ℕ → ℝ) n)‖ +
          ‖(∑ n ∈ Finset.range N, lp.single 2 n ((x : ℕ → ℝ) n)) - x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hN0
    _ = ε := by ring

private noncomputable def aSeq (n : ℕ) : H := (1 / ((n + 1 : ℕ) : ℝ)) • basis n

private lemma aSeq_apply (n m : ℕ) :
    (aSeq n : ℕ → ℝ) m = if m = n then 1 / ((n + 1 : ℕ) : ℝ) else 0 := by
  simp only [aSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis_apply]
  split_ifs <;> simp

private lemma aSeq_tendsto_zero : Filter.Tendsto aSeq Filter.atTop (nhds (0 : H)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun n : ℕ => ‖aSeq n‖) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
    ext n
    rw [aSeq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_basis, mul_one]
    push_cast
    rfl
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private noncomputable def zVec : H :=
  ⟨fun n => (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ), by
    change Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    rw [Real.norm_eq_abs, sq_abs]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      div_le_self (by positivity) h1
    have hsq : ((1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have h4 : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
      norm_num
      rw [pow_succ]
      have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
      linarith
    exact hsq.trans h4⟩

private lemma zVec_apply (n : ℕ) :
    (zVec : ℕ → ℝ) n = (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := rfl

private lemma disproof_main :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (A : Set E),
      IsCompact A → IsCompact (convexHull ℝ A)) := by
  intro hmain
  haveI : TopologicalSpace.SeparableSpace H := separable_H
  let A : Set H := insert (0 : H) (Set.range aSeq)
  have hA_compact : IsCompact A := aSeq_tendsto_zero.isCompact_insert_range
  have hC_compact : IsCompact (convexHull ℝ A) := hmain H A hA_compact
  have hC_closed : IsClosed (convexHull ℝ A) := hC_compact.isClosed
  let y : ℕ → H := fun N => ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ (n + 1)) • aSeq n
  have hy_mem : ∀ N : ℕ, y N ∈ convexHull ℝ A := by
    intro N
    have hsum_geom : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    let s : Finset (Option ℕ) := insert none ((Finset.range N).image some)
    let w : Option ℕ → ℝ := fun o => match o with
      | none => (1 / 2 : ℝ) ^ N
      | some n => (1 / 2 : ℝ) ^ (n + 1)
    let p : Option ℕ → H := fun o => match o with
      | none => 0
      | some n => aSeq n
    have hnone : (none : Option ℕ) ∉ (Finset.range N).image some := by simp
    have hw_nn : ∀ i ∈ s, 0 ≤ w i := by
      intro i _
      cases i with
      | none => positivity
      | some n => positivity
    have hw_sum : ∑ i ∈ s, w i = 1 := by
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      dsimp only [w]
      rw [hsum_geom]
      ring
    have hp_mem : ∀ i ∈ s, p i ∈ convexHull ℝ A := by
      intro i _
      apply subset_convexHull ℝ A
      cases i with
      | none => exact Set.mem_insert 0 _
      | some n => exact Set.mem_insert_of_mem 0 (Set.mem_range_self n)
    have hcomb : ∑ i ∈ s, w i • p i = y N := by
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      dsimp only [w, p, y]
      simp
    rw [← hcomb]
    exact (convex_convexHull ℝ A).sum_mem hw_nn hw_sum hp_mem
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds zVec) := by
    have hhas : HasSum (fun n : ℕ => lp.single 2 n ((zVec : ℕ → ℝ) n)) zVec :=
      lp.hasSum_single two_ne_top zVec
    have hterm : (fun n : ℕ => lp.single 2 n ((zVec : ℕ → ℝ) n)) =
        fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) • aSeq n := by
      ext n m
      simp only [lp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        aSeq_apply, zVec_apply]
      by_cases h : m = n
      · subst h; simp; ring
      · have h' : n ≠ m := Ne.symm h
        simp [h, h']
    rw [hterm] at hhas
    exact hhas.tendsto_sum_nat
  have hz_mem : zVec ∈ convexHull ℝ A :=
    hC_closed.mem_of_tendsto hy_tend (Filter.Eventually.of_forall hy_mem)
  rw [convexHull_eq] at hz_mem
  rcases hz_mem with ⟨ι, s, w, p, _, hw_sum, hpA, hcomb⟩
  have hfin : ∃ M : ℕ, ∀ i ∈ s, (p i : ℕ → ℝ) M = 0 := by
    have hex : ∀ i ∈ s, ∃ k : ℕ, ∀ m ≥ k, (p i : ℕ → ℝ) m = 0 := by
      intro i hi
      rcases hpA i hi with h0 | ⟨k, hk⟩
      · exact ⟨0, fun m _ => by simp [h0]⟩
      · refine ⟨k + 1, fun m hm => ?_⟩
        rw [← hk, aSeq_apply, if_neg (by omega)]
    choose k hk using hex
    refine ⟨s.attach.sup (fun i => k i.1 i.2), fun i hi => ?_⟩
    have hle : k i hi ≤ s.attach.sup (fun j => k j.1 j.2) :=
      Finset.le_sup (f := fun j : {x // x ∈ s} => k j.1 j.2) (Finset.mem_attach s ⟨i, hi⟩)
    exact hk i hi _ hle
  rcases hfin with ⟨M, hM⟩
  have hsum_apply : ∀ (t : Finset ι) (g : ι → H),
      ((∑ i ∈ t, g i : H) : ℕ → ℝ) M = ∑ i ∈ t, ((g i : H) : ℕ → ℝ) M := by
    intro t g
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  have hzM : (zVec : ℕ → ℝ) M = 0 := by
    rw [← hcomb]
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul]
    rw [hsum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hM i hi, mul_zero]
  rw [zVec_apply] at hzM
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ) := by positivity
  linarith

end OMA.S_mo_156321.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156321.main) :=
  OMA.S_mo_156321.Disproof.disproof_main
