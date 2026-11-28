import OMAStatements.S_mo_364097

open Set MeasureTheory Metric Filter
open scoped Topology

namespace OMA.S_mo_364097.Proof

private lemma subset_thickening_of_hausdorffDist_lt {n : ℕ} {K H : Set (E n)}
    (hKc : IsCompact K) (hKne : K.Nonempty) (hHc : IsCompact H) (hHne : H.Nonempty)
    {δ : ℝ} (hδ : hausdorffDist K H < δ) :
    H ⊆ Metric.thickening δ K := by
  intro y hy
  rw [Metric.mem_thickening_iff_infDist_lt hKne]
  have h1 : infDist y K ≤ hausdorffDist H K :=
    Metric.infDist_le_hausdorffDist_of_mem hy (Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
      hHne hKne hHc.isBounded hKc.isBounded)
  rw [Metric.hausdorffDist_comm] at h1
  exact lt_of_le_of_lt h1 hδ

private lemma part1 {n : ℕ} (K : Set (E n)) (hKc : IsCompact K) (hKne : K.Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ H : Set (E n), IsCompact H → H.Nonempty →
      hausdorffDist K H < δ → vol H < vol K + ε := by
  intro ε hε
  let U : ℕ → Set (E n) := fun k => Metric.thickening (1 / ((k : ℝ) + 1)) K
  have hU_meas : ∀ k, NullMeasurableSet (U k) volume := fun k =>
    Metric.isOpen_thickening.measurableSet.nullMeasurableSet
  have hU_anti : Antitone U := by
    intro i j hij
    refine Metric.thickening_mono ?_ K
    have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact one_div_le_one_div_of_le h1 h2
  have hU0_fin : volume (U 0) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : E n)
    have hsub : U 0 ⊆ Metric.closedBall (0 : E n) (R + 2) := by
      intro x hx
      rw [Metric.mem_thickening_iff] at hx
      rcases hx with ⟨y, hyK, hxy⟩
      rw [Metric.mem_closedBall]
      have hy0 : dist y 0 ≤ R := hR hyK
      have h1 : dist x y < 1 := by simpa using hxy
      calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
        _ ≤ R + 2 := by linarith
    exact ne_top_of_le_ne_top (MeasureTheory.measure_closedBall_lt_top.ne) (measure_mono hsub)
  have hiInter : (⋂ k : ℕ, U k) = K := by
    apply Subset.antisymm
    · intro x hx
      rw [Set.mem_iInter] at hx
      rw [← hKc.isClosed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      have hxk := hx k
      rw [Metric.mem_thickening_iff] at hxk
      rcases hxk with ⟨y, hyK, hxy⟩
      exact ⟨y, hyK, lt_trans hxy hk⟩
    · intro x hx
      rw [Set.mem_iInter]
      intro k
      exact Metric.self_subset_thickening (by positivity) K hx
  have htend : Tendsto (fun k => volume (U k)) atTop (𝓝 (volume K)) := by
    rw [← hiInter]
    exact MeasureTheory.tendsto_measure_iInter_atTop hU_meas hU_anti ⟨0, hU0_fin⟩
  have hK_fin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have htend_real : Tendsto (fun k => volume.real (U k)) atTop (𝓝 (volume.real K)) :=
    (ENNReal.continuousAt_toReal hK_fin).tendsto.comp htend
  have hev : ∀ᶠ k in atTop, volume.real (U k) < volume.real K + ε :=
    htend_real.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun H hHc hHne hdist => ?_⟩
  have hsub : H ⊆ U k := subset_thickening_of_hausdorffDist_lt hKc hKne hHc hHne hdist
  have hle : volume.real H ≤ volume.real (U k) := by
    have hUk_fin : volume (U k) ≠ ⊤ :=
      ne_top_of_le_ne_top hU0_fin (measure_mono (hU_anti (Nat.zero_le k)))
    exact MeasureTheory.measureReal_mono hsub hUk_fin
  exact lt_of_le_of_lt hle hk

private lemma hausdorffDist_le_of_subset_cover {n : ℕ} {K H : Set (E n)}
    (hHK : H ⊆ K) {r : ℝ} (hr : 0 ≤ r) (hcov : ∀ x ∈ K, ∃ y ∈ H, dist x y ≤ r) :
    hausdorffDist K H ≤ r := by
  have hed : Metric.hausdorffEDist K H ≤ ENNReal.ofReal r := by
    refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx => ?_) (fun y hy => ?_)
    · rcases hcov x hx with ⟨y, hy, hxy⟩
      exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
    · exact ⟨y, hHK hy, by simp⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal hr] at hreal
  simpa only [Metric.hausdorffDist] using hreal

private lemma volume_slab_le {n : ℕ} {R s t : ℝ} (hR : 0 < R) (hst : s ≤ t) :
    volume.real {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ s < x.ofLp 0 ∧ x.ofLp 0 ≤ t} ≤
      (2 * R) ^ n * (t - s) := by
  let box : Set (Fin (n + 1) → ℝ) :=
    Set.pi Set.univ (fun i : Fin (n + 1) => if i = 0 then Ioc s t else Icc (-R) R)
  have hmeas_box : volume box = ∏ i : Fin (n + 1),
      volume (if i = 0 then Ioc s t else Icc (-R) R) :=
    MeasureTheory.volume_pi_pi _
  have hprod : (∏ i : Fin (n + 1), volume (if i = 0 then Ioc s t else Icc (-R) R)) =
      ENNReal.ofReal ((2 * R) ^ n * (t - s)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.succ_ne_zero, ↓reduceIte, Real.volume_Ioc, Real.volume_Icc]
    have h2R : R - -R = 2 * R := by ring
    simp only [h2R, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hsub : {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ s < x.ofLp 0 ∧ x.ofLp 0 ≤ t} ⊆
      (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹' box := by
    intro x ⟨hxR, hxs, hxt⟩
    intro i _
    by_cases hi : i = 0
    · subst hi; simpa using ⟨hxs, hxt⟩
    · simp only [hi, ↓reduceIte, Set.mem_Icc]
      exact abs_le.mp (hxR i)
  have hpres := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have hvol_pre : volume ((@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹' box) = volume box :=
    hpres.measure_preimage
      ((MeasurableSet.univ_pi (fun i => by split_ifs <;> [exact measurableSet_Ioc; exact measurableSet_Icc])).nullMeasurableSet)
  have hle_enn : volume {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ s < x.ofLp 0 ∧ x.ofLp 0 ≤ t} ≤
      ENNReal.ofReal ((2 * R) ^ n * (t - s)) := by
    calc volume {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ s < x.ofLp 0 ∧ x.ofLp 0 ≤ t}
        ≤ volume ((@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) ⁻¹' box) := measure_mono hsub
      _ = volume box := hvol_pre
      _ = ENNReal.ofReal ((2 * R) ^ n * (t - s)) := by rw [hmeas_box, hprod]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hst))] at hreal
  exact hreal

private lemma part2 {n : ℕ} (K : Set (E n)) (hKc : IsCompact K) (hKne : K.Nonempty) :
    ∀ m : ℝ, m ∈ Icc 0 (vol K) ↔ ∀ δ : ℝ, 0 < δ → ∃ H : Set (E n),
      IsCompact H ∧ H.Nonempty ∧ hausdorffDist K H < δ ∧ vol H = m := by
  intro m
  constructor
  · intro hm δ hδ
    have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (δ / 2) := fun x hx =>
      Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hδ))
    obtain ⟨F, hFK, hFfin, hFcov⟩ :=
      hKc.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      have hx₀' := hFcov hx₀
      rw [Set.mem_iUnion₂] at hx₀'
      rcases hx₀' with ⟨y, hyF, _⟩
      exact ⟨y, hyF⟩
    have hKbd := hKc.isBounded
    obtain ⟨R₀, hR₀⟩ := hKbd.subset_closedBall (0 : E n)
    set R := max R₀ 1 + 1
    have hR_pos : 0 < R := by positivity
    have hKR : ∀ x ∈ K, ∀ i : Fin (n + 1), |x.ofLp i| < R := by
      intro x hx i
      have hnorm : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
      have hi : |x.ofLp i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hmax : R₀ ≤ max R₀ 1 := le_max_left _ _
      linarith
    let S : ℝ → Set (E n) := fun t => K ∩ {x : E n | x.ofLp 0 ≤ t}
    let H : ℝ → Set (E n) := fun t => F ∪ S t
    have hF_vol : volume F = 0 := hFfin.measure_zero volume
    have hH_vol : ∀ t : ℝ, vol (H t) = vol (S t) := by
      intro t
      simp only [vol, H]
      have h1 : volume (F ∪ S t) = volume (S t) := by
        apply le_antisymm
        · calc volume (F ∪ S t) ≤ volume F + volume (S t) := measure_union_le _ _
            _ = volume (S t) := by rw [hF_vol, zero_add]
        · exact measure_mono Set.subset_union_right
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, h1]
    have hH_comp : ∀ t : ℝ, IsCompact (H t) := by
      intro t
      have hcl : IsClosed {x : E n | x.ofLp 0 ≤ t} :=
        isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0)) continuous_const
      exact hFfin.isCompact.union (hKc.inter_right hcl)
    have hH_ne : ∀ t : ℝ, (H t).Nonempty := fun t => hFne.mono Set.subset_union_left
    have hH_dist : ∀ t : ℝ, hausdorffDist K (H t) < δ := by
      intro t
      have hHK : H t ⊆ K := Set.union_subset hFK Set.inter_subset_left
      have hle : hausdorffDist K (H t) ≤ δ / 2 := by
        refine hausdorffDist_le_of_subset_cover hHK (le_of_lt (half_pos hδ)) (fun x hx => ?_)
        have hx' := hFcov hx
        rw [Set.mem_iUnion₂] at hx'
        rcases hx' with ⟨y, hyF, hxy⟩
        exact ⟨y, Or.inl hyF, le_of_lt (by simpa [Metric.mem_ball] using hxy)⟩
      linarith
    have hS_negR : vol (S (-R)) = 0 := by
      have hemp : S (-R) = ∅ := by
        ext x
        simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]
        intro hx
        exact (abs_lt.mp (hKR x hx 0)).1
      simp [vol, hemp]
    have hS_posR : vol (S R) = vol K := by
      have heq : S R = K := by
        ext x
        simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_left_iff_imp]
        intro hx
        exact le_of_lt (abs_lt.mp (hKR x hx 0)).2
      rw [heq]
    have hcont : Continuous (fun t : ℝ => vol (S t)) := by
      refine Metric.continuous_iff.mpr (fun t η hη => ?_)
      let C := (2 * R) ^ n + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨η / C, div_pos hη hC_pos, fun s hs => ?_⟩
      have hlip : ∀ u v : ℝ, u ≤ v → vol (S v) - vol (S u) ≤ (2 * R) ^ n * (v - u) := by
        intro u v huv
        have hsub_uv : S u ⊆ S v := fun x ⟨hxK, hxu⟩ => ⟨hxK, le_trans hxu huv⟩
        have hSv_fin : volume (S v) ≠ ⊤ :=
          ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
        have hSu_meas : MeasurableSet (S u) := by
          have hcl : IsClosed {x : E n | x.ofLp 0 ≤ u} :=
            isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0) continuous_const
          exact hKc.isClosed.measurableSet.inter hcl.measurableSet
        have hSu_fin : volume (S u) ≠ ⊤ :=
          ne_top_of_le_ne_top hSv_fin (measure_mono hsub_uv)
        have hdiff_eq : vol (S v) - vol (S u) = vol (S v \ S u) := by
          simp only [vol, MeasureTheory.measureReal_def]
          rw [MeasureTheory.measure_diff hsub_uv hSu_meas.nullMeasurableSet hSu_fin,
            ENNReal.toReal_sub_of_le (measure_mono hsub_uv) hSv_fin]
        rw [hdiff_eq]
        have hdiff_sub : S v \ S u ⊆
            {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ u < x.ofLp 0 ∧ x.ofLp 0 ≤ v} := by
          intro x ⟨⟨hxK, hxv⟩, hnot⟩
          refine ⟨fun i => le_of_lt (hKR x hxK i), ?_, hxv⟩
          by_contra hle
          exact hnot ⟨hxK, not_lt.mp hle⟩
        have hslab_fin : volume {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ u < x.ofLp 0 ∧ x.ofLp 0 ≤ v} ≠ ⊤ := by
          have hbd : Bornology.IsBounded {x : E n | (∀ i, |x.ofLp i| ≤ R) ∧ u < x.ofLp 0 ∧ x.ofLp 0 ≤ v} := by
            rw [Metric.isBounded_iff_subset_closedBall (0 : E n)]
            refine ⟨Real.sqrt ((n + 1 : ℕ) * R ^ 2), fun x ⟨hxR, _⟩ => ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖x‖ ^ 2 ≤ (n + 1 : ℕ) * R ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              calc ∑ i : Fin (n + 1), ‖x.ofLp i‖ ^ 2
                  ≤ ∑ _i : Fin (n + 1), R ^ 2 := by
                    refine Finset.sum_le_sum (fun i _ => ?_)
                    rw [Real.norm_eq_abs]
                    exact sq_le_sq' (by linarith [abs_nonneg (x.ofLp i), hxR i]) (hxR i)
                _ = (n + 1 : ℕ) * R ^ 2 := by simp
            exact Real.le_sqrt_of_sq_le hsq
          exact hbd.measure_lt_top.ne
        exact le_trans (MeasureTheory.measureReal_mono hdiff_sub hslab_fin) (volume_slab_le hR_pos huv)
      have hmono : ∀ u v : ℝ, u ≤ v → vol (S u) ≤ vol (S v) := by
        intro u v huv
        have hSv_fin : volume (S v) ≠ ⊤ :=
          ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
        exact MeasureTheory.measureReal_mono (fun x ⟨hxK, hxu⟩ => ⟨hxK, le_trans hxu huv⟩) hSv_fin
      rw [Real.dist_eq] at hs ⊢
      rcases le_total s t with hst | hts
      · have h1 := hlip s t hst
        have h2 := hmono s t hst
        rw [abs_of_nonpos (by linarith)]
        have hst' : t - s < η / C := by rw [abs_of_nonpos (by linarith)] at hs; linarith
        have hbound : (2 * R) ^ n * (t - s) < C * (η / C) := by
          have : (2 * R) ^ n < C := by linarith
          nlinarith [sub_nonneg.mpr hst]
        rw [mul_div_cancel₀ _ hC_pos.ne'] at hbound
        linarith
      · have h1 := hlip t s hts
        have h2 := hmono t s hts
        rw [abs_of_nonneg (by linarith)]
        have hts' : s - t < η / C := by rw [abs_of_nonneg (by linarith)] at hs; linarith
        have hbound : (2 * R) ^ n * (s - t) < C * (η / C) := by
          have : (2 * R) ^ n < C := by linarith
          nlinarith [sub_nonneg.mpr hts]
        rw [mul_div_cancel₀ _ hC_pos.ne'] at hbound
        linarith
    have hm' : m ∈ Icc (vol (S (-R))) (vol (S R)) := by rwa [hS_negR, hS_posR]
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hcont.continuousOn hm'
    exact ⟨H t₀, hH_comp t₀, hH_ne t₀, hH_dist t₀, by rw [hH_vol t₀]; exact ht₀⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · obtain ⟨H, _, _, _, hHm⟩ := hall 1 zero_lt_one
      rw [← hHm]
      exact MeasureTheory.measureReal_nonneg
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨δ, hδ, hup⟩ := part1 K hKc hKne ε hε
      obtain ⟨H, hHc, hHne, hdist, hHm⟩ := hall δ hδ
      rw [← hHm]
      exact le_of_lt (hup H hHc hHne hdist)

private lemma part3 {n : ℕ} (K : Set (E n)) (hKc : IsCompact K) (hKne : K.Nonempty) :
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ H : Set (E n), IsCompact H → H.Nonempty →
      hausdorffDist K H < δ → |vol H - vol K| < ε) ↔ vol K = 0 := by
  constructor
  · intro hcont
    by_contra hne
    have hpos : 0 < vol K := lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hne)
    obtain ⟨δ, hδ, hclose⟩ := hcont (vol K / 2) (half_pos hpos)
    have h0mem : (0 : ℝ) ∈ Icc 0 (vol K) := ⟨le_rfl, le_of_lt hpos⟩
    obtain ⟨H, hHc, hHne, hdist, hH0⟩ := (part2 K hKc hKne 0).mp h0mem δ hδ
    have hlt := hclose H hHc hHne hdist
    rw [hH0, zero_sub, abs_neg, abs_of_pos hpos] at hlt
    linarith
  · intro hK0 ε hε
    obtain ⟨δ, hδ, hup⟩ := part1 K hKc hKne ε hε
    refine ⟨δ, hδ, fun H hHc hHne hdist => ?_⟩
    have hlt := hup H hHc hHne hdist
    rw [hK0, zero_add] at hlt
    rw [hK0, sub_zero, abs_of_nonneg (show 0 ≤ vol H from MeasureTheory.measureReal_nonneg)]
    exact hlt

private lemma main_proof : ∀ {n : ℕ} (K : Set (E n)), IsCompact K → K.Nonempty →
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ H : Set (E n), IsCompact H → H.Nonempty →
      hausdorffDist K H < δ → vol H < vol K + ε) ∧
    (∀ m : ℝ, m ∈ Icc 0 (vol K) ↔ ∀ δ : ℝ, 0 < δ → ∃ H : Set (E n),
      IsCompact H ∧ H.Nonempty ∧ hausdorffDist K H < δ ∧ vol H = m) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ H : Set (E n), IsCompact H → H.Nonempty →
      hausdorffDist K H < δ → |vol H - vol K| < ε) ↔ vol K = 0) :=
  fun K hKc hKne => ⟨part1 K hKc hKne, part2 K hKc hKne, part3 K hKc hKne⟩

end OMA.S_mo_364097.Proof

theorem OMA.solution : type_of% @OMA.S_mo_364097.main :=
  OMA.S_mo_364097.Proof.main_proof
