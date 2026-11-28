import OMAStatements.S_mo_360301

open Set Metric

namespace OMA.S_mo_360301.Proof

private lemma family_Ioo {a b : ℝ} (hab : a < b) : Family (Ioo a b) := by
  refine ⟨⟨(a + b) / 2, by constructor <;> linarith⟩, isBounded_Ioo a b, isOpen_Ioo, ?_,
    a, b, a, b, (union_self _).symm⟩
  rw [closure_Ioo hab.ne, interior_Icc]

private lemma closure_two_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (Ioo a b ∪ Ioo c d) = Icc a b ∪ Icc c d := by
  rw [closure_union, closure_Ioo hab.ne, closure_Ioo hcd.ne]

private lemma family_two_Ioo {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Family (Ioo a b ∪ Ioo c d) := by
  refine ⟨⟨(a + b) / 2, Or.inl ⟨by linarith, by linarith⟩⟩,
    (isBounded_Ioo a b).union (isBounded_Ioo c d),
    isOpen_Ioo.union isOpen_Ioo, ?_, a, b, c, d, rfl⟩
  rw [closure_two_Ioo hab hcd]
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    have hxmem : x ∈ Icc a b ∪ Icc c d := hball (Metric.mem_ball_self hr)
    have hmem : ∀ y, |y - x| < r → y ∈ Icc a b ∪ Icc c d := fun y hy =>
      hball (by simpa [Real.dist_eq] using hy)
    rcases hxmem with ⟨hxa, hxb⟩ | ⟨hxc, hxd⟩
    · have hxa' : a < x := by
        by_contra h
        have hx_eq : x = a := le_antisymm (not_lt.mp h) hxa
        subst x
        have hy := hmem (a - r / 2) (by
          rw [show a - r / 2 - a = -(r / 2) from by ring, abs_neg,
            abs_of_pos (half_pos hr)]
          linarith)
        rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hxb' : x < b := by
        by_contra h
        have hx_eq : x = b := le_antisymm hxb (not_lt.mp h)
        subst x
        set e := min (r / 2) ((c - b) / 2)
        have he0 : 0 < e := lt_min (half_pos hr) (half_pos (sub_pos.mpr hbc))
        have her : e < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hec : e < c - b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hy := hmem (b + e) (by
          rw [show b + e - b = e from by ring, abs_of_pos he0]
          exact her)
        rcases hy with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
      exact Or.inl ⟨hxa', hxb'⟩
    · have hxc' : c < x := by
        by_contra h
        have hx_eq : x = c := le_antisymm (not_lt.mp h) hxc
        subst x
        set e := min (r / 2) ((c - b) / 2)
        have he0 : 0 < e := lt_min (half_pos hr) (half_pos (sub_pos.mpr hbc))
        have her : e < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hec : e < c - b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hy := hmem (c - e) (by
          rw [show c - e - c = -e from by ring, abs_neg, abs_of_pos he0]
          exact her)
        rcases hy with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
      have hxd' : x < d := by
        by_contra h
        have hx_eq : x = d := le_antisymm hxd (not_lt.mp h)
        subst x
        have hy := hmem (d + r / 2) (by
          rw [show d + r / 2 - d = r / 2 from by ring, abs_of_pos (half_pos hr)]
          linarith)
        rcases hy with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
      exact Or.inr ⟨hxc', hxd'⟩
  · exact interior_maximal (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isOpen_Ioo.union isOpen_Ioo)

private lemma hausdorffDist_le_of_mem_dist {s t : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r)
    (ht : ∀ y ∈ t, ∃ x ∈ s, dist x y ≤ r) :
    hausdorffDist s t ≤ r := by
  have hed : Metric.hausdorffEDist s t ≤ ENNReal.ofReal r := by
    refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx => ?_) (fun y hy => ?_)
    · rcases hs x hx with ⟨y, hy, hxy⟩
      exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
    · rcases ht y hy with ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal hr] at hreal
  simpa only [Metric.hausdorffDist] using hreal

private lemma hausdorffDist_gap_base {t δ : ℝ} (hδ : 0 < δ) (h1 : 0 < t - δ) (h2 : t + δ < 3) :
    hausdorffDist (Icc (0 : ℝ) 3) (Icc 0 (t - δ) ∪ Icc (t + δ) 3) ≤ δ := by
  refine hausdorffDist_le_of_mem_dist (le_of_lt hδ) ?_ ?_
  · intro x hx
    by_cases hxl : x ≤ t - δ
    · exact ⟨x, Or.inl ⟨hx.1, hxl⟩, by simp [le_of_lt hδ]⟩
    · by_cases hxr : t + δ ≤ x
      · exact ⟨x, Or.inr ⟨hxr, hx.2⟩, by simp [le_of_lt hδ]⟩
      · by_cases hxm : x ≤ t
        · refine ⟨t - δ, Or.inl ⟨le_of_lt h1, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_le]; constructor <;> linarith
        · refine ⟨t + δ, Or.inr ⟨le_rfl, le_of_lt h2⟩, ?_⟩
          rw [Real.dist_eq, abs_le]; constructor <;> linarith
  · intro y hy
    rcases hy with ⟨hy0, hyl⟩ | ⟨hyr, hy3⟩
    · exact ⟨y, ⟨hy0, by linarith⟩, by simp [le_of_lt hδ]⟩
    · exact ⟨y, ⟨by linarith, hy3⟩, by simp [le_of_lt hδ]⟩

private lemma hausdorffDist_gap_shift {t t' δ : ℝ} (h1 : 0 < t - δ) (h2 : t + δ < 3)
    (h1' : 0 < t' - δ) (h2' : t' + δ < 3) :
    hausdorffDist (Icc (0 : ℝ) (t - δ) ∪ Icc (t + δ) 3)
      (Icc (0 : ℝ) (t' - δ) ∪ Icc (t' + δ) 3) ≤ |t - t'| := by
  have hab : ∀ u v : ℝ, 0 < u - δ → u + δ < 3 → 0 < v - δ → v + δ < 3 →
      ∀ x ∈ Icc (0 : ℝ) (u - δ) ∪ Icc (u + δ) 3,
        ∃ y ∈ Icc (0 : ℝ) (v - δ) ∪ Icc (v + δ) 3, dist x y ≤ |u - v| := by
    intro u v hu1 hu2 hv1 hv2 x hx
    rcases hx with ⟨hx0, hxu⟩ | ⟨hxu, hx3⟩
    · refine ⟨min x (v - δ), Or.inl ⟨le_min hx0 (le_of_lt hv1), min_le_right _ _⟩, ?_⟩
      rw [Real.dist_eq]
      by_cases hxv : x ≤ v - δ
      · rw [min_eq_left hxv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right (le_of_not_ge hxv), abs_of_nonneg (by linarith)]
        have hle : u - v ≤ |u - v| := le_abs_self _
        linarith
    · refine ⟨max x (v + δ), Or.inr ⟨le_max_right _ _, max_le hx3 (le_of_lt hv2)⟩, ?_⟩
      rw [Real.dist_eq]
      by_cases hxv : v + δ ≤ x
      · rw [max_eq_left hxv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right (le_of_not_ge hxv), abs_of_nonpos (by linarith)]
        have hle : -(u - v) ≤ |u - v| := neg_le_abs _
        linarith
  refine hausdorffDist_le_of_mem_dist (abs_nonneg _) (hab t t' h1 h2 h1' h2') ?_
  intro y hy
  rcases hab t' t h1' h2' h1 h2 y hy with ⟨x, hx, hxy⟩
  refine ⟨x, hx, ?_⟩
  rw [dist_comm, abs_sub_comm]
  exact hxy

private lemma not_continuous (s : Set ℝ → ℝ) (hs : ∀ G, Family G → s G ∈ G) :
    ∃ G, Family G ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ H, Family H ∧ hausdorffDist (closure G) (closure H) < δ ∧ ε ≤ dist (s G) (s H) := by
  by_contra hcont
  push_neg at hcont
  have hG0 : Family (Ioo (0 : ℝ) 3) := family_Ioo (by norm_num)
  set c := s (Ioo (0 : ℝ) 3)
  have hc : c ∈ Ioo (0 : ℝ) 3 := hs _ hG0
  set ε := min c (3 - c) / 2
  have hε0 : 0 < ε := by
    have : 0 < min c (3 - c) := lt_min hc.1 (sub_pos.mpr hc.2)
    dsimp only [ε]; linarith
  rcases hcont (Ioo (0 : ℝ) 3) hG0 ε hε0 with ⟨δ₀, hδ₀, hclose⟩
  set δ := min (δ₀ / 2) (ε / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε0)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_half_ε : δ ≤ ε / 2 := min_le_right _ _
  let H : ℝ → Set ℝ := fun t => Ioo (0 : ℝ) (t - δ) ∪ Ioo (t + δ) 3
  have ht_bounds : ∀ t ∈ Icc (c - ε) (c + ε), 0 < t - δ ∧ t + δ < 3 := by
    intro t ht
    have hεc : ε ≤ c / 2 := by
      have : min c (3 - c) ≤ c := min_le_left _ _
      dsimp only [ε]; linarith
    have hε3 : ε ≤ (3 - c) / 2 := by
      have : min c (3 - c) ≤ 3 - c := min_le_right _ _
      dsimp only [ε]; linarith
    constructor <;> linarith [ht.1, ht.2]
  have hH_fam : ∀ t ∈ Icc (c - ε) (c + ε), Family (H t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht_bounds t ht
    exact family_two_Ioo h1 (by linarith) h2
  have hH_s : ∀ t ∈ Icc (c - ε) (c + ε), dist c (s (H t)) < ε := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht_bounds t ht
    refine hclose (H t) (hH_fam t ht) ?_
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 3), closure_two_Ioo h1 h2]
    exact lt_of_le_of_lt (hausdorffDist_gap_base hδ0 h1 h2) hδ_lt
  have hcont_g : ContinuousOn (fun t => s (H t) - t) (Icc (c - ε) (c + ε)) := by
    have hcont_s : ContinuousOn (fun t => s (H t)) (Icc (c - ε) (c + ε)) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      rcases hcont (H t) (hH_fam t ht) η hη with ⟨ρ, hρ, hρ_bound⟩
      refine ⟨ρ, hρ, fun t' ht' hdist => ?_⟩
      obtain ⟨h1, h2⟩ := ht_bounds t ht
      obtain ⟨h1', h2'⟩ := ht_bounds t' ht'
      have hd : hausdorffDist (closure (H t)) (closure (H t')) < ρ := by
        rw [closure_two_Ioo h1 h2, closure_two_Ioo h1' h2']
        calc hausdorffDist (Icc 0 (t - δ) ∪ Icc (t + δ) 3)
              (Icc 0 (t' - δ) ∪ Icc (t' + δ) 3)
            ≤ |t - t'| := hausdorffDist_gap_shift h1 h2 h1' h2'
          _ = dist t' t := by rw [Real.dist_eq, abs_sub_comm]
          _ < ρ := hdist
      rw [dist_comm]
      exact hρ_bound (H t') (hH_fam t' ht') hd
    exact hcont_s.sub continuousOn_id
  have hleft_mem : c - ε ∈ Icc (c - ε) (c + ε) := ⟨le_rfl, by linarith⟩
  have hright_mem : c + ε ∈ Icc (c - ε) (c + ε) := ⟨by linarith, le_rfl⟩
  have hleft_pos : 0 < s (H (c - ε)) - (c - ε) := by
    have hd := hH_s (c - ε) hleft_mem
    rw [Real.dist_eq, abs_lt] at hd
    have hmem := hs (H (c - ε)) (hH_fam (c - ε) hleft_mem)
    rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  have hright_neg : s (H (c + ε)) - (c + ε) < 0 := by
    have hd := hH_s (c + ε) hright_mem
    rw [Real.dist_eq, abs_lt] at hd
    have hmem := hs (H (c + ε)) (hH_fam (c + ε) hright_mem)
    rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  have hzero : (0 : ℝ) ∈ Icc (s (H (c + ε)) - (c + ε)) (s (H (c - ε)) - (c - ε)) :=
    ⟨le_of_lt hright_neg, le_of_lt hleft_pos⟩
  have hivt := intermediate_value_Icc' (show c - ε ≤ c + ε by linarith) hcont_g hzero
  rcases hivt with ⟨t₀, ht₀, ht₀_eq⟩
  have hst₀ : s (H t₀) = t₀ := sub_eq_zero.mp ht₀_eq
  have hmem := hs (H t₀) (hH_fam t₀ ht₀)
  rw [hst₀] at hmem
  rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith

private lemma main_proof :
    ∀ s : Set ℝ → ℝ, (∀ G, Family G → s G ∈ G) →
      (∃ G, Family G ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ H, Family H ∧ hausdorffDist (closure G) (closure H) < δ ∧ ε ≤ dist (s G) (s H)) ∧
      (∀ C : ℝ, 0 ≤ C → ∃ G H, Family G ∧ Family H ∧
        C * hausdorffDist (closure G) (closure H) < dist (s G) (s H)) := by
  intro s hs
  have h1 := not_continuous s hs
  refine ⟨h1, ?_⟩
  intro C hC
  rcases h1 with ⟨G, hG, ε, hε, hjump⟩
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  rcases hjump (ε / (C + 1)) hδ with ⟨H, hH, hdist, hsdist⟩
  refine ⟨G, H, hG, hH, ?_⟩
  have hmul : C * hausdorffDist (closure G) (closure H) ≤ C * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hdist) hC
  have hlt : C * (ε / (C + 1)) < ε := by
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    nlinarith
  linarith

end OMA.S_mo_360301.Proof

theorem OMA.solution : type_of% @OMA.S_mo_360301.main :=
  OMA.S_mo_360301.Proof.main_proof
