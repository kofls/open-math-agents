import OMAStatements.S_mo_428655

namespace OMA.P_mo_428655

open Matrix OMA.S_mo_428655

private theorem det_realify {n : ℕ} (A : Mat n) :
    (realify A).det = (A.det : ℝ) := by
  simpa [realify] using (RingHom.map_det (Int.castRingHom ℝ) A).symm

private theorem realify_add {n : ℕ} (A B : Mat n) :
    realify (A + B) = realify A + realify B := by
  ext i j
  simp [realify]

private theorem realify_smul {n : ℕ} (k : ℤ) (A : Mat n) :
    realify (k • A) = (k : ℝ) • realify A := by
  ext i j
  simp only [realify, Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom]
  simp [zsmul_eq_mul, smul_eq_mul]

private theorem realify_transpose {n : ℕ} (A : Mat n) :
    realify Aᵀ = (realify A)ᵀ := by
  ext i j
  simp [realify]

private theorem realify_mul {n : ℕ} (A B : Mat n) :
    realify (A * B) = realify A * realify B := by
  simpa [realify] using ((Int.castRingHom ℝ).mapMatrix.map_mul A B)

private theorem det_ne_zero_of_posDef {m : ℕ} {B : Mat m} (hB : (realify B).PosDef) :
    B.det ≠ 0 := by
  intro hdet
  have hrdet : (realify B).det = 0 := by rw [det_realify, hdet, Int.cast_zero]
  obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hrdet
  have hpos := hB.dotProduct_mulVec_pos hv0
  rw [hBv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem part1 :
    ∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ A.det = 0 ∧
      ∀ (m : ℕ) (B : Mat m), ¬ works A B := by
  refine ⟨!![-1, 0; 0, 0], ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨-1, by norm_num, ![1, 0], ?_, ?_⟩
    · intro h
      have := congr_fun h 0
      norm_num at this
    · ext i
      fin_cases i <;> simp [realify, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]
  · intro m B ⟨hpos, hdvd⟩
    have hdet0 : B.det = 0 := zero_dvd_iff.mp hdvd
    exact det_ne_zero_of_posDef hpos hdet0

private def A0 : Mat 2 := !![1, 0; 0, -1]

private theorem A0_scale_props (k : ℤ) (hk : k ≠ 0) :
    (k • A0).IsSymm ∧ hasNegative (k • A0) ∧ hasNegative (-(k • A0)) ∧ (k • A0).det ≠ 0 := by
  have hsymm : (k • A0).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0]
  have hdet : (k • A0).det ≠ 0 := by
    have hd : (k • A0).det = -(k * k) := by
      simp [A0, Matrix.det_fin_two]
    rw [hd]
    exact neg_ne_zero.mpr (mul_ne_zero hk hk)
  have hneg_of_pos : ∀ c : ℤ, 0 < c → hasNegative (c • A0) := by
    intro c hc
    refine ⟨-(c : ℝ), by exact_mod_cast (neg_lt_zero.mpr hc), ![0, 1], ?_, ?_⟩
    · intro h
      have := congr_fun h 1
      norm_num at this
    · ext i
      fin_cases i <;> simp [realify, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hneg_of_neg : ∀ c : ℤ, c < 0 → hasNegative (c • A0) := by
    intro c hc
    refine ⟨(c : ℝ), by exact_mod_cast hc, ![1, 0], ?_, ?_⟩
    · intro h
      have := congr_fun h 0
      norm_num at this
    · ext i
      fin_cases i <;> simp [realify, A0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hneg1 : hasNegative (k • A0) := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact hneg_of_neg k hlt
    · exact hneg_of_pos k hgt
  have hneg2 : hasNegative (-(k • A0)) := by
    have heq : -(k • A0) = (-k) • A0 := by rw [neg_smul]
    rw [heq]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact hneg_of_pos (-k) (neg_pos.mpr hlt)
    · exact hneg_of_neg (-k) (neg_lt_zero.mpr hgt)
  exact ⟨hsymm, hneg1, hneg2, hdet⟩

private theorem part2 :
    ∀ (m : ℕ) (C : Mat m) (L : Mat 2 →ₗ[ℤ] Mat m),
      ∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ hasNegative (-A) ∧ A.det ≠ 0 ∧
        ¬ works A (C + L A) := by
  intro m C L
  set M : Mat m := L A0
  by_cases hM0 : M = 0
  · by_cases hCdet : C.det = 0
    · refine ⟨(1 : ℤ) • A0, ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := A0_scale_props 1 one_ne_zero
      refine ⟨h1, h2, h3, h4, ?_⟩
      intro ⟨hpos, _⟩
      have hL0 : L ((1 : ℤ) • A0) = 0 := by rw [map_smul]; change (1 : ℤ) • M = 0; rw [hM0, smul_zero]
      rw [hL0, add_zero] at hpos
      exact det_ne_zero_of_posDef hpos hCdet
    · let k : ℤ := (C.det.natAbs : ℤ) + 2
      have hk : k ≠ 0 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := A0_scale_props k hk
      refine ⟨k • A0, h1, h2, h3, h4, ?_⟩
      intro ⟨_, hdvd⟩
      have hL0 : L (k • A0) = 0 := by rw [map_smul]; change k • M = 0; rw [hM0, smul_zero]
      rw [hL0, add_zero] at hdvd
      have hd : (k • A0).det = -(k * k) := by
        simp [A0, Matrix.det_fin_two]
      rw [hd] at hdvd
      have hle : (-(k * k)).natAbs ≤ C.det.natAbs :=
        Int.natAbs_le_of_dvd_ne_zero hdvd hCdet
      have hkk : (-(k * k)).natAbs = (C.det.natAbs + 2) * (C.det.natAbs + 2) := by
        have hk_eq : k = ((C.det.natAbs + 2 : ℕ) : ℤ) := by
          simp [k]
        rw [hk_eq, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
  · by_cases hMsym : M.IsSymm
    · have hex : ∃ v : Fin m → ℝ, v ≠ 0 ∧ (star v) ⬝ᵥ (realify M *ᵥ v) ≠ 0 := by
        by_cases hdiag : ∃ i : Fin m, M i i ≠ 0
        · obtain ⟨i, hi⟩ := hdiag
          let v : Fin m → ℝ := fun t => if t = i then 1 else 0
          refine ⟨v, ?_, ?_⟩
          · intro hv
            have := congr_fun hv i
            simp [v] at this
          · have hval : (star v) ⬝ᵥ (realify M *ᵥ v) = (M i i : ℝ) := by
              simp [v, realify, dotProduct, Matrix.mulVec]
            rw [hval]
            exact_mod_cast hi
        · push_neg at hdiag
          have hoff : ∃ i j : Fin m, i ≠ j ∧ M i j ≠ 0 := by
            by_contra hall
            push_neg at hall
            apply hM0
            ext i j
            by_cases hij : i = j
            · subst hij; exact hdiag i
            · exact hall i j hij
          obtain ⟨i, j, hij, hMij⟩ := hoff
          let v : Fin m → ℝ := fun t => if t = i then 1 else if t = j then 1 else 0
          refine ⟨v, ?_, ?_⟩
          · intro hv
            have := congr_fun hv i
            simp [v] at this
          · have hji : M j i = M i j := by
              have := congr_fun (congr_fun hMsym i) j
              simpa [Matrix.transpose_apply] using this
            have hval : (star v) ⬝ᵥ (realify M *ᵥ v) = 2 * (M i j : ℝ) := by
              simp only [star_trivial, dotProduct, Matrix.mulVec]
              have hinner : ∀ a : Fin m,
                  ∑ b : Fin m, realify M a b * v b = realify M a i + realify M a j := by
                intro a
                have hsplit : ∀ b : Fin m,
                    realify M a b * v b =
                      (if b = i then realify M a i else 0) +
                        (if b = j then realify M a j else 0) := by
                  intro b
                  by_cases hbi : b = i
                  · subst hbi; simp [v, hij]
                  · by_cases hbj : b = j
                    · subst hbj; simp [v, hbi]
                    · simp [v, hbi, hbj]
                simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  if_true]
              simp_rw [hinner]
              have houter : ∀ a : Fin m,
                  v a * (realify M a i + realify M a j) =
                    (if a = i then realify M i i + realify M i j else 0) +
                      (if a = j then realify M j i + realify M j j else 0) := by
                intro a
                by_cases hai : a = i
                · subst hai; simp [v, hij]
                · by_cases haj : a = j
                  · subst haj; simp [v, hai]
                  · simp [v, hai, haj]
              simp_rw [houter, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                if_true]
              simp only [realify, Matrix.map_apply, Int.coe_castRingHom, hdiag i, hdiag j, hji,
                Int.cast_zero]
              ring
            rw [hval]
            have hMijR : (M i j : ℝ) ≠ 0 := by exact_mod_cast hMij
            exact mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hMijR
      obtain ⟨v, hv0, hq0⟩ := hex
      set q : ℝ := star v ⬝ᵥ (realify M *ᵥ v)
      set c : ℝ := star v ⬝ᵥ (realify C *ᵥ v)
      have hexk : ∃ k : ℤ, k ≠ 0 ∧ c + (k : ℝ) * q ≤ 0 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (|c| / |q|)
        have hqpos : 0 < |q| := abs_pos.mpr hq0
        have hNq : |c| < (N : ℝ) * |q| := (div_lt_iff₀ hqpos).mp hN
        rcases lt_or_gt_of_ne hq0 with hqneg | hqpos'
        · refine ⟨((N + 1 : ℕ) : ℤ), by positivity, ?_⟩
          have habs : |q| = -q := abs_of_neg hqneg
          rw [habs] at hNq
          have hc_le : c ≤ |c| := le_abs_self c
          push_cast
          nlinarith
        · refine ⟨-((N + 1 : ℕ) : ℤ), by omega, ?_⟩
          have habs : |q| = q := abs_of_pos hqpos'
          rw [habs] at hNq
          have hc_le : c ≤ |c| := le_abs_self c
          push_cast
          nlinarith
      obtain ⟨k, hk, hle⟩ := hexk
      obtain ⟨h1, h2, h3, h4⟩ := A0_scale_props k hk
      refine ⟨k • A0, h1, h2, h3, h4, ?_⟩
      intro ⟨hpos, _⟩
      have hgt := hpos.dotProduct_mulVec_pos hv0
      have hLk : L (k • A0) = k • M := by rw [map_smul]
      rw [hLk, realify_add, realify_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at hgt
      linarith
    · by_cases hC1 : (C + M).IsSymm
      · refine ⟨(-1 : ℤ) • A0, ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := A0_scale_props (-1) (by omega)
        refine ⟨h1, h2, h3, h4, ?_⟩
        intro ⟨hpos, _⟩
        have hL : L ((-1 : ℤ) • A0) = -M := by rw [map_smul]; simp [M]
        rw [hL] at hpos
        have hCmM : (C + -M).IsSymm := by
          ext i j
          have h := congr_fun (congr_fun hpos.isHermitian i) j
          simp only [Matrix.conjTranspose_apply, star_trivial, realify, Matrix.map_apply,
            Int.coe_castRingHom] at h
          have h' : (C + -M) j i = (C + -M) i j := by exact_mod_cast h
          simpa [Matrix.transpose_apply] using h'
        apply hMsym
        ext i j
        have h1' := congr_fun (congr_fun hC1 i) j
        have h2' := congr_fun (congr_fun hCmM i) j
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply] at h1' h2' ⊢
        linarith
      · refine ⟨(1 : ℤ) • A0, ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := A0_scale_props 1 one_ne_zero
        refine ⟨h1, h2, h3, h4, ?_⟩
        intro ⟨hpos, _⟩
        have hL : L ((1 : ℤ) • A0) = M := by simp [M]
        rw [hL] at hpos
        apply hC1
        ext i j
        have h := congr_fun (congr_fun hpos.isHermitian i) j
        simp only [Matrix.conjTranspose_apply, star_trivial, realify, Matrix.map_apply,
          Int.coe_castRingHom] at h
        have h' : (C + M) j i = (C + M) i j := by exact_mod_cast h
        simpa [Matrix.transpose_apply] using h'

private theorem part3 :
    ∀ (n : ℕ) (A : Mat n), A.det ≠ 0 → works A (Aᵀ * A) ∧ (Aᵀ * A).det = A.det ^ 2 := by
  intro n A hdet
  have hdet_sq : (Aᵀ * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  refine ⟨⟨?_, ?_⟩, hdet_sq⟩
  · rw [realify_mul, realify_transpose]
    have hinj : Function.Injective (realify A).mulVec := by
      have hrdet : (realify A).det ≠ 0 := by rw [det_realify]; exact_mod_cast hdet
      exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hrdet))
    have hct : (realify A)ᵀ = (realify A)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hct]
    exact Matrix.PosDef.conjTranspose_mul_self (realify A) hinj
  · rw [hdet_sq]
    exact dvd_pow_self A.det (by norm_num)

private theorem proof :
    (∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ A.det = 0 ∧ ∀ (m : ℕ) (B : Mat m), ¬ works A B) ∧
    (∀ (m : ℕ) (C : Mat m) (L : Mat 2 →ₗ[ℤ] Mat m),
      ∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ hasNegative (-A) ∧ A.det ≠ 0 ∧
        ¬ works A (C + L A)) ∧
    (∀ (n : ℕ) (A : Mat n), A.det ≠ 0 → works A (Aᵀ * A) ∧ (Aᵀ * A).det = A.det ^ 2) :=
  ⟨part1, part2, part3⟩

end OMA.P_mo_428655

theorem OMA.solution : type_of% @OMA.S_mo_428655.main := OMA.P_mo_428655.proof
