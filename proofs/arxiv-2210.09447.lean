import OMAStatements.S_arxiv_2210_09447

open OMA.S_arxiv_2210_09447

namespace OMA.S_arxiv_2210_09447.Disproof

private def toA (t : Fin 4 × Fin 4 × Fin 4) : Fin 10 → ℕ :=
  fun i => if i = 0 then t.1.1 else if i = 1 then t.2.1.1 else if i = 2 then t.2.2.1 else 0

private def toB (p : Fin 7 × Fin 3) : Fin 10 → ℕ :=
  fun i => if i.1 = p.1.1 + 3 then p.2.1 + 1 else 0

private def domA : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t => t.1.1 + t.2.1.1 + t.2.2.1 ≤ 3

private def MA : Finset (Fin 10 → ℕ) := domA.image toA

private def MB : Finset (Fin 10 → ℕ) := Finset.univ.image toB

private def M : Finset (Fin 10 → ℕ) := MA ∪ MB

private lemma monDeg_toA (t : Fin 4 × Fin 4 × Fin 4) :
    monDeg (toA t) = t.1.1 + t.2.1.1 + t.2.2.1 := by
  simp [monDeg, toA, Fin.sum_univ_succ]
  omega

private lemma monDeg_toB (p : Fin 7 × Fin 3) :
    monDeg (toB p) = p.2.1 + 1 := by
  rcases p with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  simp only [monDeg, toB]
  rw [Finset.sum_eq_single (⟨j + 3, by omega⟩ : Fin 10)]
  · simp
  · intro i _ hne
    have hne' : i.1 ≠ j + 3 := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma toA_inj : Function.Injective toA := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h0 : a1.1 = a2.1 := by simpa [toA] using congr_fun h 0
  have h1 : b1.1 = b2.1 := by simpa [toA] using congr_fun h 1
  have h2 : c1.1 = c2.1 := by simpa [toA] using congr_fun h 2
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma toB_inj : Function.Injective toB := by
  rintro ⟨⟨j1, hj1⟩, ⟨k1, hk1⟩⟩ ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩⟩ h
  have hval := congr_fun h ⟨j1 + 3, by omega⟩
  dsimp only [toB] at hval
  rw [if_pos rfl] at hval
  by_cases hj : j1 + 3 = j2 + 3
  · rw [if_pos hj] at hval
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · rw [if_neg hj] at hval
    omega

private lemma disjoint_MA_MB : Disjoint MA MB := by
  rw [Finset.disjoint_left]
  intro m hmA hmB
  rcases Finset.mem_image.mp hmA with ⟨t, _, rfl⟩
  rcases Finset.mem_image.mp hmB with ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, _, hEq⟩
  have hval := congr_fun hEq ⟨j + 3, by omega⟩
  have hne0 : (⟨j + 3, by omega⟩ : Fin 10) ≠ 0 := by simp [Fin.ext_iff]
  have hne1 : (⟨j + 3, by omega⟩ : Fin 10) ≠ 1 := by simp [Fin.ext_iff]
  have hne2 : (⟨j + 3, by omega⟩ : Fin 10) ≠ 2 := by simp [Fin.ext_iff]
  dsimp only [toB, toA] at hval
  rw [if_pos rfl, if_neg hne0, if_neg hne1, if_neg hne2] at hval
  omega

private lemma M_pure : IsPureOrderIdeal M 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨toA (0, 0, 0), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0, 0), ?_, rfl⟩)⟩
    simp [domA]
  · intro u hu v hvu
    rcases Finset.mem_union.mp hu with huA | huB
    · rcases Finset.mem_image.mp huA with ⟨t, ht, rfl⟩
      simp only [domA, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hv0 : v 0 ≤ t.1.1 := by simpa [toA] using hvu 0
      have hv1 : v 1 ≤ t.2.1.1 := by simpa [toA] using hvu 1
      have hv2 : v 2 ≤ t.2.2.1 := by simpa [toA] using hvu 2
      have hvt : v = toA (⟨v 0, by omega⟩, ⟨v 1, by omega⟩, ⟨v 2, by omega⟩) := by
        ext i
        by_cases hi0 : i = 0
        · subst hi0; simp [toA]
        · by_cases hi1 : i = 1
          · subst hi1; simp [toA]
          · by_cases hi2 : i = 2
            · subst hi2; simp [toA]
            · have hi := hvu i
              simp only [toA, hi0, hi1, hi2, ↓reduceIte, Nat.le_zero] at hi ⊢
              exact hi
      rw [hvt]
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
      simp only [domA, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rcases Finset.mem_image.mp huB with ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, _, rfl⟩
      have hvj : v ⟨j + 3, by omega⟩ ≤ k + 1 := by
        have h := hvu ⟨j + 3, by omega⟩
        simpa [toB] using h
      by_cases hv0 : v ⟨j + 3, by omega⟩ = 0
      · have hv_zero : v = toA (0, 0, 0) := by
          ext i
          by_cases hi : i.1 = j + 3
          · have h_eq : i = ⟨j + 3, by omega⟩ := Fin.ext hi
            rw [h_eq, hv0]
            simp [toA]
          · have h := hvu i
            simp only [toB, hi, ↓reduceIte, Nat.le_zero] at h
            simp [h, toA]
        rw [hv_zero]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0, 0), ?_, rfl⟩)
        simp [domA]
      · have hvb : v = toB (⟨j, hj⟩, ⟨v ⟨j + 3, by omega⟩ - 1, by omega⟩) := by
          ext i
          by_cases hi : i.1 = j + 3
          · have h_eq : i = ⟨j + 3, by omega⟩ := Fin.ext hi
            rw [h_eq]
            simp only [toB, ↓reduceIte]
            omega
          · have h := hvu i
            simp only [toB, hi, ↓reduceIte, Nat.le_zero] at h
            simp [toB, hi, h]
        rw [hvb]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · intro u hu
    rcases Finset.mem_union.mp hu with huA | huB
    · rcases Finset.mem_image.mp huA with ⟨t, ht, rfl⟩
      simp only [domA, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [monDeg_toA]
      exact ht
    · rcases Finset.mem_image.mp huB with ⟨p, _, rfl⟩
      rw [monDeg_toB]
      omega
  · intro u hu
    rcases Finset.mem_union.mp hu with huA | huB
    · rcases Finset.mem_image.mp huA with ⟨t, ht, rfl⟩
      simp only [domA, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let w0 : Fin 4 := ⟨3 - t.2.1.1 - t.2.2.1, by omega⟩
      refine ⟨toA (w0, t.2.1, t.2.2), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩), ?_, ?_⟩
      · simp only [domA, Finset.mem_filter, Finset.mem_univ, true_and, w0]
        omega
      · intro i
        simp only [toA, w0]
        split_ifs <;> omega
      · rw [monDeg_toA]
        dsimp only [w0]
        omega
    · rcases Finset.mem_image.mp huB with ⟨⟨j, k⟩, _, rfl⟩
      refine ⟨toB (j, ⟨2, by omega⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), ?_, ?_⟩
      · intro i
        simp only [toB]
        split_ifs <;> omega
      · rw [monDeg_toB]
  · intro i
    by_cases hi : i.1 < 3
    · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases i with ⟨v, hv⟩
        interval_cases v
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases hi' with rfl | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨1, by omega⟩, 0, 0), ?_, ?_⟩)
        · simp [domA]
        · ext x; fin_cases x <;> simp [toA]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, ⟨1, by omega⟩, 0), ?_, ?_⟩)
        · simp [domA]
        · ext x; fin_cases x <;> simp [toA]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0, ⟨1, by omega⟩), ?_, ?_⟩)
        · simp [domA]
        · ext x; fin_cases x <;> simp [toA]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨i.1 - 3, by omega⟩, ⟨0, by omega⟩),
        Finset.mem_univ _, ?_⟩)
      ext x
      simp only [toB]
      by_cases hxi : x = i
      · rw [hxi]
        have h1 : i.1 - 3 + 3 = i.1 := by omega
        simp only [h1, ↓reduceIte]
      · have hne : x.1 ≠ i.1 - 3 + 3 := by
          intro h
          exact hxi (Fin.ext (by omega))
        simp only [hne, hxi, ↓reduceIte]

private lemma oSeq_eq_add (d : ℕ) :
    oSeq M d = (domA.filter fun t => t.1.1 + t.2.1.1 + t.2.2.1 = d).card +
      ((Finset.univ : Finset (Fin 7 × Fin 3)).filter fun p => p.2.1 + 1 = d).card := by
  unfold oSeq M
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disjoint_MA_MB)]
  congr 1
  · symm
    refine Finset.card_bij (fun t _ => toA t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_image.mpr ⟨t, ht.1, rfl⟩, by rw [monDeg_toA]; exact ht.2⟩
    · intro _ _ _ _ h; exact toA_inj h
    · intro m hm
      simp only [Finset.mem_filter] at hm
      rcases Finset.mem_image.mp hm.1 with ⟨t, ht, rfl⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, by rw [← monDeg_toA]; exact hm.2⟩, rfl⟩
  · symm
    refine Finset.card_bij (fun p _ => toB p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, by rw [monDeg_toB]; exact hp.2⟩
    · intro _ _ _ _ h; exact toB_inj h
    · intro m hm
      simp only [Finset.mem_filter] at hm
      rcases Finset.mem_image.mp hm.1 with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [← monDeg_toB]; exact hm.2⟩, rfl⟩

private lemma disproof_main :
    ¬ (∀ (r e : ℕ) (M : Finset (Fin r → ℕ)),
      IsPureOrderIdeal M e →
      ∀ d : ℕ, 1 ≤ d → d + 1 ≤ e →
        oSeq M (d - 1) * oSeq M (d + 1) ≤ (oSeq M d) ^ 2) := by
  intro hmain
  have h := hmain 10 3 M M_pure 2 (by omega) (by omega)
  have h1 : oSeq M 1 = 10 := by
    rw [oSeq_eq_add 1]
    decide
  have h2 : oSeq M 2 = 13 := by
    rw [oSeq_eq_add 2]
    decide
  have h3 : oSeq M 3 = 17 := by
    rw [oSeq_eq_add 3]
    decide
  norm_num [h1, h2, h3] at h

end OMA.S_arxiv_2210_09447.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_09447.main) :=
  OMA.S_arxiv_2210_09447.Disproof.disproof_main
