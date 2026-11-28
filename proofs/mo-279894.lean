import OMAStatements.S_mo_279894

namespace OMA.S_mo_279894.Proof

open Finset

private def wex {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i)).card

private lemma wex_pos {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : 1 ≤ wex σ := by
  have hmem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Nat.zero_le _⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

private lemma wex_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : wex σ ≤ n := by
  simpa [wex] using Finset.card_le_univ ((Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i))

private def eulerian (n j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => wex σ = j)).card

private lemma eulerian_zero_of_gt (n j : ℕ) (h : n < j) : eulerian n j = 0 := by
  rw [eulerian, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  have := wex_le σ
  omega

private lemma eulerian_zero_of_eq_zero (n : ℕ) (hn : 0 < n) : eulerian n 0 = 0 := by
  rw [eulerian, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  have := wex_pos hn σ
  omega

private def extendLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.1 < n then (σ ⟨i.1, h⟩).castSucc else Fin.last n
  invFun i := if h : i.1 < n then (σ.symm ⟨i.1, h⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases h : i.1 < n
    · simp [h]
    · have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hi
      simp
  right_inv i := by
    by_cases h : i.1 < n
    · simp [h]
    · have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hi
      simp

private lemma extendLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLast σ i.castSucc = (σ i).castSucc := by
  simp [extendLast, i.2]

private lemma extendLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendLast σ (Fin.last n) = Fin.last n := by
  simp [extendLast]

private def insertLast (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := extendLast p.1 * Equiv.swap p.2 (Fin.last n)
  invFun τ :=
    let k := τ.symm (Fin.last n)
    let τ' := τ * Equiv.swap k (Fin.last n)
    have hfix : τ' (Fin.last n) = Fin.last n := by
      simp [τ', k]
    have hlt : ∀ i : Fin n, (τ' i.castSucc).1 < n := by
      intro i
      have hne : τ' i.castSucc ≠ Fin.last n := by
        rw [← hfix]
        intro heq
        have := τ'.injective heq
        exact Fin.castSucc_ne_last i this
      have hle := (τ' i.castSucc).2
      have hne_val : (τ' i.castSucc).1 ≠ n := fun h => hne (Fin.ext h)
      omega
    have hlt_symm : ∀ i : Fin n, (τ'.symm i.castSucc).1 < n := by
      intro i
      have hfix' : τ'.symm (Fin.last n) = Fin.last n := by
        rw [Equiv.symm_apply_eq]; exact hfix.symm
      have hne : τ'.symm i.castSucc ≠ Fin.last n := by
        rw [← hfix']
        intro heq
        have := τ'.symm.injective heq
        exact Fin.castSucc_ne_last i this
      have hle := (τ'.symm i.castSucc).2
      have hne_val : (τ'.symm i.castSucc).1 ≠ n := fun h => hne (Fin.ext h)
      omega
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨(τ' i.castSucc).1, hlt i⟩
        invFun := fun i => ⟨(τ'.symm i.castSucc).1, hlt_symm i⟩
        left_inv := fun i => by
          apply Fin.ext
          have h1 : (⟨(τ' i.castSucc).1, hlt i⟩ : Fin n).castSucc = τ' i.castSucc := by
            ext; rfl
          simp [h1]
        right_inv := fun i => by
          apply Fin.ext
          have h1 : (⟨(τ'.symm i.castSucc).1, hlt_symm i⟩ : Fin n).castSucc = τ'.symm i.castSucc := by
            ext; rfl
          simp [h1] }
    (σ, k)
  left_inv := by
    rintro ⟨σ, k⟩
    ext1
    · ext i
      have hk : (extendLast σ * Equiv.swap k (Fin.last n)).symm (Fin.last n) = k := by
        rw [Equiv.symm_apply_eq]
        simp [extendLast_last]
      simp [hk, mul_assoc, extendLast_castSucc]
    · rw [Equiv.symm_apply_eq]
      simp [extendLast_last]
  right_inv := by
    intro τ
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    set k := τ.symm (Fin.last n)
    by_cases hi : i = k
    · subst hi
      simp [extendLast_last, k]
    · by_cases hil : i = Fin.last n
      · subst hil
        have hkn : k ≠ Fin.last n := fun h => hi h.symm
        have hkl : k.1 < n := by
          have := k.2
          have hne : k.1 ≠ n := fun h => hkn (Fin.ext h)
          omega
        simp only [extendLast, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
          Equiv.coe_fn_mk]
        rw [dif_pos (show (τ.symm (Fin.last n)).1 < n from hkl)]
        simp only [Fin.val_castSucc]
        have hkc : (⟨(τ.symm (Fin.last n)).1, hkl⟩ : Fin n).castSucc = k := Fin.ext rfl
        rw [hkc, Equiv.swap_apply_left]
      · have hil' : i.1 < n := by
          have := i.2
          have hne : i.1 ≠ n := fun h => hil (Fin.ext h)
          omega
        simp only [extendLast, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
        have hsw : (Equiv.swap (τ.symm (Fin.last n)) (Fin.last n) i) = i :=
          Equiv.swap_apply_of_ne_of_ne hi hil
        rw [hsw, dif_pos hil']
        simp only [Fin.val_castSucc]
        have hic : (⟨i.1, hil'⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [hic, hsw]

private lemma wex_insertLast (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    wex (insertLast n (σ, k)) =
      wex σ + if h : k.1 < n then (if σ ⟨k.1, h⟩ < ⟨k.1, h⟩ then 1 else 0) else 1 := by
  set τ := insertLast n (σ, k)
  have hτ_apply : ∀ i : Fin (n + 1), τ i = extendLast σ (Equiv.swap k (Fin.last n) i) := fun _ => rfl
  set S_τ := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i ≤ τ i)
  set S_σ := (Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i)
  by_cases hk : k.1 < n
  · let j : Fin n := ⟨k.1, hk⟩
    have hkj : k = j.castSucc := Fin.ext rfl
    have hlast_not : Fin.last n ∉ S_τ := by
      simp only [S_τ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_apply, Equiv.swap_apply_right,
        hkj, extendLast_castSucc, not_le]
      exact Fin.castSucc_lt_last (σ j)
    have hj_in : j.castSucc ∈ S_τ := by
      simp only [S_τ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_apply, ← hkj,
        Equiv.swap_apply_left, extendLast_last]
      exact Fin.le_last _
    have hbij : S_τ = (S_σ.map Fin.castSuccEmb) ∪ {j.castSucc} := by
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_singleton, Fin.castSuccEmb_apply,
        S_τ, S_σ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hil : i = Fin.last n
      · subst hil
        constructor
        · intro h
          have : Fin.last n ∈ S_τ := by simpa [S_τ] using h
          exact absurd this hlast_not
        · rintro (⟨a, _, ha⟩ | h)
          · exact absurd ha (Fin.castSucc_ne_last a)
          · exact absurd h.symm (Fin.castSucc_ne_last j)
      · have hi_lt : i.1 < n := by
          have := i.2
          have hne : i.1 ≠ n := fun h => hil (Fin.ext h)
          omega
        let a : Fin n := ⟨i.1, hi_lt⟩
        have hia : i = a.castSucc := Fin.ext rfl
        rw [hia]
        by_cases haj : a = j
        · rw [haj]
          simp only [← hkj, hτ_apply, Equiv.swap_apply_left, extendLast_last, Fin.le_last,
            or_true]
        · have hne_k : a.castSucc ≠ k := by rw [hkj]; intro h; exact haj (Fin.castSucc_inj.mp h)
          have hne_l : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
          simp only [hτ_apply, Equiv.swap_apply_of_ne_of_ne hne_k hne_l, extendLast_castSucc,
            Fin.castSucc_le_castSucc_iff, Fin.castSucc_inj, haj, or_false]
          constructor
          · intro h; exact ⟨a, h, rfl⟩
          · rintro ⟨b, hb, hba⟩; subst hba; exact hb
    rw [wex, wex, dif_pos hk]
    change S_τ.card = S_σ.card + (if σ j < j then 1 else 0)
    rw [hbij]
    by_cases hσj : σ j < j
    · rw [if_pos hσj]
      have hnot_mem : j.castSucc ∉ S_σ.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, S_σ,
          Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hσj
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
        Finset.card_map, Finset.card_singleton]
    · rw [if_neg hσj]
      have hmem : j.castSucc ∈ S_σ.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, S_σ,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_lt.mp hσj
      rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem), Finset.card_map, add_zero]
  · have hkl : k = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    subst hkl
    rw [dif_neg hk]
    have hbij : S_τ = (S_σ.map Fin.castSuccEmb) ∪ {Fin.last n} := by
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_singleton, Fin.castSuccEmb_apply,
        S_τ, S_σ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_apply, Equiv.swap_self,
        Equiv.refl_apply]
      by_cases hil : i = Fin.last n
      · subst hil
        simp [extendLast_last]
      · have hi_lt : i.1 < n := by
          have := i.2
          have hne : i.1 ≠ n := fun h => hil (Fin.ext h)
          omega
        let a : Fin n := ⟨i.1, hi_lt⟩
        have hia : i = a.castSucc := Fin.ext rfl
        rw [hia]
        simp only [extendLast_castSucc, Fin.castSucc_le_castSucc_iff, Fin.castSucc_ne_last,
          or_false, Fin.castSucc_inj, exists_eq_right]
    have hnot_mem : Fin.last n ∉ S_σ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro a _
      exact Fin.castSucc_ne_last a
    rw [wex, wex]
    change S_τ.card = S_σ.card + 1
    rw [hbij, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
      Finset.card_map, Finset.card_singleton]

private lemma eulerian_succ (n j : ℕ) :
    eulerian (n + 1) (j + 1) = (j + 1) * eulerian n (j + 1) + (n + 1 - j) * eulerian n j := by
  unfold eulerian
  have hcard_eq :
      ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter (fun τ => wex τ = j + 1)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n) × Fin (n + 1))).filter
        (fun p => wex (insertLast n p) = j + 1)).card := by
    refine Finset.card_bij (fun τ _ => (insertLast n).symm τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa using hτ
    · intro τ₁ _ τ₂ _ h
      exact (insertLast n).symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨insertLast n p, by simp [hp], by simp⟩
  rw [hcard_eq]
  have hsum : ((Finset.univ : Finset (Equiv.Perm (Fin n) × Fin (n + 1))).filter
      (fun p => wex (insertLast n p) = j + 1)).card =
      ∑ σ : Equiv.Perm (Fin n),
        ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun k => wex (insertLast n (σ, k)) = j + 1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun k => wex (insertLast n (σ, k)) = j + 1)).card =
      (if wex σ = j + 1 then j + 1 else 0) + (if wex σ = j then n + 1 - j else 0) := by
    intro σ
    have hcount_stay :
        ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun k => ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩)).card = wex σ := by
      refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2.1⟩) ?_ ?_ ?_
      · intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨h, hnot⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_lt.mp hnot
      · intro k1 _ k2 _ heq
        have hv : k1.1 = k2.1 := congrArg (fun x : Fin n => x.val) heq
        exact Fin.ext hv
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨a.castSucc, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a.2, not_lt.mpr ha⟩
    have hcount_inc :
        ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun k => ¬ ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩)).card = n + 1 - wex σ := by
      let A := (Finset.univ : Finset (Fin (n + 1))).filter
        (fun k => ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩)
      let B := (Finset.univ : Finset (Fin (n + 1))).filter
        (fun k => ¬ ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : A ∪ B = Finset.univ := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have htot : A.card + B.card = n + 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      change B.card = n + 1 - wex σ
      rw [hcount_stay] at htot
      omega
    by_cases h1 : wex σ = j + 1
    · have h2 : wex σ ≠ j := by omega
      rw [if_pos h1, if_neg h2, add_zero]
      have hfilt : (Finset.univ : Finset (Fin (n + 1))).filter
          (fun k => wex (insertLast n (σ, k)) = j + 1) =
          (Finset.univ : Finset (Fin (n + 1))).filter
            (fun k => ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wex_insertLast, h1]
        by_cases hk : k.1 < n
        · by_cases hlt : σ ⟨k.1, hk⟩ < ⟨k.1, hk⟩ <;> simp [hk, hlt]
        · simp [hk]
      rw [hfilt, hcount_stay, h1]
    · by_cases h2 : wex σ = j
      · rw [if_neg h1, if_pos h2, zero_add]
        have hfilt : (Finset.univ : Finset (Fin (n + 1))).filter
            (fun k => wex (insertLast n (σ, k)) = j + 1) =
            (Finset.univ : Finset (Fin (n + 1))).filter
              (fun k => ¬ ∃ h : k.1 < n, ¬ σ ⟨k.1, h⟩ < ⟨k.1, h⟩) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, wex_insertLast, h2]
          by_cases hk : k.1 < n
          · by_cases hlt : σ ⟨k.1, hk⟩ < ⟨k.1, hk⟩ <;> simp [hk, hlt]
          · simp [hk]
        rw [hfilt, hcount_inc, h2]
      · rw [if_neg h1, if_neg h2, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        rw [wex_insertLast]
        by_cases hk : k.1 < n
        · by_cases hlt : σ ⟨k.1, hk⟩ < ⟨k.1, hk⟩ <;> simp [hk, hlt] <;> omega
        · simp [hk]; omega
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
  ring

private lemma worpitzky : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (k : ℝ) ^ n = ∑ j ∈ Finset.Icc 1 n, (eulerian n j : ℝ) * (Nat.choose (k + j - 1) n : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro k
    cases n with
    | zero =>
      have he1 : eulerian 1 1 = 1 := by
        unfold eulerian wex
        decide
      simp [he1]
    | succ n =>
      have ih' := ih (by omega) k
      have hstep : (k : ℝ) ^ (n + 2) =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            (eulerian (n + 1) j : ℝ) * ((k : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ)) := by
        rw [pow_succ, ih', Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hchoose_id : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
          (k : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ) =
            (j : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) +
            ((n + 2 - j : ℕ) : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ) := by
        intro j hj1 hjn
        have hmul1 : ((n + 2 : ℕ) : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ) =
            ((k + j : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ) := by
          have h := Nat.add_one_mul_choose_eq (k + j - 1) (n + 1)
          have hkj : k + j - 1 + 1 = k + j := by omega
          rw [hkj] at h
          have h' : (n + 2) * Nat.choose (k + j) (n + 2) = (k + j) * Nat.choose (k + j - 1) (n + 1) := by
            linarith
          exact_mod_cast h'
        have hmul2 : ((n + 2 : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) =
            ((k + j - 1 - (n + 1) : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ) := by
          by_cases hlt : k + j - 1 < n + 2
          · rw [Nat.choose_eq_zero_of_lt hlt]
            have hsub : k + j - 1 - (n + 1) = 0 := by omega
            rw [hsub]; simp
          · have h := Nat.choose_succ_right_eq (k + j - 1) (n + 1)
            have h' : (n + 2) * Nat.choose (k + j - 1) (n + 2) =
                (k + j - 1 - (n + 1)) * Nat.choose (k + j - 1) (n + 1) := by
              linarith
            exact_mod_cast h'
        have hmul2' : ((n + 2 : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) =
            ((k : ℝ) + (j : ℝ) - (n + 2 : ℝ)) * (Nat.choose (k + j - 1) (n + 1) : ℝ) := by
          by_cases hlt : k + j - 1 < n + 1
          · have hlt2 : k + j - 1 < n + 2 := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt2]
            simp
          · by_cases heq : k + j - 1 = n + 1
            · have hlt2 : k + j - 1 < n + 2 := by omega
              rw [Nat.choose_eq_zero_of_lt hlt2]
              have hkR : (k : ℝ) + (j : ℝ) = (n + 2 : ℝ) := by exact_mod_cast (by omega : k + j = n + 2)
              rw [hkR]; ring
            · rw [hmul2]
              have hcast : ((k + j - 1 - (n + 1) : ℕ) : ℝ) = (k : ℝ) + (j : ℝ) - (n + 2 : ℝ) := by
                have : k + j - 1 - (n + 1) + (n + 2) = k + j := by omega
                have hR : ((k + j - 1 - (n + 1) : ℕ) : ℝ) + (n + 2 : ℝ) = (k : ℝ) + (j : ℝ) := by
                  exact_mod_cast this
                linarith
              rw [hcast]
        have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsub_j : ((n + 2 - j : ℕ) : ℝ) = (n + 2 : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        apply mul_left_cancel₀ hn2_ne
        calc ((n + 2 : ℕ) : ℝ) * ((k : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ))
            = (j : ℝ) * (((k : ℝ) + (j : ℝ) - (n + 2 : ℝ)) * (Nat.choose (k + j - 1) (n + 1) : ℝ)) +
              ((n + 2 : ℝ) - (j : ℝ)) * (((k + j : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ)) := by
                push_cast; ring
          _ = (j : ℝ) * (((n + 2 : ℕ) : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ)) +
              ((n + 2 - j : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ)) := by
                rw [← hmul2', ← hmul1, hsub_j]
          _ = ((n + 2 : ℕ) : ℝ) * ((j : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) +
              ((n + 2 - j : ℕ) : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ)) := by ring
      rw [hstep]
      have hsplit : ∑ j ∈ Finset.Icc 1 (n + 1),
          (eulerian (n + 1) j : ℝ) * ((k : ℝ) * (Nat.choose (k + j - 1) (n + 1) : ℝ)) =
          (∑ j ∈ Finset.Icc 1 (n + 1),
            (j : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ)) +
          (∑ j ∈ Finset.Icc 1 (n + 1),
            ((n + 2 - j : ℕ) : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
        rw [hchoose_id j hj1 hjn]
        ring
      rw [hsplit]
      have hsum1 : ∑ j ∈ Finset.Icc 1 (n + 1),
          (j : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (n + 2),
            (j : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) := by
        symm
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [eulerian_zero_of_gt (n + 1) (n + 2) (by omega)]
        simp
      have hsum2 : ∑ j ∈ Finset.Icc 1 (n + 1),
          ((n + 2 - j : ℕ) : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (n + 2),
            ((n + 3 - j : ℕ) : ℝ) * (eulerian (n + 1) (j - 1) : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) := by
        have hshift : ∑ j ∈ Finset.Icc 1 (n + 1),
            ((n + 2 - j : ℕ) : ℝ) * (eulerian (n + 1) j : ℝ) * (Nat.choose (k + j) (n + 2) : ℝ) =
            ∑ j ∈ Finset.Icc 2 (n + 2),
              ((n + 3 - j : ℕ) : ℝ) * (eulerian (n + 1) (j - 1) : ℝ) * (Nat.choose (k + j - 1) (n + 2) : ℝ) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ h; omega
          · intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _
            have h1 : n + 3 - (j + 1) = n + 2 - j := by omega
            have h2 : j + 1 - 1 = j := by omega
            have h3 : k + (j + 1) - 1 = k + j := by omega
            rw [h1, h2, h3]
        rw [hshift]
        have hcons : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hcons, Finset.sum_insert (by simp)]
        rw [show 1 - 1 = 0 by rfl, eulerian_zero_of_eq_zero (n + 1) (by omega)]
        simp
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj1
      have hrec := eulerian_succ (n + 1) j'
      have hrecR : (eulerian (n + 2) (j' + 1) : ℝ) =
          ((j' + 1 : ℕ) : ℝ) * (eulerian (n + 1) (j' + 1) : ℝ) +
          ((n + 2 - j' : ℕ) : ℝ) * (eulerian (n + 1) j' : ℝ) := by
        exact_mod_cast hrec
      have hidx1 : 1 + j' = j' + 1 := by omega
      have hidx2 : n + 3 - (j' + 1) = n + 2 - j' := by omega
      have hidx3 : j' + 1 - 1 = j' := by omega
      rw [hidx1, hidx2, hidx3, hrecR]
      push_cast
      ring

private lemma hasSum_choose_div_two_pow : ∀ n : ℕ,
    HasSum (fun m : ℕ => (Nat.choose m n : ℝ) / 2 ^ (m + 1)) 1 := by
  intro n
  induction n with
  | zero =>
    have hgeom := hasSum_geometric_two' (1 : ℝ)
    simpa [pow_succ, div_eq_mul_inv, mul_comm] using hgeom
  | succ n ih =>
    have hsum_le : ∀ m : ℕ, (Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1) ≤
        ((m : ℝ) ^ (n + 1)) / 2 ^ (m + 1) := by
      intro m
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hnat : Nat.choose m (n + 1) ≤ m ^ (n + 1) := by
        calc Nat.choose m (n + 1) ≤ m.descFactorial (n + 1) := by
              rw [Nat.choose_eq_descFactorial_div_factorial]
              exact Nat.div_le_self _ _
          _ ≤ m ^ (n + 1) := Nat.descFactorial_le_pow m (n + 1)
      exact_mod_cast hnat
    have hsumm_pow : Summable (fun m : ℕ => ((m : ℝ) ^ (n + 1)) / 2 ^ (m + 1)) := by
      have hbase := summable_pow_mul_geometric_of_norm_lt_one (n + 1) (r := (1 / 2 : ℝ)) (by norm_num)
      have heq : (fun m : ℕ => ((m : ℝ) ^ (n + 1)) / 2 ^ (m + 1)) =
          fun m : ℕ => (1 / 2 : ℝ) * ((m : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m) := by
        ext m; rw [one_div, inv_pow, pow_succ]; ring
      rw [heq]
      exact hbase.mul_left _
    have hsumm : Summable (fun m : ℕ => (Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hsum_le hsumm_pow
    have hshift : HasSum (fun m : ℕ => (Nat.choose (m + 1) (n + 1) : ℝ) / 2 ^ (m + 2))
        (∑' m : ℕ, (Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1)) := by
      have h0 : (Nat.choose 0 (n + 1) : ℝ) / 2 ^ (0 + 1) = 0 := by simp
      have h1 := (hasSum_nat_add_iff' 1).mpr hsumm.hasSum
      simpa [h0, Nat.add_assoc] using h1
    have hpascal : (fun m : ℕ => (Nat.choose (m + 1) (n + 1) : ℝ) / 2 ^ (m + 2)) =
        fun m : ℕ => (1 / 2 : ℝ) * ((Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1)) +
          (1 / 2 : ℝ) * ((Nat.choose m n : ℝ) / 2 ^ (m + 1)) := by
      ext m
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have hcomb : HasSum (fun m : ℕ => (Nat.choose (m + 1) (n + 1) : ℝ) / 2 ^ (m + 2))
        ((1 / 2 : ℝ) * (∑' m : ℕ, (Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1)) + (1 / 2 : ℝ) * 1) := by
      rw [hpascal]
      exact (hsumm.hasSum.mul_left (1 / 2)).add (ih.mul_left (1 / 2))
    have heq := hshift.unique hcomb
    have hval : ∑' m : ℕ, (Nat.choose m (n + 1) : ℝ) / 2 ^ (m + 1) = 1 := by linarith
    rw [← hval]
    exact hsumm.hasSum

private lemma hasSum_choose_shift (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    HasSum (fun k : ℕ => (Nat.choose (k + j - 1) n : ℝ) / 2 ^ (k + 1)) (2 ^ (j - 1)) := by
  have hbase := hasSum_choose_div_two_pow n
  have hdrop : HasSum (fun k : ℕ => (Nat.choose (k + (j - 1)) n : ℝ) / 2 ^ (k + (j - 1) + 1)) 1 := by
    have h1 := (hasSum_nat_add_iff' (j - 1)).mpr hbase
    have hzero : ∑ i ∈ Finset.range (j - 1), (Nat.choose i n : ℝ) / 2 ^ (i + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : i < n := by
        have := Finset.mem_range.mp hi
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    simpa [hzero] using h1
  have hmul := hdrop.mul_left ((2 : ℝ) ^ (j - 1))
  have heq : (fun k : ℕ => (2 : ℝ) ^ (j - 1) * ((Nat.choose (k + (j - 1)) n : ℝ) / 2 ^ (k + (j - 1) + 1))) =
      fun k : ℕ => (Nat.choose (k + j - 1) n : ℝ) / 2 ^ (k + 1) := by
    ext k
    have hk1 : k + (j - 1) = k + j - 1 := by omega
    have hk2 : k + j - 1 + 1 = (j - 1) + (k + 1) := by omega
    rw [hk1, hk2, pow_add]
    have h2ne : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    field_simp [h2ne]
  rw [heq, mul_one] at hmul
  exact hmul

private lemma perm_staircase_eq (n : ℕ) (hn : 1 ≤ n) :
    (Matrix.of (fun i j : Fin n => if i.val = 0 ∨ j.val < i.val then (1 : ℝ) else 2)).permanent =
      ∑ j ∈ Finset.Icc 1 n, (eulerian n j : ℝ) * (2 : ℝ) ^ (j - 1) := by
  unfold Matrix.permanent
  have hperm_symm : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
      (Matrix.of (fun i j : Fin n => if i.val = 0 ∨ j.val < i.val then (1 : ℝ) else 2)) (σ i) i) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        (if i.val = 0 ∨ (σ i).val < i.val then (1 : ℝ) else 2) := by
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Fintype.prod_equiv σ.symm _ _ fun i => ?_
    simp [Matrix.of_apply]
  rw [hperm_symm]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (if i.val = 0 ∨ (σ i).val < i.val then (1 : ℝ) else 2) =
        (2 : ℝ) ^ (wex σ - 1) := by
    intro σ
    set S := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ (i.val = 0 ∨ (σ i).val < i.val))
    have hprod : ∏ i : Fin n, (if i.val = 0 ∨ (σ i).val < i.val then (1 : ℝ) else 2) =
        (2 : ℝ) ^ S.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hprod]
    congr 1
    have h0_mem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le (σ ⟨0, hn⟩).1⟩
    have hS_eq : S = ((Finset.univ : Finset (Fin n)).filter (fun i => i ≤ σ i)).erase ⟨0, hn⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_or, not_lt,
        Fin.le_def, ne_eq, Fin.ext_iff]
    rw [hS_eq, Finset.card_erase_of_mem h0_mem, wex]
  simp_rw [hterm]
  have hpart : ∑ σ : Equiv.Perm (Fin n), (2 : ℝ) ^ (wex σ - 1) =
      ∑ j ∈ Finset.Icc 1 n, ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => wex σ = j),
        (2 : ℝ) ^ (wex σ - 1) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
        true_iff]
      exact ⟨wex σ, ⟨wex_pos hn σ, wex_le σ⟩, rfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hab (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => wex σ = j),
      (2 : ℝ) ^ (wex σ - 1) =
      ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => wex σ = j),
        (2 : ℝ) ^ (j - 1) :=
    Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, eulerian]

private lemma main_proof : ∀ n : ℕ, 2 ≤ n →
    (Matrix.of (fun i j : Fin n => if i.val = 0 ∨ j.val < i.val then (1 : ℝ) else 2)).permanent =
      ∑' k : ℕ, (k : ℝ) ^ n / 2 ^ (k + 1) := by
  intro n hn
  rw [perm_staircase_eq n (by omega)]
  have hsum : HasSum (fun k : ℕ => (k : ℝ) ^ n / 2 ^ (k + 1))
      (∑ j ∈ Finset.Icc 1 n, (eulerian n j : ℝ) * (2 : ℝ) ^ (j - 1)) := by
    have hfun : (fun k : ℕ => (k : ℝ) ^ n / 2 ^ (k + 1)) =
        fun k => ∑ j ∈ Finset.Icc 1 n,
          (eulerian n j : ℝ) * ((Nat.choose (k + j - 1) n : ℝ) / 2 ^ (k + 1)) := by
      ext k
      rw [worpitzky n (by omega) k, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun]
    refine hasSum_sum fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    exact (hasSum_choose_shift n j hj1 hjn).mul_left (eulerian n j : ℝ)
  exact hsum.tsum_eq.symm

end OMA.S_mo_279894.Proof

theorem OMA.solution : type_of% @OMA.S_mo_279894.main :=
  OMA.S_mo_279894.Proof.main_proof
