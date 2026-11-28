import OMAStatements.S_oeis_a165460

namespace OMA.Proof_oeis_a165460

open OMA.S_oeis_a165460

private lemma sum_range_two_mul_add_one (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), f i =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) +
      (∑ j ∈ Finset.range m, f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [Finset.sum_range_succ (fun j => f (2 * j)) (m + 1),
        Finset.sum_range_succ (fun j => f (2 * j + 1)) m]
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h2]
    ring

private lemma sum_range_three_mul_add_one (f : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (3 * m + 1), f i =
      (∑ j ∈ Finset.range (m + 1), f (3 * j)) +
      (∑ j ∈ Finset.range m, f (3 * j + 1)) +
      (∑ j ∈ Finset.range m, f (3 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 3 * (m + 1) + 1 = (3 * m + 1) + 3 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [Finset.sum_range_succ (fun j => f (3 * j)) (m + 1),
        Finset.sum_range_succ (fun j => f (3 * j + 1)) m,
        Finset.sum_range_succ (fun j => f (3 * j + 2)) m]
    have ha : 3 * m + 1 + 1 = 3 * m + 2 := by omega
    have hb : 3 * m + 1 + 1 + 1 = 3 * (m + 1) := by omega
    rw [ha, hb]
    ring

private lemma jacobi_neg_one_mod4 (k : ℕ) :
    jacobiSym (-1 : ℤ) (12 * k + 7) = -1 := by
  have hodd : Odd (12 * k + 7) := ⟨6 * k + 3, by omega⟩
  rw [jacobiSym.at_neg_one hodd]
  have hmod : ((12 * k + 7 : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  rw [hmod]
  decide

private lemma jacobi_sub_left (k : ℕ) (a : ℤ) :
    jacobiSym (((12 * k + 7 : ℕ) : ℤ) - a) (12 * k + 7) = -jacobiSym a (12 * k + 7) := by
  have hmod : (((12 * k + 7 : ℕ) : ℤ) - a) % ((12 * k + 7 : ℕ) : ℤ) =
      (-a) % ((12 * k + 7 : ℕ) : ℤ) := by
    have : (((12 * k + 7 : ℕ) : ℤ) - a) = (-a) + ((12 * k + 7 : ℕ) : ℤ) := by ring
    rw [this, Int.add_emod_right]
  rw [jacobiSym.mod_left' hmod,
    show (-a : ℤ) = (-1 : ℤ) * a by ring, jacobiSym.mul_left, jacobi_neg_one_mod4]
  ring

private lemma jacobi_add_mod_left (k : ℕ) (a : ℤ) :
    jacobiSym (((12 * k + 7 : ℕ) : ℤ) + a) (12 * k + 7) = jacobiSym a (12 * k + 7) := by
  have hmod : (((12 * k + 7 : ℕ) : ℤ) + a) % ((12 * k + 7 : ℕ) : ℤ) =
      a % ((12 * k + 7 : ℕ) : ℤ) := by
    rw [add_comm, Int.add_emod_right]
  exact jacobiSym.mod_left' hmod

private lemma jacobi_three (k : ℕ) :
    jacobiSym (3 : ℤ) (12 * k + 7) = -1 := by
  have hqr := jacobiSym.quadratic_reciprocity_three_mod_four
    (a := 3) (b := 12 * k + 7) (by decide) (by omega)
  have hcast : ((3 : ℕ) : ℤ) = (3 : ℤ) := rfl
  rw [hcast] at hqr
  rw [hqr]
  have hmod : (((12 * k + 7 : ℕ) : ℤ) % (3 : ℕ)) = ((1 : ℤ) % (3 : ℕ)) := by omega
  rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]

private lemma jacobi_two_even (n : ℕ) :
    jacobiSym (2 : ℤ) (12 * (2 * n) + 7) = 1 := by
  have h := jacobiSym.even_odd (a := (2 : ℤ)) (b := 12 * (2 * n) + 7) (by decide) (by omega)
  have hmod : ¬ ((12 * (2 * n) + 7) % 8 = 3 ∨ (12 * (2 * n) + 7) % 8 = 5) := by omega
  rw [if_neg hmod] at h
  have hdiv : (2 : ℤ) / 2 = 1 := by decide
  rw [hdiv, jacobiSym.one_left] at h
  exact h.symm

private lemma jacobi_two_odd (n : ℕ) :
    jacobiSym (2 : ℤ) (12 * (2 * n + 1) + 7) = -1 := by
  have h := jacobiSym.even_odd (a := (2 : ℤ)) (b := 12 * (2 * n + 1) + 7) (by decide) (by omega)
  have hmod : (12 * (2 * n + 1) + 7) % 8 = 3 ∨ (12 * (2 * n + 1) + 7) % 8 = 5 := by omega
  rw [if_pos hmod] at h
  have hdiv : (2 : ℤ) / 2 = 1 := by decide
  rw [hdiv, jacobiSym.one_left] at h
  exact h.symm

private lemma main_identity (k : ℕ) :
    2 * jacobiSym (2 : ℤ) (12 * k + 7) * (a165460 k - a165605 k) = a165460 k := by
  let M : ℕ := 12 * k + 7
  let χ : ℤ → ℤ := fun x => jacobiSym x M
  have hS3 : a165460 k = ∑ i ∈ Finset.range (4 * k + 3), χ (i : ℤ) := rfl
  have hS2 : a165605 k = ∑ i ∈ Finset.range (6 * k + 4), χ (i : ℤ) := by
    simp only [a165605, a165601, M, χ]
    have h1 : 2 * (3 * k + 1) + 2 = 6 * k + 4 := by omega
    have h2 : 4 * (3 * k + 1) + 3 = 12 * k + 7 := by omega
    rw [h1, h2]
  let I1 : ℤ := ∑ i ∈ Finset.range (2 * k + 2), χ (i : ℤ)
  let I2 : ℤ := ∑ i ∈ Finset.Ico (2 * k + 2) (4 * k + 3), χ (i : ℤ)
  let I3 : ℤ := ∑ i ∈ Finset.Ico (4 * k + 3) (6 * k + 4), χ (i : ℤ)
  have hS3_split : a165460 k = I1 + I2 := by
    rw [hS3]
    exact (Finset.sum_range_add_sum_Ico (fun i => χ (i : ℤ)) (by omega : 2 * k + 2 ≤ 4 * k + 3)).symm
  have hS2_split : a165605 k = a165460 k + I3 := by
    rw [hS2, hS3]
    exact (Finset.sum_range_add_sum_Ico (fun i => χ (i : ℤ)) (by omega : 4 * k + 3 ≤ 6 * k + 4)).symm
  let A0 : ℤ := ∑ j ∈ Finset.range (2 * k + 2), χ ((3 * j : ℕ) : ℤ)
  let A1 : ℤ := ∑ j ∈ Finset.range (2 * k + 1), χ ((3 * j + 1 : ℕ) : ℤ)
  let A2 : ℤ := ∑ j ∈ Finset.range (2 * k + 1), χ ((3 * j + 2 : ℕ) : ℤ)
  have hA_sum : a165605 k = A0 + A1 + A2 := by
    rw [hS2]
    have h6 : 6 * k + 4 = 3 * (2 * k + 1) + 1 := by omega
    rw [h6]
    simpa [A0, A1, A2] using sum_range_three_mul_add_one (fun i => χ (i : ℤ)) (2 * k + 1)
  have hχ3 : ∀ x : ℤ, χ (3 * x) = -χ x := by
    intro x
    simp only [χ, M]
    rw [jacobiSym.mul_left, jacobi_three]
    ring
  have hA0 : A0 = -I1 := by
    simp only [A0, I1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    exact hχ3 (j : ℤ)
  have hA1 : A1 = I2 := by
    simp only [A1, I2]
    refine Finset.sum_nbij (fun j => 4 * k + 2 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht
      refine ⟨4 * k + 2 - t, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · dsimp only; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hcast : ((3 * j + 1 : ℕ) : ℤ) =
          ((12 * k + 7 : ℕ) : ℤ) - 3 * ((4 * k + 2 - j : ℕ) : ℤ) := by
        omega
      rw [hcast]
      change jacobiSym (((12 * k + 7 : ℕ) : ℤ) - 3 * ((4 * k + 2 - j : ℕ) : ℤ)) (12 * k + 7) =
        jacobiSym ((4 * k + 2 - j : ℕ) : ℤ) (12 * k + 7)
      rw [jacobi_sub_left]
      have := hχ3 ((4 * k + 2 - j : ℕ) : ℤ)
      simp only [χ, M] at this
      rw [this, neg_neg]
  have hA2 : A2 = a165460 k - a165605 k := by
    have htot : ∑ i ∈ Finset.range (6 * k + 4), χ ((3 * i : ℕ) : ℤ) = -a165605 k := by
      rw [hS2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      exact hχ3 (i : ℤ)
    have hsplit : ∑ i ∈ Finset.range (6 * k + 4), χ ((3 * i : ℕ) : ℤ) =
        (∑ i ∈ Finset.range (4 * k + 3), χ ((3 * i : ℕ) : ℤ)) +
        (∑ i ∈ Finset.Ico (4 * k + 3) (6 * k + 4), χ ((3 * i : ℕ) : ℤ)) :=
      (Finset.sum_range_add_sum_Ico (fun i => χ ((3 * i : ℕ) : ℤ))
        (by omega : 4 * k + 3 ≤ 6 * k + 4)).symm
    have hfirst : ∑ i ∈ Finset.range (4 * k + 3), χ ((3 * i : ℕ) : ℤ) = -a165460 k := by
      rw [hS3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      exact hχ3 (i : ℤ)
    have hsecond : ∑ i ∈ Finset.Ico (4 * k + 3) (6 * k + 4), χ ((3 * i : ℕ) : ℤ) = A2 := by
      simp only [A2]
      symm
      refine Finset.sum_nbij (fun j => j + (4 * k + 3)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Ico]
        omega
      · intro j₁ _ j₂ _ heq
        dsimp only at heq
        omega
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht
        refine ⟨t - (4 * k + 3), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · dsimp only; omega
      · intro j _
        have hcast : ((3 * (j + (4 * k + 3)) : ℕ) : ℤ) =
            ((12 * k + 7 : ℕ) : ℤ) + ((3 * j + 2 : ℕ) : ℤ) := by
          omega
        rw [hcast]
        exact (jacobi_add_mod_left k ((3 * j + 2 : ℕ) : ℤ)).symm
    linarith
  have hI1 : I1 = a165460 k - a165605 k := by linarith
  have hI3 : I3 = -I1 := by linarith
  have h2I1 : χ 2 * I1 = ∑ j ∈ Finset.range (2 * k + 2), χ ((2 * j : ℕ) : ℤ) := by
    simp only [I1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    exact (jacobiSym.mul_left 2 (j : ℤ) M).symm
  have h2I3 : χ 2 * I3 = -∑ j ∈ Finset.range (2 * k + 1), χ ((2 * j + 1 : ℕ) : ℤ) := by
    simp only [I3, Finset.mul_sum, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun j => 6 * k + 3 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht
      refine ⟨6 * k + 3 - t, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · dsimp only; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hmul : χ 2 * χ ((6 * k + 3 - j : ℕ) : ℤ) = χ (2 * ((6 * k + 3 - j : ℕ) : ℤ)) :=
        (jacobiSym.mul_left 2 ((6 * k + 3 - j : ℕ) : ℤ) M).symm
      rw [hmul]
      have hcast : 2 * ((6 * k + 3 - j : ℕ) : ℤ) =
          ((12 * k + 7 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ) := by
        omega
      rw [hcast]
      exact (jacobi_sub_left k ((2 * j + 1 : ℕ) : ℤ)).symm
  have hS3_eo : a165460 k =
      (∑ j ∈ Finset.range (2 * k + 2), χ ((2 * j : ℕ) : ℤ)) +
      (∑ j ∈ Finset.range (2 * k + 1), χ ((2 * j + 1 : ℕ) : ℤ)) := by
    rw [hS3]
    have h4 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by omega
    rw [h4]
    exact sum_range_two_mul_add_one (fun i => χ (i : ℤ)) (2 * k + 1)
  rw [hI3] at h2I3
  have hfinal : 2 * χ 2 * I1 = a165460 k := by linarith
  rw [hI1] at hfinal
  exact hfinal

theorem solved : ∀ n : ℕ, a165460 (2 * n) = 2 * a165605 (2 * n) ∧
    3 * a165460 (2 * n + 1) = 2 * a165605 (2 * n + 1) := by
  intro n
  constructor
  · have h := main_identity (2 * n)
    rw [jacobi_two_even n] at h
    linarith
  · have h := main_identity (2 * n + 1)
    rw [jacobi_two_odd n] at h
    linarith

end OMA.Proof_oeis_a165460

theorem OMA.solution : type_of% @OMA.S_oeis_a165460.main :=
  OMA.Proof_oeis_a165460.solved
