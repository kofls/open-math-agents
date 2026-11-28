import OMAStatements.S_mo_40662

open Matrix

namespace Mo40662Proof

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma sum_symm_eq_diag {n : ℕ} (f : Fin n → Fin n → ZMod 2)
    (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  rw [← Fintype.sum_prod_type']
  let S_eq : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2
  let S_lt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let S_gt : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ⟨i, j⟩
    simp only [S_eq, S_lt, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_eq, S_lt, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and] at hp1 hp2
    rcases hp2 with h | h <;> exact ne_of_lt h (by simp [hp1])
  have hd2 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_lt, S_gt, Finset.mem_univ, Finset.mem_filter, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
  have hswap : (∑ p ∈ S_lt, f p.1 p.2) = ∑ p ∈ S_gt, f p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_coe, Finset.mem_univ, Finset.mem_filter, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [S_lt, S_gt, Finset.mem_coe, Finset.mem_univ, Finset.mem_filter, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p _
      exact hf p.1 p.2
  rw [hswap, zmod2_add_self, add_zero]
  refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p hp q hq hpq
    simp only [S_eq, Finset.mem_coe, Finset.mem_univ, Finset.mem_filter, true_and] at hp hq
    exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
  · intro i _
    exact ⟨(i, i), by simp [S_eq], rfl⟩
  · intro p hp
    simp only [S_eq, Finset.mem_coe, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    rw [hp]

private lemma trace_mul_symm {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (ZMod 2))
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    Matrix.trace (X * Y) = ∑ i, X i i * Y i i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine sum_symm_eq_diag (fun i j => X i j * Y j i) fun i j => ?_
  have hx : X j i = X i j := by
    have := congr_fun (congr_fun hX i) j
    simpa [Matrix.transpose_apply] using this
  have hy : Y i j = Y j i := by
    have := congr_fun (congr_fun hY j) i
    simpa [Matrix.transpose_apply] using this
  rw [hx, hy]

private lemma trace_sq_eq_trace {n : ℕ} (P : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.trace (P * P) = Matrix.trace P := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_symm_eq_diag (fun i j => P i j * P j i) (fun i j => mul_comm _ _)]
  exact Finset.sum_congr rfl fun i _ => zmod2_mul_self (P i i)

lemma solve (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    (∑ i, ∑ j, ∑ k, A i j * B i j * C i k * D i k) = 0 := by
  have h1 := (SymplecticGroup.fromBlocks_mem_iff).1 hM
  have hM' : Matrix.fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
    simpa [Matrix.fromBlocks_transpose] using SymplecticGroup.transpose_mem hM
  have h2 := (SymplecticGroup.fromBlocks_mem_iff).1 hM'
  have hAB : (A * Bᵀ)ᵀ = A * Bᵀ := by
    simpa [Matrix.transpose_mul] using h2.1.symm
  have hCD : (C * Dᵀ)ᵀ = C * Dᵀ := by
    simpa [Matrix.transpose_mul] using h2.2.1.symm
  have hAD : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg Matrix.transpose h1.2.2
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using this
  have hBC : Bᵀ * C = 1 + Dᵀ * A := by
    ext i j
    have hij := congr_fun (congr_fun hAD i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    rw [sub_eq_add_neg, zmod2_neg] at hij
    have h := congrArg (fun z => (Dᵀ * A) i j + z) hij
    simp only [← add_assoc, zmod2_add_self, zero_add] at h
    rw [h, add_comm]
  have hsum : (∑ i, ∑ j, ∑ k, A i j * B i j * C i k * D i k) =
      ∑ i, (A * Bᵀ) i i * (C * Dᵀ) i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hsum, ← trace_mul_symm (A * Bᵀ) (C * Dᵀ) hAB hCD]
  have hcyc : Matrix.trace ((A * Bᵀ) * (C * Dᵀ)) = Matrix.trace ((Dᵀ * A) * (Bᵀ * C)) := by
    calc Matrix.trace ((A * Bᵀ) * (C * Dᵀ))
        = Matrix.trace (((A * Bᵀ) * C) * Dᵀ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Dᵀ * ((A * Bᵀ) * C)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Dᵀ * A) * (Bᵀ * C)) := by simp [Matrix.mul_assoc]
  rw [hcyc, hBC, mul_add, mul_one, Matrix.trace_add, trace_sq_eq_trace]
  exact zmod2_add_self _

end Mo40662Proof

theorem OMA.solution : type_of% @OMA.S_mo_40662.main :=
  Mo40662Proof.solve
