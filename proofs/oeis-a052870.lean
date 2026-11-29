import OMAStatements.S_oeis_a052870

namespace OMA.S_oeis_a052870

open PowerSeries Finset
open scoped PowerSeries

noncomputable section

open Classical

/-! ### Part 1: Existence and uniqueness of `grammar m` -/

private lemma bitIndex_lt_self {t b : ℕ} (hb : b ∈ Finset.equivBitIndices t) : b < t := by
  have hle : 2 ^ b ≤ ∑ i ∈ Finset.equivBitIndices t, 2 ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
  rw [Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow] at hle
  have hlt : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private def mFun (t : ℕ) : ℕ :=
  ∑ b ∈ (Finset.equivBitIndices t).attach,
    ((Nat.unpair b.1).1 + 1 + mFun (Nat.unpair b.1).2)
termination_by t
decreasing_by
  have hlt : b.1 < t := bitIndex_lt_self b.2
  have hur : (Nat.unpair b.1).2 ≤ b.1 := Nat.unpair_right_le b.1
  omega

private lemma grammar_mFun : grammar mFun := by
  intro t
  rw [mFun]
  exact Finset.sum_attach (Finset.equivBitIndices t)
    (fun b => (Nat.unpair b).1 + 1 + mFun (Nat.unpair b).2)

private lemma grammar_unique {m₁ m₂ : ℕ → ℕ} (h₁ : grammar m₁) (h₂ : grammar m₂) : m₁ = m₂ := by
  funext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [h₁ t, h₂ t]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hlt : (Nat.unpair b).2 < t := lt_of_le_of_lt (Nat.unpair_right_le b) (bitIndex_lt_self hb)
    rw [ih _ hlt]

/-! ### Part 2: Finiteness, `branches`, and `differences` -/

private def bWeight (m : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Nat.unpair b).1 + 1 + m (Nat.unpair b).2

private lemma bWeight_pos (m : ℕ → ℕ) (b : ℕ) : 1 ≤ bWeight m b := by
  unfold bWeight; omega

private lemma grammar_zero {m : ℕ → ℕ} (hm : grammar m) : m 0 = 0 := by
  rw [hm 0]
  simp [Finset.equivBitIndices_apply]

private lemma grammar_eq_zero_iff {m : ℕ → ℕ} (hm : grammar m) (t : ℕ) : m t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    by_contra hne
    have hnonempty : (Finset.equivBitIndices t).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum : ∑ i ∈ Finset.equivBitIndices t, 2 ^ i = t := by
        rw [Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow]
      rw [hemp, Finset.sum_empty] at hsum
      exact hne hsum.symm
    obtain ⟨b, hb⟩ := hnonempty
    have hle : bWeight m b ≤ m t := by
      rw [hm t]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
    have hpos := bWeight_pos m b
    omega
  · rintro rfl; exact grammar_zero hm

private lemma finite_m_le {m : ℕ → ℕ} (hm : grammar m) :
    ∀ n : ℕ, Set.Finite {t : ℕ | m t ≤ n} := by
  intro n
  induction n with
  | zero =>
    refine (Set.finite_singleton 0).subset ?_
    intro t ht
    simp only [Set.mem_setOf_eq, Nat.le_zero, grammar_eq_zero_iff hm] at ht
    exact ht
  | succ n ih =>
    set S : Finset ℕ := ih.toFinset
    set B : Finset ℕ := (Finset.range (n + 1) ×ˢ S).image (fun p => Nat.pair p.1 p.2)
    refine (B.powerset.image Finset.equivBitIndices.symm).finite_toSet.subset ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨Finset.equivBitIndices t, ?_, Finset.equivBitIndices.symm_apply_apply t⟩
    rw [Finset.mem_powerset]
    intro b hb
    have hle : bWeight m b ≤ m t := by
      rw [hm t]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
    rw [Finset.mem_image]
    refine ⟨Nat.unpair b, ?_, Nat.pair_unpair b⟩
    rw [Finset.mem_product, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    unfold bWeight at hle
    exact ⟨by omega, by omega⟩

private lemma finite_bWeight_le {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    Set.Finite {b : ℕ | bWeight m b ≤ N} := by
  have hS := finite_m_le hm N
  refine ((Finset.range (N + 1) ×ˢ hS.toFinset).image (fun p => Nat.pair p.1 p.2)).finite_toSet.subset ?_
  intro b hb
  simp only [Set.mem_setOf_eq, bWeight] at hb
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨Nat.unpair b, ?_, Nat.pair_unpair b⟩
  rw [Finset.mem_product, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨by omega, by omega⟩

private def T_eq {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (finite_m_le hm n).toFinset.filter (fun t => m t = n)

private def T_lt {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (finite_m_le hm n).toFinset.filter (fun t => m t < n)

private def B_eq {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) : Finset ℕ :=
  (finite_bWeight_le hm n).toFinset.filter (fun b => bWeight m b = n)

private def B_le {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) : Finset ℕ :=
  (finite_bWeight_le hm N).toFinset

private lemma mem_T_eq {m : ℕ → ℕ} (hm : grammar m) {n t : ℕ} : t ∈ T_eq hm n ↔ m t = n := by
  simp only [T_eq, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

private lemma mem_T_lt {m : ℕ → ℕ} (hm : grammar m) {n t : ℕ} : t ∈ T_lt hm n ↔ m t < n := by
  simp only [T_lt, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩

private lemma mem_B_eq {m : ℕ → ℕ} (hm : grammar m) {n b : ℕ} : b ∈ B_eq hm n ↔ bWeight m b = n := by
  simp only [B_eq, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

private lemma mem_B_le {m : ℕ → ℕ} (hm : grammar m) {N b : ℕ} : b ∈ B_le hm N ↔ bWeight m b ≤ N := by
  simp only [B_le, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private lemma branches_eq_card_B_eq {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = (B_eq hm n).card := by
  unfold branches
  have heq : ({b : ℕ // (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 = n} : Type) ≃
      {b : ℕ // b ∈ B_eq hm n} :=
    Equiv.subtypeEquivRight (fun b => (mem_B_eq hm).symm)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_B_eq_card_T_lt {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    (B_eq hm n).card = (T_lt hm n).card := by
  refine Finset.card_bij (fun b _ => (Nat.unpair b).2) ?_ ?_ ?_
  · intro b hb
    rw [mem_B_eq] at hb
    rw [mem_T_lt]
    unfold bWeight at hb; omega
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [mem_B_eq] at hb₁ hb₂
    unfold bWeight at hb₁ hb₂
    have h1 : (Nat.unpair b₁).1 = (Nat.unpair b₂).1 := by rw [heq] at hb₁; omega
    rw [← Nat.pair_unpair b₁, ← Nat.pair_unpair b₂, h1, heq]
  · intro t ht
    rw [mem_T_lt] at ht
    refine ⟨Nat.pair (n - 1 - m t) t, ?_, by rw [Nat.unpair_pair]⟩
    simp only [mem_B_eq, bWeight, Nat.unpair_pair]
    omega

private lemma branches_eq_card_T_lt {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = (T_lt hm n).card := by
  rw [branches_eq_card_B_eq hm n, card_B_eq_card_T_lt hm n]

private lemma card_T_lt_succ {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    (T_lt hm (n + 1)).card = (T_lt hm n).card + (T_eq hm n).card := by
  have hunion : T_lt hm (n + 1) = T_lt hm n ∪ T_eq hm n := by
    ext t
    simp only [Finset.mem_union, mem_T_lt, mem_T_eq]
    omega
  have hdisj : Disjoint (T_lt hm n) (T_eq hm n) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [mem_T_lt] at h1
    rw [mem_T_eq] at h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma differences_eq_card_T_eq {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    differences m n = (T_eq hm n).card := by
  unfold differences
  rw [branches_eq_card_T_lt hm (n + 1), branches_eq_card_T_lt hm n, card_T_lt_succ hm n]
  omega

private lemma branches_eq_sum_differences {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = ∑ k ∈ range n, differences m k := by
  induction n with
  | zero =>
    rw [branches_eq_card_T_lt hm 0, Finset.sum_range_zero]
    have hemp : T_lt hm 0 = ∅ := by
      ext t; simp [mem_T_lt]
    rw [hemp, Finset.card_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, branches_eq_card_T_lt hm (n + 1),
      branches_eq_card_T_lt hm n, card_T_lt_succ hm n, differences_eq_card_T_eq hm n]

/-! ### Part 3: `partialProduct` equals `∏ b ∈ B_le hm N, (1 + X ^ bWeight m b)` and stabilizes -/

private lemma partialProduct_eq_prod_B_le {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    partialProduct m N = ∏ b ∈ B_le hm N, (1 + (X : ℚ⟦X⟧) ^ bWeight m b) := by
  unfold partialProduct
  have hstep1 : ∀ d : ℕ,
      ∏ k ∈ range (d + 1), (1 + (X : ℚ⟦X⟧) ^ (d + 1)) ^ differences m k =
      ∏ b ∈ B_eq hm (d + 1), (1 + (X : ℚ⟦X⟧) ^ bWeight m b) := by
    intro d
    rw [Finset.prod_pow_eq_pow_sum, ← branches_eq_sum_differences hm (d + 1),
      branches_eq_card_B_eq hm (d + 1)]
    have hconst : ∏ b ∈ B_eq hm (d + 1), (1 + (X : ℚ⟦X⟧) ^ bWeight m b) =
        ∏ _b ∈ B_eq hm (d + 1), (1 + (X : ℚ⟦X⟧) ^ (d + 1)) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [mem_B_eq] at hb; rw [hb]
    rw [hconst, Finset.prod_const]
  simp_rw [hstep1]
  have hbiUnion : B_le hm N = (range N).biUnion (fun d => B_eq hm (d + 1)) := by
    ext b
    simp only [mem_B_le, Finset.mem_biUnion, Finset.mem_range, mem_B_eq]
    constructor
    · intro hle
      have hpos := bWeight_pos m b
      exact ⟨bWeight m b - 1, by omega, by omega⟩
    · rintro ⟨d, hd, heq⟩; omega
  have hdisj : Set.PairwiseDisjoint (↑(range N) : Set ℕ) (fun d => B_eq hm (d + 1)) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b h1 h2
    rw [mem_B_eq] at h1 h2
    omega
  rw [hbiUnion, Finset.prod_biUnion hdisj]

private lemma coeff_partialProduct {m : ℕ → ℕ} (hm : grammar m) {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialProduct m N) = coeff n (series m) := by
  rw [partialProduct_eq_prod_B_le hm N, Finset.prod_one_add]
  have hpow : ∀ S ∈ (B_le hm N).powerset,
      ∏ b ∈ S, (X : ℚ⟦X⟧) ^ bWeight m b = (X : ℚ⟦X⟧) ^ (∑ b ∈ S, bWeight m b) := by
    intro S _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hpow, map_sum]
  have hcoeff : ∑ S ∈ (B_le hm N).powerset, coeff n ((X : ℚ⟦X⟧) ^ (∑ b ∈ S, bWeight m b)) =
      (((B_le hm N).powerset.filter (fun S => ∑ b ∈ S, bWeight m b = n)).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [coeff_X_pow]
    by_cases h : ∑ b ∈ S, bWeight m b = n
    · rw [if_pos h.symm, if_pos h]; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  rw [hcoeff, series, coeff_mk, differences_eq_card_T_eq hm n]
  congr 1
  refine Finset.card_bij (fun S _ => Finset.equivBitIndices.symm S) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [mem_T_eq, hm, Finset.equivBitIndices.apply_symm_apply]
    exact hS.2
  · intro S₁ _ S₂ _ heq
    exact Finset.equivBitIndices.symm.injective heq
  · intro t ht
    rw [mem_T_eq] at ht
    refine ⟨Finset.equivBitIndices t, ?_, Finset.equivBitIndices.symm_apply_apply t⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [mem_B_le]
      have hle : bWeight m b ≤ m t := by
        rw [hm t]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
      omega
    · simp only [bWeight]; rw [← hm t]; exact ht

/-! ### Part 4: `partialLog` stabilization and exponential identity -/

private lemma coeff_partialLog_eq {m : ℕ → ℕ} {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialLog m N) = coeff n (logArgument m) := by
  rw [logArgument, coeff_mk, partialLog, partialLog, map_sum, map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) fun j hj hnot => ?_
  rw [Finset.mem_range] at hj hnot
  have hmul :
      C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) * subst (X ^ (j + 1)) (series m) *
        X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ =
      X ^ (j + 1) * (C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
        subst (X ^ (j + 1)) (series m) * (1 - X ^ (j + 1))⁻¹) := by ring
  rw [hmul, coeff_X_pow_mul', if_neg (by omega)]

private def logOneAdd (w : ℕ) : ℚ⟦X⟧ :=
  mk fun k => if k = 0 then 0 else if w ∣ k then (-1 : ℚ) ^ (k / w + 1) / ((k / w : ℕ) : ℚ) else 0

private lemma constantCoeff_logOneAdd (w : ℕ) : constantCoeff (logOneAdd w) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, logOneAdd, coeff_mk]
  simp

private lemma constantCoeff_subst_exp {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) :
    constantCoeff (subst f (PowerSeries.exp ℚ)) = 1 := by
  have hhas : HasSubst f := HasSubst.of_constantCoeff_zero hf0
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hhas (PowerSeries.exp ℚ) 0]
  rw [finsum_eq_single _ 0]
  · rw [pow_zero, coeff_zero_eq_constantCoeff, constantCoeff_exp, map_one, smul_eq_mul, mul_one]
  · intro d hd
    have h0 : coeff 0 (f ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, hf0, zero_pow hd]
    rw [h0, smul_zero]

private lemma deriv_subst_exp {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) :
    derivative ℚ (subst f (PowerSeries.exp ℚ)) = subst f (PowerSeries.exp ℚ) * derivative ℚ f := by
  have hhas : HasSubst f := HasSubst.of_constantCoeff_zero hf0
  rw [PowerSeries.derivative_subst hhas, PowerSeries.derivative_exp]

private lemma subst_exp_neg_mul {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) :
    subst f (PowerSeries.exp ℚ) * subst (-f) (PowerSeries.exp ℚ) = 1 := by
  have hnf0 : constantCoeff (-f) = 0 := by simp [hf0]
  apply PowerSeries.derivative.ext
  · rw [(derivative ℚ).leibniz, deriv_subst_exp hf0, deriv_subst_exp hnf0, map_neg,
      PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_subst_exp hf0, constantCoeff_subst_exp hnf0, map_one, mul_one]

private lemma subst_exp_add {f g : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0) :
    subst (f + g) (PowerSeries.exp ℚ) = subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := by
  have hfg0 : constantCoeff (f + g) = 0 := by simp [hf0, hg0]
  have hnf0 : constantCoeff (-f) = 0 := by simp [hf0]
  have hng0 : constantCoeff (-g) = 0 := by simp [hg0]
  have hprod1 : subst (f + g) (PowerSeries.exp ℚ) *
      (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) = 1 := by
    apply PowerSeries.derivative.ext
    · rw [(derivative ℚ).leibniz, (derivative ℚ).leibniz, deriv_subst_exp hfg0,
        deriv_subst_exp hnf0, deriv_subst_exp hng0, map_add, map_neg, map_neg,
        PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_subst_exp hfg0, constantCoeff_subst_exp hnf0,
        constantCoeff_subst_exp hng0, map_one, mul_one, mul_one]
  calc subst (f + g) (PowerSeries.exp ℚ)
      = subst (f + g) (PowerSeries.exp ℚ) *
          ((subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) *
            (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ))) := by
        have h1 : (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) *
            (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) = 1 := by
          calc _ = (subst f (PowerSeries.exp ℚ) * subst (-f) (PowerSeries.exp ℚ)) *
                (subst g (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) := by ring
            _ = 1 * 1 := by rw [subst_exp_neg_mul hf0, subst_exp_neg_mul hg0]
            _ = 1 := mul_one 1
        rw [h1, mul_one]
    _ = (subst (f + g) (PowerSeries.exp ℚ) *
          (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ))) *
          (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) := by ring
    _ = subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := by rw [hprod1, one_mul]

private lemma subst_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf0 : ∀ i ∈ s, constantCoeff (f i) = 0) :
    subst (∑ i ∈ s, f i) (PowerSeries.exp ℚ) = ∏ i ∈ s, subst (f i) (PowerSeries.exp ℚ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : constantCoeff (f a) = 0 := hf0 a (Finset.mem_insert_self a s)
    have hs0 : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    rw [subst_exp_add ha0 hs0, ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))]

private lemma deriv_logOneAdd_mul (w : ℕ) (hw : 1 ≤ w) :
    derivative ℚ (logOneAdd w) * (1 + (X : ℚ⟦X⟧) ^ w) = derivative ℚ (1 + (X : ℚ⟦X⟧) ^ w) := by
  have hcoeff_dL : ∀ k : ℕ, coeff k (derivative ℚ (logOneAdd w)) =
      if w ∣ k + 1 then (w : ℚ) * (-1 : ℚ) ^ ((k + 1) / w + 1) else 0 := by
    intro k
    rw [coeff_derivative, logOneAdd, coeff_mk, if_neg (Nat.succ_ne_zero k)]
    by_cases hd : w ∣ k + 1
    · rw [if_pos hd, if_pos hd]
      obtain ⟨q, hq⟩ := hd
      have hq_pos : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        subst this; omega
      have hdiv : (k + 1) / w = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hdiv]
      have hcast : ((k : ℚ) + 1) = (w : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hq_ne : (q : ℚ) ≠ 0 := by positivity
      rw [hcast]
      field_simp
    · rw [if_neg hd, if_neg hd, zero_mul]
  ext k
  rw [mul_add, mul_one, map_add, map_add, PowerSeries.derivative_one, zero_add,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    show (w : ℚ⟦X⟧) = C (w : ℚ) from map_natCast C w, coeff_C_mul, coeff_X_pow]
  rw [mul_comm (derivative ℚ (logOneAdd w)) (X ^ w), coeff_X_pow_mul']
  by_cases hkw : w ≤ k
  · rw [if_pos hkw, hcoeff_dL k, hcoeff_dL (k - w), if_neg (show k ≠ w - 1 by omega)]
    have hdiv_iff : w ∣ k + 1 ↔ w ∣ (k - w) + 1 := by
      have hk : k + 1 = (k - w + 1) + w := by omega
      rw [hk, Nat.dvd_add_self_right]
    by_cases hd : w ∣ k + 1
    · rw [if_pos hd, if_pos (hdiv_iff.mp hd)]
      have hq : (k + 1) / w = (k - w + 1) / w + 1 := by
        have hk : k + 1 = (k - w + 1) + w := by omega
        rw [hk, Nat.add_div_right _ (by omega)]
      rw [hq, show (k - w + 1) / w + 1 + 1 = ((k - w + 1) / w + 1) + 1 by omega, pow_succ]
      ring
    · rw [if_neg hd, if_neg (mt hdiv_iff.mpr hd), add_zero, mul_zero]
  · rw [if_neg hkw, add_zero, hcoeff_dL k]
    by_cases heq : k = w - 1
    · subst heq
      have h1 : w - 1 + 1 = w := by omega
      rw [if_pos rfl, h1, if_pos (dvd_refl w), Nat.div_self (by omega)]
      norm_num
    · have hnd : ¬ w ∣ k + 1 := by
        intro hd
        have hle := Nat.le_of_dvd (Nat.succ_pos k) hd
        omega
      rw [if_neg heq, if_neg hnd, mul_zero]

private lemma subst_exp_logOneAdd (w : ℕ) (hw : 1 ≤ w) :
    subst (logOneAdd w) (PowerSeries.exp ℚ) = 1 + (X : ℚ⟦X⟧) ^ w := by
  have hL0 : constantCoeff (logOneAdd w) = 0 := constantCoeff_logOneAdd w
  have hnL0 : constantCoeff (-logOneAdd w) = 0 := by simp [hL0]
  have hprod1 : (1 + (X : ℚ⟦X⟧) ^ w) * subst (-logOneAdd w) (PowerSeries.exp ℚ) = 1 := by
    apply PowerSeries.derivative.ext
    · rw [(derivative ℚ).leibniz, deriv_subst_exp hnL0, map_neg, PowerSeries.derivative_one,
        smul_eq_mul, smul_eq_mul, ← deriv_logOneAdd_mul w hw]
      ring
    · rw [map_mul, map_add, map_one, map_pow, constantCoeff_X, zero_pow (by omega), add_zero,
        constantCoeff_subst_exp hnL0, mul_one]
  calc subst (logOneAdd w) (PowerSeries.exp ℚ)
      = subst (logOneAdd w) (PowerSeries.exp ℚ) *
          ((1 + (X : ℚ⟦X⟧) ^ w) * subst (-logOneAdd w) (PowerSeries.exp ℚ)) := by
        rw [hprod1, mul_one]
    _ = (subst (logOneAdd w) (PowerSeries.exp ℚ) * subst (-logOneAdd w) (PowerSeries.exp ℚ)) *
          (1 + (X : ℚ⟦X⟧) ^ w) := by ring
    _ = 1 + (X : ℚ⟦X⟧) ^ w := by rw [subst_exp_neg_mul hL0, one_mul]

private lemma coeff_series_mul_X_inv {m : ℕ → ℕ} (hm : grammar m) (r : ℕ) :
    coeff r (series m * X * (1 - X)⁻¹) = (branches m r : ℚ) := by
  have hinv : (1 - (X : ℚ⟦X⟧))⁻¹ = mk (fun _ => (1 : ℚ)) := by
    have hmul : (1 - (X : ℚ⟦X⟧)) * mk (fun _ => (1 : ℚ)) = 1 := by
      ext n
      rw [sub_mul, one_mul, map_sub, coeff_one]
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, sub_zero,
          ← coeff_zero_eq_constantCoeff, coeff_mk, if_pos rfl]
      | succ n =>
        rw [coeff_mk, coeff_succ_X_mul, coeff_mk, sub_self, if_neg (Nat.succ_ne_zero n)]
    have hu : (1 - (X : ℚ⟦X⟧)) * (1 - (X : ℚ⟦X⟧))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel (1 - X) (by simp)
    have hunit : IsUnit (1 - (X : ℚ⟦X⟧)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    exact hunit.mul_left_cancel (hu.trans hmul.symm)
  rw [hinv, mul_comm (series m) X, mul_assoc]
  cases r with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
      branches_eq_sum_differences hm 0, Finset.sum_range_zero, Nat.cast_zero]
  | succ r =>
    rw [coeff_succ_X_mul, coeff_mul, branches_eq_sum_differences hm (r + 1), Nat.cast_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [series, coeff_mk, coeff_mk, mul_one]

private lemma coeff_log_sum_eq {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    ∀ k ≤ N, coeff k (∑ b ∈ B_le hm N, logOneAdd (bWeight m b)) = coeff k (logArgument m) := by
  intro k hk
  cases k with
  | zero =>
    rw [map_sum, logArgument, coeff_mk, partialLog, Finset.sum_range_zero, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_zero_eq_constantCoeff, constantCoeff_logOneAdd]
  | succ k' =>
    set k := k' + 1
    rw [logArgument, coeff_mk, partialLog, map_sum, map_sum]
    have hRHS : ∀ j ∈ range k,
        coeff k (C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
          subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹) =
        if (j + 1) ∣ k then
          ((-1 : ℚ) ^ (j + 2) / ((j + 1 : ℕ) : ℚ)) * (branches m (k / (j + 1)) : ℚ)
        else 0 := by
      intro j _
      have hj1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hhas : HasSubst ((X : ℚ⟦X⟧) ^ (j + 1)) := HasSubst.X_pow hj1
      have hsub_inv : subst ((X : ℚ⟦X⟧) ^ (j + 1)) ((1 - (X : ℚ⟦X⟧))⁻¹) =
          (1 - (X : ℚ⟦X⟧) ^ (j + 1))⁻¹ := by
        have h1 : (1 - (X : ℚ⟦X⟧) ^ (j + 1)) * subst ((X : ℚ⟦X⟧) ^ (j + 1)) ((1 - (X : ℚ⟦X⟧))⁻¹) = 1 := by
          have hm1 : (1 - (X : ℚ⟦X⟧)) * (1 - (X : ℚ⟦X⟧))⁻¹ = 1 :=
            PowerSeries.mul_inv_cancel (1 - X) (by simp)
          have hs := congrArg (subst ((X : ℚ⟦X⟧) ^ (j + 1))) hm1
          rw [subst_mul hhas, subst_sub hhas, subst_X hhas] at hs
          have hC1 : subst ((X : ℚ⟦X⟧) ^ (j + 1)) (1 : ℚ⟦X⟧) = 1 := by
            rw [show (1 : ℚ⟦X⟧) = C 1 from rfl, subst_C]; rfl
          rw [hC1] at hs
          exact hs
        have h2 : (1 - (X : ℚ⟦X⟧) ^ (j + 1)) * (1 - (X : ℚ⟦X⟧) ^ (j + 1))⁻¹ = 1 :=
          PowerSeries.mul_inv_cancel (1 - X ^ (j + 1)) (by simp [hj1])
        have hunit : IsUnit (1 - (X : ℚ⟦X⟧) ^ (j + 1)) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hj1])
        exact hunit.mul_left_cancel (h1.trans h2.symm)
      have hcomb :
          subst ((X : ℚ⟦X⟧) ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ =
          subst ((X : ℚ⟦X⟧) ^ (j + 1)) (series m * X * (1 - X)⁻¹) := by
        rw [subst_mul hhas, subst_mul hhas, subst_X hhas, hsub_inv]
      have hrew :
          C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
            subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ =
          C ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) *
            (subst (X ^ (j + 1)) (series m) * X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹) := by ring
      rw [hrew, hcomb, coeff_C_mul, PowerSeries.coeff_subst_X_pow hj1]
      split_ifs with hd
      · simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_series_mul_X_inv hm]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hRHS]
    -- Now rewrite LHS by grouping B_le hm N by bWeight m b
    have hbiUnion : B_le hm N = (range N).biUnion (fun d => B_eq hm (d + 1)) := by
      ext b
      simp only [mem_B_le, Finset.mem_biUnion, Finset.mem_range, mem_B_eq]
      constructor
      · intro hle
        have hpos := bWeight_pos m b
        exact ⟨bWeight m b - 1, by omega, by omega⟩
      · rintro ⟨d, hd, heq⟩; omega
    have hdisj : Set.PairwiseDisjoint (↑(range N) : Set ℕ) (fun d => B_eq hm (d + 1)) := by
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b h1 h2
      rw [mem_B_eq] at h1 h2
      omega
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    have hgroup : ∀ d ∈ range N,
        ∑ b ∈ B_eq hm (d + 1), coeff k (logOneAdd (bWeight m b)) =
        if (d + 1) ∣ k then
          ((-1 : ℚ) ^ (k / (d + 1) + 1) / ((k / (d + 1) : ℕ) : ℚ)) * (branches m (d + 1) : ℚ)
        else 0 := by
      intro d _
      have hcongr : ∑ b ∈ B_eq hm (d + 1), coeff k (logOneAdd (bWeight m b)) =
          ∑ _b ∈ B_eq hm (d + 1), coeff k (logOneAdd (d + 1)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [mem_B_eq] at hb; rw [hb]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← branches_eq_card_B_eq hm (d + 1),
        logOneAdd, coeff_mk, if_neg (Nat.succ_ne_zero k')]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hgroup]
    -- Restrict LHS from range N to range k (since d + 1 ∣ k implies d + 1 ≤ k, i.e. d < k)
    have hsub : ∑ d ∈ range N,
          (if (d + 1) ∣ k then
            ((-1 : ℚ) ^ (k / (d + 1) + 1) / ((k / (d + 1) : ℕ) : ℚ)) * (branches m (d + 1) : ℚ)
          else 0) =
        ∑ d ∈ range k,
          (if (d + 1) ∣ k then
            ((-1 : ℚ) ^ (k / (d + 1) + 1) / ((k / (d + 1) : ℕ) : ℚ)) * (branches m (d + 1) : ℚ)
          else 0) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hk) fun d hd hnot => ?_
      rw [Finset.mem_range] at hd hnot
      rw [if_neg]
      intro hdiv
      have hle := Nat.le_of_dvd (Nat.succ_pos k') hdiv
      omega
    rw [hsub]
    -- Bijection on divisors of k: d + 1 ↔ k / (d + 1)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => k / (d + 1) - 1) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd ⊢
      have hq_pos : 1 ≤ k / (d + 1) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hd.2) (Nat.succ_pos d)
      have hq_le : k / (d + 1) ≤ k := Nat.div_le_self k (d + 1)
      have hq_eq : k / (d + 1) - 1 + 1 = k / (d + 1) := by omega
      rw [hq_eq]
      exact ⟨by omega, Nat.div_dvd_of_dvd hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hd₁ hd₂
      have hp1 : 1 ≤ k / (d₁ + 1) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hd₁.2) (Nat.succ_pos d₁)
      have hp2 : 1 ≤ k / (d₂ + 1) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hd₂.2) (Nat.succ_pos d₂)
      have hq : k / (d₁ + 1) = k / (d₂ + 1) := by omega
      have h1 : (d₁ + 1) * (k / (d₁ + 1)) = k := Nat.mul_div_cancel' hd₁.2
      have h2 : (d₂ + 1) * (k / (d₂ + 1)) = k := Nat.mul_div_cancel' hd₂.2
      rw [hq] at h1
      have hmul : d₁ + 1 = d₂ + 1 := Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hq_pos : 1 ≤ k / (j + 1) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hj.2) (Nat.succ_pos j)
      have hq_le : k / (j + 1) ≤ k := Nat.div_le_self k (j + 1)
      refine ⟨k / (j + 1) - 1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hq_eq : k / (j + 1) - 1 + 1 = k / (j + 1) := by omega
        rw [hq_eq]
        exact ⟨by omega, Nat.div_dvd_of_dvd hj.2⟩
      · have hq_eq : k / (j + 1) - 1 + 1 = k / (j + 1) := by omega
        rw [hq_eq, Nat.div_div_self hj.2 (Nat.succ_ne_zero k')]
        omega
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      have hp : 1 ≤ k / (d + 1) := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hd.2) (Nat.succ_pos d)
      have hq1 : k / (d + 1) - 1 + 1 = k / (d + 1) := by omega
      have hq2 : k / (d + 1) - 1 + 2 = k / (d + 1) + 1 := by omega
      rw [hq2, hq1, Nat.div_div_self hd.2 (Nat.succ_ne_zero k')]

private lemma coeff_pow_eq_zero_of_lt {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0) :
    ∀ d n : ℕ, n < d → coeff n (f ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hf0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_congr {f g : ℚ⟦X⟧} (m : ℕ) (hfg : ∀ j ≤ m, coeff j f = coeff j g) :
    ∀ d n : ℕ, n ≤ m → coeff n (f ^ d) = coeff n (g ^ d) := by
  intro d
  induction d with
  | zero => intro n _; simp
  | succ d ih =>
    intro n hn
    rw [pow_succ f d, pow_succ g d, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), hfg p.2 (by omega)]

private lemma coeff_subst_congr_left {a b f : ℚ⟦X⟧} (ha0 : constantCoeff a = 0)
    (hb0 : constantCoeff b = 0) (m : ℕ) (hab : ∀ j ≤ m, coeff j a = coeff j b) :
    coeff m (subst a f) = coeff m (subst b f) := by
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero ha0),
    PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero hb0)]
  refine finsum_congr fun d => ?_
  by_cases hlt : m < d
  · rw [coeff_pow_eq_zero_of_lt ha0 d m hlt, coeff_pow_eq_zero_of_lt hb0 d m hlt]
  · rw [coeff_pow_congr m hab d m (le_refl m)]

private lemma series_eq_subst_exp {m : ℕ → ℕ} (hm : grammar m) :
    series m = subst (logArgument m) (PowerSeries.exp ℚ) := by
  have hlog0 : constantCoeff (logArgument m) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, logArgument, coeff_mk, partialLog, Finset.sum_range_zero,
      map_zero]
  ext n
  set L := ∑ b ∈ B_le hm n, logOneAdd (bWeight m b)
  have hL0 : constantCoeff L = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => constantCoeff_logOneAdd (bWeight m b)
  have hsubst_L : subst L (PowerSeries.exp ℚ) = partialProduct m n := by
    rw [subst_exp_sum (B_le hm n) (fun b => logOneAdd (bWeight m b))
      (fun b _ => constantCoeff_logOneAdd _)]
    rw [partialProduct_eq_prod_B_le hm n]
    refine Finset.prod_congr rfl fun b _ => ?_
    exact subst_exp_logOneAdd (bWeight m b) (bWeight_pos m b)
  rw [← coeff_partialProduct hm (le_refl n), ← hsubst_L]
  exact coeff_subst_congr_left hL0 hlog0 n (coeff_log_sum_eq hm n)

private theorem solution_proof :
    (∃! m, grammar m) ∧ ∀ m, grammar m →
      series m = subst (logArgument m) (PowerSeries.exp ℚ) ∧
      ∀ n N : ℕ, n ≤ N →
        coeff n (partialProduct m N) = coeff n (series m) ∧
        coeff n (partialLog m N) = coeff n (logArgument m) := by
  refine ⟨⟨mFun, grammar_mFun, fun m hm => grammar_unique hm grammar_mFun⟩, ?_⟩
  intro m hm
  exact ⟨series_eq_subst_exp hm, fun n N hn =>
    ⟨coeff_partialProduct hm hn, coeff_partialLog_eq hn⟩⟩

end

end OMA.S_oeis_a052870

theorem OMA.solution : type_of% @OMA.S_oeis_a052870.main :=
  OMA.S_oeis_a052870.solution_proof
