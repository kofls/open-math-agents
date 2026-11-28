import OMAStatements.S_mo_323473

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology

namespace OMA.S_mo_323473.Proof

private def E2 : Fin 4 → Mat 2
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 0; 0, -1]
  | 2 => !![0, 1; 1, 0]
  | 3 => !![0, 1; -1, 0]

private def sgn4 : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => -1

private lemma E2_transpose (a : Fin 4) : (E2 a)ᵀ = sgn4 a • E2 a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [E2, sgn4]

private lemma E2_orth (a : Fin 4) : (E2 a)ᵀ * E2 a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [E2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma E2_inner (a b : Fin 4) :
    (∑ x : Fin 2, ∑ y : Fin 2, E2 a x y * E2 b x y) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [E2, Fin.sum_univ_two] <;> norm_num

private def kron {a b : ℕ} (M : Mat a) (N : Mat b) : Mat (a * b) :=
  fun i j =>
    M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    N (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

private lemma kron_transpose {a b : ℕ} (M : Mat a) (N : Mat b) :
    (kron M N)ᵀ = kron Mᵀ Nᵀ := by
  ext i j
  simp [kron, Matrix.transpose_apply]

private lemma kron_smul {a b : ℕ} (c d : ℝ) (M : Mat a) (N : Mat b) :
    kron (c • M) (d • N) = (c * d) • kron M N := by
  ext i j
  simp [kron, Matrix.smul_apply]
  ring

private lemma kron_one {a b : ℕ} : kron (1 : Mat a) (1 : Mat b) = 1 := by
  ext i j
  simp only [kron, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun h => hij (finProdFinEquiv.symm.injective h)
    have hprod : ¬ ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2) := by
      intro ⟨h1, h2⟩
      exact hne (Prod.ext h1 h2)
    rw [if_neg hij]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
        fun h2 => hprod ⟨h1, h2⟩
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma kron_mul {a b : ℕ} (M₁ M₂ : Mat a) (N₁ N₂ : Mat b) :
    kron M₁ N₁ * kron M₂ N₂ = kron (M₁ * M₂) (N₁ * N₂) := by
  ext i j
  simp only [Matrix.mul_apply, kron]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_mul_sum]
  congr 1; ext x; congr 1; ext y; ring

private lemma kron_inner {a b : ℕ} (M₁ M₂ : Mat a) (N₁ N₂ : Mat b) :
    (∑ i : Fin (a * b), ∑ j : Fin (a * b), kron M₁ N₁ i j * kron M₂ N₂ i j) =
      (∑ x : Fin a, ∑ y : Fin a, M₁ x y * M₂ x y) *
      (∑ u : Fin b, ∑ v : Fin b, N₁ u v * N₂ u v) := by
  have h1 : ∀ i : Fin (a * b),
      (∑ j : Fin (a * b), kron M₁ N₁ i j * kron M₂ N₂ i j) =
        (∑ y : Fin a, M₁ (finProdFinEquiv.symm i).1 y * M₂ (finProdFinEquiv.symm i).1 y) *
        (∑ v : Fin b, N₁ (finProdFinEquiv.symm i).2 v * N₂ (finProdFinEquiv.symm i).2 v) := by
    intro i
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [kron, Equiv.symm_apply_apply]
    rw [Finset.sum_mul_sum]
    congr 1; ext y; congr 1; ext v; ring
  simp_rw [h1]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_mul_sum]

private def tensorMat : ∀ r : ℕ, (Fin r → Fin 4) → Mat (2 ^ r)
  | 0, _ => (1 : Mat 1)
  | r + 1, f => kron (tensorMat r (fun i => f i.castSucc)) (E2 (f (Fin.last r)))

private def tensorSgn (r : ℕ) (f : Fin r → Fin 4) : ℝ :=
  ∏ i : Fin r, sgn4 (f i)

private lemma tensorMat_transpose : ∀ (r : ℕ) (f : Fin r → Fin 4),
    (tensorMat r f)ᵀ = tensorSgn r f • tensorMat r f
  | 0, f => by
    simp [tensorMat, tensorSgn]
  | r + 1, f => by
    change (kron (tensorMat r (fun i => f i.castSucc)) (E2 (f (Fin.last r))))ᵀ = _
    rw [kron_transpose, tensorMat_transpose r, E2_transpose, kron_smul]
    congr 1
    simp only [tensorSgn, Fin.prod_univ_castSucc]

private lemma tensorMat_orth : ∀ (r : ℕ) (f : Fin r → Fin 4),
    (tensorMat r f)ᵀ * tensorMat r f = 1
  | 0, f => by simp [tensorMat]
  | r + 1, f => by
    change (kron (tensorMat r (fun i => f i.castSucc)) (E2 (f (Fin.last r))))ᵀ *
      kron (tensorMat r (fun i => f i.castSucc)) (E2 (f (Fin.last r))) = 1
    rw [kron_transpose, kron_mul, tensorMat_orth r, E2_orth, kron_one]

private lemma tensorMat_inner : ∀ (r : ℕ) (f g : Fin r → Fin 4),
    (∑ x : Fin (2 ^ r), ∑ y : Fin (2 ^ r), tensorMat r f x y * tensorMat r g x y) =
      if f = g then (2 ^ r : ℝ) else 0
  | 0, f, g => by
    have hfg : f = g := Subsingleton.elim f g
    simp [tensorMat, hfg]
  | r + 1, f, g => by
    change (∑ x : Fin (2 ^ r * 2), ∑ y : Fin (2 ^ r * 2),
      kron (tensorMat r (fun i => f i.castSucc)) (E2 (f (Fin.last r))) x y *
      kron (tensorMat r (fun i => g i.castSucc)) (E2 (g (Fin.last r))) x y) = _
    rw [kron_inner, tensorMat_inner r, E2_inner]
    by_cases hfg : f = g
    · subst hfg; simp [pow_succ]
    · rw [if_neg hfg]
      by_cases hlast : f (Fin.last r) = g (Fin.last r)
      · have hinit : (fun i : Fin r => f i.castSucc) ≠ (fun i : Fin r => g i.castSucc) := by
          intro h
          apply hfg
          funext i
          refine Fin.lastCases hlast (fun j => congr_fun h j) i
        simp [hinit]
      · simp [hlast]

private lemma opNorm_le_one_of_orth {k : ℕ} (M : Mat k) (hM : Mᵀ * M = 1) : ‖M‖ ≤ 1 := by
  have hsq : ‖M‖ * ‖M‖ = ‖Mᴴ * M‖ := (Matrix.l2_opNorm_conjTranspose_mul_self M).symm
  have hH : Mᴴ = Mᵀ := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hH, hM] at hsq
  have h1 : ‖(1 : Mat k)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp [Matrix.toEuclideanLin_apply]
  have hle : ‖M‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg M]
  nlinarith [norm_nonneg M]

private lemma symm_card (r : ℕ) :
    (Finset.univ.filter (fun f : Fin r → Fin 4 => tensorSgn r f = 1)).card =
      (2 ^ r + 1).choose 2 := by
  let S := Finset.univ.filter (fun f : Fin r → Fin 4 => tensorSgn r f = 1)
  let A := Finset.univ.filter (fun f : Fin r → Fin 4 => tensorSgn r f = -1)
  have hval : ∀ f : Fin r → Fin 4, tensorSgn r f = 1 ∨ tensorSgn r f = -1 := by
    intro f
    simp only [tensorSgn]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.prod_univ_castSucc]
      have h1 := ih (fun i => f i.castSucc)
      have h2 : sgn4 (f (Fin.last r)) = 1 ∨ sgn4 (f (Fin.last r)) = -1 := by
        generalize f (Fin.last r) = c
        fin_cases c <;> simp [sgn4]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hdisj : Disjoint S A := by
    rw [Finset.disjoint_filter]
    intro f _ h1 h2; linarith
  have hunion : S ∪ A = Finset.univ := by
    ext f
    simp only [S, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (hval f)
  have hcard_add : (S.card : ℝ) + (A.card : ℝ) = (4 : ℝ) ^ r := by
    have hnat : S.card + A.card = 4 ^ r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hnat
  have hsum : ∑ f : Fin r → Fin 4, tensorSgn r f = (2 : ℝ) ^ r := by
    have h1 : (∑ f : Fin r → Fin 4, ∏ i : Fin r, sgn4 (f i)) =
        ∏ _i : Fin r, ∑ c : Fin 4, sgn4 c :=
      (Fintype.prod_sum (fun (_ : Fin r) (c : Fin 4) => sgn4 c)).symm
    change (∑ f : Fin r → Fin 4, ∏ i : Fin r, sgn4 (f i)) = (2 : ℝ) ^ r
    rw [h1]
    have h2 : (∑ c : Fin 4, sgn4 c) = 2 := by
      simp [Fin.sum_univ_four, sgn4]; norm_num
    simp [h2]
  have hcard_sub : (S.card : ℝ) - (A.card : ℝ) = (2 : ℝ) ^ r := by
    rw [← hsum, ← hunion, Finset.sum_union hdisj]
    have hS : ∑ f ∈ S, tensorSgn r f = (S.card : ℝ) := by
      calc ∑ f ∈ S, tensorSgn r f = ∑ _f ∈ S, (1 : ℝ) :=
            Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.mp hf).2)
        _ = (S.card : ℝ) := by simp
    have hA : ∑ f ∈ A, tensorSgn r f = -(A.card : ℝ) := by
      calc ∑ f ∈ A, tensorSgn r f = ∑ _f ∈ A, (-1 : ℝ) :=
            Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.mp hf).2)
        _ = -(A.card : ℝ) := by simp
    linarith
  have h2S : 2 * (S.card : ℝ) = (2 : ℝ) ^ r * ((2 : ℝ) ^ r + 1) := by
    have h4 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have h2S_nat : 2 * S.card = 2 ^ r * (2 ^ r + 1) := by
    have : ((2 * S.card : ℕ) : ℝ) = ((2 ^ r * (2 ^ r + 1) : ℕ) : ℝ) := by
      push_cast; exact h2S
    exact_mod_cast this
  have hchoose : 2 * (2 ^ r + 1).choose 2 = 2 ^ r * (2 ^ r + 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (2 ^ r + 1) * 2 ^ r := by
      have : Even ((2 ^ r + 1) * 2 ^ r) := by
        cases r with
        | zero => decide
        | succ m =>
          rw [pow_succ]
          exact even_iff_two_dvd.mpr ⟨(2 ^ (m + 1) + 1) * 2 ^ m, by ring⟩
      exact even_iff_two_dvd.mp this
    have := Nat.mul_div_cancel' hdiv
    simpa [Nat.add_sub_cancel, mul_comm] using this
  have heq2 : 2 * S.card = 2 * (2 ^ r + 1).choose 2 := by rw [h2S_nat, ← hchoose]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq2

private lemma part1 :
    ∀ r n : ℕ, n ≤ (2 ^ r + 1).choose 2 → ∃ A : Fin n → Mat (2 ^ r),
      admissible A ∧ gram A = (2 ^ r : ℝ) • (1 : Mat n) := by
  intro r n hn
  let S := Finset.univ.filter (fun f : Fin r → Fin 4 => tensorSgn r f = 1)
  have hcard : n ≤ S.card := by simpa [S, symm_card r] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := S) (by simpa using hcard)
  let A : Fin n → Mat (2 ^ r) := fun i => tensorMat r (e i).1
  refine ⟨A, ?_, ?_⟩
  · intro i
    refine ⟨?_, opNorm_le_one_of_orth _ (tensorMat_orth r (e i).1)⟩
    show (tensorMat r (e i).1)ᵀ = tensorMat r (e i).1
    rw [tensorMat_transpose r (e i).1]
    have hsgn : tensorSgn r (e i).1 = 1 := (Finset.mem_filter.mp (e i).2).2
    rw [hsgn, one_smul]
  · ext i j
    simp only [gram, A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [tensorMat_inner r (e i).1 (e j).1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      simp [hij, hne]

private lemma upper_tri_card : ∀ k : ℕ,
    (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)).card = (k + 1).choose 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let U : Finset (Fin (k + 1) × Fin (k + 1)) :=
      Finset.univ.filter (fun p => p.1 ≤ p.2)
    let U1 := U.filter (fun p => p.2 ≠ Fin.last k)
    let U2 := U.filter (fun p => p.2 = Fin.last k)
    have hcard : U.card = U1.card + U2.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp [U1, U2]; tauto
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
    have hU2 : U2.card = k + 1 := by
      have heq : U2 = Finset.univ.image (fun i : Fin (k + 1) => (i, Fin.last k)) := by
        ext ⟨i, j⟩
        simp only [U2, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i', h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨Fin.le_last _, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hU1 : U1.card = (k + 1).choose 2 := by
      rw [← ih]
      symm
      refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_le_castSucc_iff.mpr hp, Fin.castSucc_ne_last _⟩
      · intro p1 _ p2 _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
      · rintro ⟨q1, q2⟩ hq
        simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨hle, hne⟩ := hq
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        have hi_ne : q1 ≠ Fin.last k := by
          intro heq
          rw [heq] at hle
          exact hne (le_antisymm (Fin.le_last _) hle)
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
        exact ⟨(i, j), by simp [Fin.castSucc_le_castSucc_iff.mp hle], rfl⟩
    have hchoose : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    change U.card = (k + 2).choose 2
    omega

private lemma part2 :
    ∀ k n : ℕ, (k + 1).choose 2 < n → ∀ A : Fin n → Mat k,
      (∀ i, (A i).IsSymm) → (gram A).det = 0 := by
  intro k n hlt A hsymm
  let U := Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)
  let L : (Fin n → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun v p => ∑ i : Fin n, v i * A i p.1.1 p.1.2
      map_add' := fun v w => by
        ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext p; simp [mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank ℝ (U → ℝ) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, upper_tri_card k, Fintype.card_fin]
    exact hlt
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_all : ∀ x y : Fin k, ∑ j : Fin n, v j * A j x y = 0 := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have hmem : (x, y) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have := congr_fun (LinearMap.mem_ker.mp hv_mem) ⟨(x, y), hmem⟩
      simpa [L] using this
    · have hmem : (y, x) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
      have h0 := congr_fun (LinearMap.mem_ker.mp hv_mem) ⟨(y, x), hmem⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      have heq : ∀ j : Fin n, A j x y = A j y x := fun j =>
        (congr_fun (congr_fun (hsymm j) x) y).symm
      simpa [heq] using h0
  have hmul : (gram A).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, gram, Pi.zero_apply]
    calc ∑ j : Fin n, (∑ x : Fin k, ∑ y : Fin k, A i x y * A j x y) * v j
        = ∑ j : Fin n, ∑ x : Fin k, ∑ y : Fin k, A i x y * (v j * A j x y) := by
          congr 1; ext j; rw [Finset.sum_mul]; congr 1; ext x; rw [Finset.sum_mul]
          congr 1; ext y; ring
      _ = ∑ x : Fin k, ∑ j : Fin n, ∑ y : Fin k, A i x y * (v j * A j x y) := Finset.sum_comm
      _ = ∑ x : Fin k, ∑ y : Fin k, ∑ j : Fin n, A i x y * (v j * A j x y) := by
          congr 1; ext x; exact Finset.sum_comm
      _ = ∑ x : Fin k, ∑ y : Fin k, A i x y * (∑ j : Fin n, v j * A j x y) := by
          congr 1; ext x; congr 1; ext y; rw [Finset.mul_sum]
      _ = 0 := by simp [hv_all]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩

private lemma part3 :
    ∀ (C : ℝ) (F : ℝ → ℝ), Tendsto F atTop atTop →
      ∃ k n : ℕ, 0 < k ∧ k ≤ n ∧ n ≤ k ^ 2 ∧
        C * (k : ℝ) / F ((n : ℝ) / k) < k ∧ ∃ A : Fin n → Mat k,
          admissible A ∧ gram A = (k : ℝ) • (1 : Mat n) := by
  intro C F hF
  have hM : ∃ M : ℝ, ∀ x ≥ M, max C 1 < F x := by
    have h := (tendsto_atTop_atTop.mp hF) (max C 1 + 1)
    rcases h with ⟨M, hM⟩
    exact ⟨M, fun x hx => lt_of_lt_of_le (by linarith) (hM x hx)⟩
  rcases hM with ⟨M, hM⟩
  have hpow : ∃ r : ℕ, 1 ≤ r ∧ M ≤ ((2 ^ r + 1 : ℕ) : ℝ) / 2 := by
    obtain ⟨r, hr⟩ := exists_nat_gt (max M 1 * 2)
    refine ⟨r + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have h2 : (r + 1 : ℕ) ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
    have h2r : ((r + 1 : ℕ) : ℝ) ≤ (2 ^ (r + 1) : ℝ) := by exact_mod_cast h2
    have hmax : M ≤ max M 1 := le_max_left _ _
    push_cast at h2r ⊢
    linarith
  rcases hpow with ⟨r, hr1, hrM⟩
  let k := 2 ^ r
  let n := (k + 1).choose 2
  have hk_pos : 0 < k := Nat.pow_pos (by decide)
  have h2n : 2 * n = k * (k + 1) := by
    have hdiv : 2 ∣ (k + 1) * k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr1
      have : Even ((2 ^ (m + 1) + 1) * 2 ^ (m + 1)) := by
        rw [pow_succ]
        exact even_iff_two_dvd.mpr ⟨(2 ^ (m + 1) + 1) * 2 ^ m, by ring⟩
      exact even_iff_two_dvd.mp this
    have := Nat.mul_div_cancel' hdiv
    simpa [n, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm] using this
  have hkn : k ≤ n := by nlinarith
  have hnk2 : n ≤ k ^ 2 := by nlinarith
  have hratio : (n : ℝ) / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have h2n_r : (2 : ℝ) * (n : ℝ) = (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h2n
    field_simp [hk_ne]
    linarith
  have hFn : max C 1 < F ((n : ℝ) / (k : ℝ)) := by
    rw [hratio]
    exact hM _ hrM
  have hFpos : 0 < F ((n : ℝ) / (k : ℝ)) := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) (le_of_lt hFn)
  have hCF : C < F ((n : ℝ) / (k : ℝ)) := lt_of_le_of_lt (le_max_left C 1) hFn
  have hineq : C * (k : ℝ) / F ((n : ℝ) / (k : ℝ)) < (k : ℝ) := by
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    rw [div_lt_iff₀ hFpos]
    nlinarith
  obtain ⟨A, hadm, hgram⟩ := part1 r n le_rfl
  exact ⟨k, n, hk_pos, hkn, hnk2, hineq, A, hadm, by simpa [k] using hgram⟩

private lemma main_proof :
    (∀ r n : ℕ, n ≤ (2^r+1).choose 2 → ∃ A : Fin n → Mat (2^r),
      admissible A ∧ gram A = (2^r : ℝ) • (1 : Mat n)) ∧
    (∀ k n : ℕ, (k+1).choose 2 < n → ∀ A : Fin n → Mat k,
      (∀ i, (A i).IsSymm) → (gram A).det = 0) ∧
    (∀ (C : ℝ) (F : ℝ → ℝ), Tendsto F atTop atTop →
      ∃ k n : ℕ, 0 < k ∧ k ≤ n ∧ n ≤ k^2 ∧
        C*(k:ℝ)/F ((n:ℝ)/k) < k ∧ ∃ A : Fin n → Mat k,
          admissible A ∧ gram A = (k:ℝ) • (1 : Mat n)) :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_323473.Proof

theorem OMA.solution : type_of% @OMA.S_mo_323473.main :=
  OMA.S_mo_323473.Proof.main_proof
