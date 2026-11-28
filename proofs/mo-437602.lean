import OMAStatements.S_mo_437602

open Matrix Finset Module InnerProductSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace OMA.S_mo_437602.Proof

private lemma norm_sq_eq_sum_eigenvalues {𝕜 : Type} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x : E) :
    let hP := T.isSymmetric_adjoint_comp_self
    let b := hP.eigenvectorBasis rfl
    let μ := hP.eigenvalues rfl
    ‖T x‖ ^ 2 = ∑ j : Fin (finrank 𝕜 E), μ j * ‖b.repr x j‖ ^ 2 := by
  intro hP b μ
  have hre : ‖T x‖ ^ 2 = RCLike.re ⟪T x, T x⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hre, ← LinearMap.adjoint_inner_right]
  change RCLike.re ⟪x, (T.adjoint ∘ₗ T) x⟫_𝕜 = _
  rw [← b.repr.inner_map_map]
  rw [PiLp.inner_apply]
  have hcomp : ∀ j : Fin (finrank 𝕜 E),
      b.repr ((T.adjoint ∘ₗ T) x) j = (μ j : 𝕜) * b.repr x j := by
    intro j
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    rw [← hP (b j) x]
    change ⟪(T.adjoint ∘ₗ T) (hP.eigenvectorBasis rfl j), x⟫_𝕜 = _
    rw [hP.apply_eigenvectorBasis rfl j]
    rw [inner_smul_left]
    simp only [RCLike.conj_ofReal]
    rfl
  simp_rw [hcomp, RCLike.inner_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 : (μ j : 𝕜) * b.repr x j * (starRingEnd 𝕜) (b.repr x j) =
      (μ j : 𝕜) * ((‖b.repr x j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow]
  rw [h1, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma norm_sq_eq_sum_repr {𝕜 : Type} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (x : E) :
    ‖x‖ ^ 2 = ∑ j : Fin (finrank 𝕜 E), ‖b.repr x j‖ ^ 2 := by
  have h := b.repr.norm_map x
  rw [← h, EuclideanSpace.norm_sq_eq]

private lemma sv_le_of_factor {𝕜 : Type} [RCLike 𝕜]
    {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃] [FiniteDimensional 𝕜 E₃]
    [NormedAddCommGroup E₄] [InnerProductSpace 𝕜 E₄] [FiniteDimensional 𝕜 E₄]
    (L : E₃ →ₗ[𝕜] E₄) (A : E₂ →ₗ[𝕜] E₃) (R : E₁ →ₗ[𝕜] E₂)
    (hL : ∀ z : E₃, ‖L z‖ ≤ ‖z‖) (hR : ∀ x : E₁, ‖R x‖ ≤ ‖x‖) (i : ℕ) :
    (L ∘ₗ A ∘ₗ R).singularValues i ≤ A.singularValues i := by
  set S : E₁ →ₗ[𝕜] E₄ := L ∘ₗ A ∘ₗ R
  by_cases h0 : S.singularValues i = 0
  · rw [h0]; exact A.singularValues_nonneg i
  have hpos : 0 < S.singularValues i := (S.singularValues_pos_iff_ne_zero i).mpr h0
  have hi1 : i < finrank 𝕜 E₁ := by
    by_contra hge
    exact h0 (S.singularValues_of_finrank_le (not_lt.mp hge))
  set hPS := S.isSymmetric_adjoint_comp_self
  set bS := hPS.eigenvectorBasis rfl
  set μS := hPS.eigenvalues rfl
  let idxV : Finset (Fin (finrank 𝕜 E₁)) := Finset.univ.filter (fun j => j.val ≤ i)
  let V : Submodule 𝕜 E₁ := Submodule.span 𝕜 (bS '' (idxV : Set (Fin (finrank 𝕜 E₁))))
  have hV_low : ∀ x ∈ V, S.singularValues i * ‖x‖ ≤ ‖S x‖ := by
    intro x hx
    have hzero : ∀ j : Fin (finrank 𝕜 E₁), i < j.val → bS.repr x j = 0 := by
      intro j hj
      rw [OrthonormalBasis.repr_apply_apply]
      have hmem : x ∈ Submodule.span 𝕜 (bS '' (idxV : Set (Fin (finrank 𝕜 E₁)))) := hx
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
        (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hmem
      rintro y ⟨k, hk, rfl⟩
      have hki : k.val ≤ i := (Finset.mem_filter.mp hk).2
      have hjk : j ≠ k := fun h => by subst h; omega
      exact bS.orthonormal.2 hjk
    have hsq : S.singularValues i ^ 2 * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
      rw [norm_sq_eq_sum_eigenvalues S x, norm_sq_eq_sum_repr bS x, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hji : j.val ≤ i
      · have hle : μS ⟨i, hi1⟩ ≤ μS j :=
          hPS.eigenvalues_antitone rfl (show j ≤ ⟨i, hi1⟩ from hji)
        rw [S.sq_singularValues_of_lt rfl hi1]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · have hjgt : i < j.val := not_le.mp hji
        have hz : ((S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x).ofLp j = 0 :=
          hzero j hjgt
        have hz2 : (bS.repr x).ofLp j = 0 := hz
        simp [hz, hz2]
    have hmul : (S.singularValues i * ‖x‖) ^ 2 ≤ ‖S x‖ ^ 2 := by
      simpa [mul_pow] using hsq
    exact le_of_sq_le_sq hmul (norm_nonneg _)
  have hV_finrank : finrank 𝕜 V = i + 1 := by
    have hli : LinearIndependent 𝕜 (fun j : idxV => bS j.1) :=
      bS.toBasis.linearIndependent.comp (fun j : idxV => j.1) Subtype.val_injective
    have hspan : Submodule.span 𝕜 (Set.range (fun j : idxV => bS j.1)) = V := by
      congr 1; ext y; simp [idxV]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hcard : idxV.card = i + 1 := by
      have heq : idxV = (Finset.range (i + 1)).attach.image
          (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hi1⟩) := by
        ext j
        simp only [idxV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj
          exact ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by ext; rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext
        exact congrArg Fin.val hab
    exact hcard
  have hR_inj : Set.InjOn R V := by
    intro x hx y hy hxy
    have hsub : x - y ∈ V := V.sub_mem hx hy
    have hR0 : R (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hS0 : S (x - y) = 0 := by simp [S, hR0]
    have hle := hV_low (x - y) hsub
    rw [hS0, norm_zero] at hle
    have hnorm0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hRV_finrank : finrank 𝕜 (V.map R) = i + 1 := by
    have hker : LinearMap.ker (R.domRestrict V) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      ext
      exact hR_inj x.2 y.2 hxy
    have hrange : LinearMap.range (R.domRestrict V) = V.map R := by
      ext y; simp [Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), hV_finrank]
  have hi2 : i < finrank 𝕜 E₂ := by
    have hle := Submodule.finrank_le (V.map R)
    omega
  set hPA := A.isSymmetric_adjoint_comp_self
  set bA := hPA.eigenvectorBasis rfl
  set μA := hPA.eigenvalues rfl
  let idxW : Finset (Fin (finrank 𝕜 E₂)) := Finset.univ.filter (fun j => j.val < i)
  let W0 : Submodule 𝕜 E₂ := Submodule.span 𝕜 (bA '' (idxW : Set (Fin (finrank 𝕜 E₂))))
  let W : Submodule 𝕜 E₂ := W0ᗮ
  have hW0_finrank : finrank 𝕜 W0 = i := by
    have hli : LinearIndependent 𝕜 (fun j : idxW => bA j.1) :=
      bA.toBasis.linearIndependent.comp (fun j : idxW => j.1) Subtype.val_injective
    have hspan : Submodule.span 𝕜 (Set.range (fun j : idxW => bA j.1)) = W0 := by
      congr 1; ext y; simp [idxW]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hcard : idxW.card = i := by
      have heq : idxW = (Finset.range i).attach.image
          (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) hi2⟩) := by
        ext j
        simp only [idxW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj
          exact ⟨j.1, Finset.mem_range.mpr hj, by ext; rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact Finset.mem_range.mp hm
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext
        exact congrArg Fin.val hab
    exact hcard
  have hW_finrank : finrank 𝕜 W = finrank 𝕜 E₂ - i := by
    have hadd : finrank 𝕜 W0 + finrank 𝕜 W = finrank 𝕜 E₂ :=
      Submodule.finrank_add_finrank_orthogonal W0
    omega
  have hinf_pos : 0 < finrank 𝕜 ((V.map R ⊓ W : Submodule 𝕜 E₂)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V.map R) W
    have h2 := Submodule.finrank_le (V.map R ⊔ W)
    omega
  have hinf_ne : (V.map R ⊓ W : Submodule 𝕜 E₂) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨⟨x, hxV, rfl⟩, hyW⟩ := hy_mem
  have hA_up : ‖A (R x)‖ ≤ A.singularValues i * ‖R x‖ := by
    have hzero : ∀ j : Fin (finrank 𝕜 E₂), j.val < i → bA.repr (R x) j = 0 := by
      intro j hj
      rw [OrthonormalBasis.repr_apply_apply]
      have hbj : bA j ∈ W0 := Submodule.subset_span ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      exact (Submodule.mem_orthogonal W0 (R x)).mp hyW (bA j) hbj
    have hsq : ‖A (R x)‖ ^ 2 ≤ A.singularValues i ^ 2 * ‖R x‖ ^ 2 := by
      rw [norm_sq_eq_sum_eigenvalues A (R x), norm_sq_eq_sum_repr bA (R x), Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hji : j.val < i
      · have hz : ((A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr (R x)).ofLp j = 0 :=
          hzero j hji
        have hz2 : (bA.repr (R x)).ofLp j = 0 := hz
        simp [hz, hz2]
      · have hle : μA j ≤ μA ⟨i, hi2⟩ :=
          hPA.eigenvalues_antitone rfl (show (⟨i, hi2⟩ : Fin (finrank 𝕜 E₂)) ≤ j from not_lt.mp hji)
        rw [A.sq_singularValues_of_lt rfl hi2]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hmul : ‖A (R x)‖ ^ 2 ≤ (A.singularValues i * ‖R x‖) ^ 2 := by
      simpa [mul_pow] using hsq
    exact le_of_sq_le_sq hmul (mul_nonneg (A.singularValues_nonneg i) (norm_nonneg _))
  have hnorm_pos : 0 < ‖R x‖ := norm_pos_iff.mpr hy_ne
  have hchain : S.singularValues i * ‖R x‖ ≤ A.singularValues i * ‖R x‖ :=
    calc S.singularValues i * ‖R x‖
        ≤ S.singularValues i * ‖x‖ := mul_le_mul_of_nonneg_left (hR x) (le_of_lt hpos)
      _ ≤ ‖S x‖ := hV_low x hxV
      _ = ‖L (A (R x))‖ := rfl
      _ ≤ ‖A (R x)‖ := hL (A (R x))
      _ ≤ A.singularValues i * ‖R x‖ := hA_up
  exact le_of_mul_le_mul_right hchain hnorm_pos

private lemma toEuclideanLin_norm_le {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) 𝕜) (hM : ‖M‖ ≤ 1) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖x‖ := by
  have h := ((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm x
  have hdef : ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := Fin m) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap M‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  rw [hdef] at h
  exact le_trans h (by nlinarith [norm_nonneg x])

private lemma toEuclideanLin_mul_eq {𝕜 : Type} [RCLike 𝕜] {a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) 𝕜) (N : Matrix (Fin b) (Fin c) 𝕜) :
    (M * N).toEuclideanLin = M.toEuclideanLin ∘ₗ N.toEuclideanLin := by
  ext x i
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

private lemma part1 :
    ∀ (𝕜 : Type) [RCLike 𝕜] (a b c d : ℕ)
      (L : Matrix (Fin a) (Fin b) 𝕜) (A : Matrix (Fin b) (Fin c) 𝕜)
      (R : Matrix (Fin c) (Fin d) 𝕜), ‖L‖ ≤ 1 → ‖R‖ ≤ 1 →
      ∀ i : ℕ, sv (L * A * R) i ≤ sv A i := by
  intro 𝕜 _ a b c d L A R hL hR i
  simp only [sv]
  rw [Matrix.mul_assoc, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq]
  exact sv_le_of_factor L.toEuclideanLin A.toEuclideanLin R.toEuclideanLin
    (toEuclideanLin_norm_le L hL) (toEuclideanLin_norm_le R hR) i

private lemma opNorm_le_one_of_isometry {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) 𝕜) (hM : Mᴴ * M = 1) : ‖M‖ ≤ 1 := by
  have hsq : ‖M‖ * ‖M‖ = ‖Mᴴ * M‖ := (Matrix.l2_opNorm_conjTranspose_mul_self M).symm
  rw [hM] at hsq
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) 𝕜)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp [Matrix.toEuclideanLin_apply]
  nlinarith [norm_nonneg M]

private lemma part2 :
    ∀ (𝕜 : Type) [RCLike 𝕜] (n k : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜)
      (M₁ M₂ : Matrix (Fin n) (Fin k) 𝕜), M₁.conjTranspose * M₁ = 1 →
      M₂.conjTranspose * M₂ = 1 → ∀ (r : ℕ) (p : ℝ), 0 ≤ p →
      (∑ i ∈ Finset.range r, (sv (M₁.conjTranspose * A * M₂) i) ^ p) ≤
        ∑ i ∈ Finset.range r, (sv A i) ^ p := by
  intro 𝕜 _ n k A M₁ M₂ hM₁ hM₂ r p hp
  have h1 : ‖M₁ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry M₁ hM₁
  have h2 : ‖M₂‖ ≤ 1 := opNorm_le_one_of_isometry M₂ hM₂
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Real.rpow_le_rpow (LinearMap.singularValues_nonneg _ i) (part1 𝕜 k n n k M₁ᴴ A M₂ h1 h2 i) hp

private lemma main_proof :
    (∀ (𝕜 : Type) [RCLike 𝕜] (a b c d : ℕ)
      (L : Matrix (Fin a) (Fin b) 𝕜) (A : Matrix (Fin b) (Fin c) 𝕜)
      (R : Matrix (Fin c) (Fin d) 𝕜), ‖L‖ ≤ 1 → ‖R‖ ≤ 1 →
      ∀ i : ℕ, sv (L*A*R) i ≤ sv A i) ∧
    (∀ (𝕜 : Type) [RCLike 𝕜] (n k : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜)
      (M₁ M₂ : Matrix (Fin n) (Fin k) 𝕜), M₁.conjTranspose*M₁=1 →
      M₂.conjTranspose*M₂=1 → ∀ (r : ℕ) (p : ℝ), 0≤p →
      (∑ i ∈ Finset.range r, (sv (M₁.conjTranspose*A*M₂) i)^p) ≤
        ∑ i ∈ Finset.range r, (sv A i)^p) :=
  ⟨part1, part2⟩

end OMA.S_mo_437602.Proof

theorem OMA.solution : type_of% @OMA.S_mo_437602.main :=
  OMA.S_mo_437602.Proof.main_proof
