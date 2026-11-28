import OMAStatements.S_mo_304281

open Matrix Polynomial OMA.S_mo_304281

namespace OMA.S_mo_304281.Proof

private lemma eval_charpoly_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    M.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det := by
  rw [Matrix.charpoly, Matrix.charmatrix, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]

private lemma exists_eigvec_of_charpoly_root {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : M.charpoly.IsRoot z) : ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  have hdet0 : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
    rw [← eval_charpoly_eq_det, hz]
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
  exact hker.symm

private lemma charpoly_root_of_eigvec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (v : Fin n → ℂ) (hv : v ≠ 0) (heig : M *ᵥ v = z • v) : M.charpoly.IsRoot z := by
  rw [Polynomial.IsRoot.def, eval_charpoly_eq_det]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]

private lemma energy_identity {n k : ℕ} (A : Sq n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hAB : A * Aᵀ + B * Bᵀ = 1) (v : Fin n → ℂ) :
    (∑ i : Fin n, ‖((Aᵀ.map Complex.ofReal) *ᵥ v) i‖ ^ 2) +
    (∑ j : Fin k, ‖((Bᵀ.map Complex.ofReal) *ᵥ v) j‖ ^ 2) =
      ∑ i : Fin n, ‖v i‖ ^ 2 := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let BC : Matrix (Fin n) (Fin k) ℂ := B.map Complex.ofReal
  have hAC_conj : ACᴴ = Aᵀ.map Complex.ofReal := by
    ext i j; simp [AC, Matrix.conjTranspose_apply]
  have hBC_conj : BCᴴ = Bᵀ.map Complex.ofReal := by
    ext i j; simp [BC, Matrix.conjTranspose_apply]
  have hAB_C : AC * ACᴴ + BC * BCᴴ = 1 := by
    rw [hAC_conj, hBC_conj]
    ext i j
    have hij := congrFun (congrFun hAB i) j
    have hC := congrArg Complex.ofReal hij
    by_cases h : i = j <;>
      simpa [h, AC, BC, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
        Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hC
  have hsum_norm : ∀ {m : ℕ} (w : Fin m → ℂ),
      ((∑ i : Fin m, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro m w
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hC : ((∑ i : Fin n, ‖((Aᵀ.map Complex.ofReal) *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) +
      ((∑ j : Fin k, ‖((Bᵀ.map Complex.ofReal) *ᵥ v) j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsum_norm, hsum_norm, hsum_norm, ← hAC_conj, ← hBC_conj]
    have h1 : star (ACᴴ *ᵥ v) ⬝ᵥ (ACᴴ *ᵥ v) = star v ⬝ᵥ ((AC * ACᴴ) *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    have h2 : star (BCᴴ *ᵥ v) ⬝ᵥ (BCᴴ *ᵥ v) = star v ⬝ᵥ ((BC * BCᴴ) *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, hAB_C, Matrix.one_mulVec]
  exact_mod_cast hC

private lemma norm_root_le_one {n k : ℕ} (A : Sq n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hAB : A * Aᵀ + B * Bᵀ = 1) (z : ℂ) (hz : (A.map Complex.ofReal).charpoly.IsRoot z) :
    ‖z‖ ≤ 1 := by
  have hzT : (Aᵀ.map Complex.ofReal).charpoly.IsRoot z := by
    have htr : (Aᵀ.map Complex.ofReal) = (A.map Complex.ofReal)ᵀ := by ext i j; simp
    rw [htr, Matrix.charpoly_transpose]
    exact hz
  obtain ⟨v, hv, heig⟩ := exists_eigvec_of_charpoly_root (Aᵀ.map Complex.ofReal) z hzT
  have hen := energy_identity A B hAB v
  rw [heig] at hen
  have h1 : ∑ i : Fin n, ‖(z • v) i‖ ^ 2 = ‖z‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, norm_mul, mul_pow]
  rw [h1] at hen
  have hv_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hterm : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    have hle := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hB_nn : 0 ≤ ∑ j : Fin k, ‖((Bᵀ.map Complex.ofReal) *ᵥ v) j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg z]

private lemma rank_tests_eq_iff_ker_bot {n k : ℕ} (A : Sq n) (B : Matrix (Fin n) (Fin k) ℝ) :
    (tests A B).rank = n ↔ ∀ x : Fin n → ℝ, (tests A B) *ᵥ x = 0 → x = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (tests A B).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [Matrix.rank]
  constructor
  · intro hrk x hx
    have hker0 : Module.finrank ℝ (LinearMap.ker (tests A B).mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker (tests A B).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : x ∈ LinearMap.ker (tests A B).mulVecLin := by
      rw [LinearMap.mem_ker]; exact hx
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro hinj
    have hbot : LinearMap.ker (tests A B).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact hinj x hx
    rw [hbot, finrank_bot, add_zero] at hrn
    exact hrn

private lemma pow_map_ofReal {n : ℕ} (M : Sq n) (m : ℕ) :
    (M ^ m).map Complex.ofReal = (M.map Complex.ofReal) ^ m := by
  induction m with
  | zero => ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma solve (n k : ℕ) (A : Sq n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hAB : A * Aᵀ + B * Bᵀ = 1) :
    (∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → ‖z‖ ≤ 1) ∧
    (stable A ↔ (tests A B).rank = n) := by
  refine ⟨norm_root_le_one A B hAB, ?_⟩
  rw [rank_tests_eq_iff_ker_bot]
  let AC : Matrix (Fin n) (Fin n) ℂ := Aᵀ.map Complex.ofReal
  let BC : Matrix (Fin k) (Fin n) ℂ := Bᵀ.map Complex.ofReal
  have htests_iff : ∀ x : Fin n → ℝ, (tests A B) *ᵥ x = 0 ↔
      ∀ j : Fin n, Bᵀ *ᵥ ((Aᵀ ^ j.val) *ᵥ x) = 0 := by
    intro x
    constructor
    · intro hx j
      rw [Matrix.mulVec_mulVec]
      ext r
      have h := congr_fun hx (j, r)
      simpa [tests, Matrix.mulVec, dotProduct] using h
    · intro hx
      ext ⟨j, r⟩
      have h := congr_fun (hx j) r
      rw [Matrix.mulVec_mulVec] at h
      simpa [tests, Matrix.mulVec, dotProduct] using h
  constructor
  · intro hstab x hx
    by_contra hx0
    have hne_n : 0 < n := by
      by_contra hn0
      have hn : n = 0 := by omega
      subst hn
      exact hx0 (Subsingleton.elim x 0)
    let K : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {v | ∀ j : Fin n, BC *ᵥ ((AC ^ j.val) *ᵥ v) = 0}
        zero_mem' := fun j => by simp
        add_mem' := fun {u v} hu hv j => by
          rw [Matrix.mulVec_add, Matrix.mulVec_add, hu j, hv j, add_zero]
        smul_mem' := fun c {v} hv j => by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hv j, smul_zero] }
    have hK_inv : ∀ v ∈ K, AC *ᵥ v ∈ K := by
      intro v hv j
      have hpow : (AC ^ j.val) *ᵥ (AC *ᵥ v) = (AC ^ (j.val + 1)) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, ← pow_succ]
      rw [hpow]
      by_cases hlt : j.val + 1 < n
      · exact hv ⟨j.val + 1, hlt⟩
      · have heq : j.val + 1 = n := by omega
        rw [heq]
        have hch := Matrix.aeval_self_charpoly AC
        have hmon : AC.charpoly.Monic := Matrix.charpoly_monic AC
        have hdeg : AC.charpoly.natDegree = n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hAn : AC ^ n = -∑ r ∈ Finset.range n, (AC.charpoly.coeff r) • (AC ^ r) := by
          have hexp : AC.charpoly = X ^ n + ∑ r ∈ Finset.range n, C (AC.charpoly.coeff r) * X ^ r := by
            conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' AC.charpoly (by omega : AC.charpoly.natDegree < n + 1), Finset.sum_range_succ]
            rw [show AC.charpoly.coeff n = 1 by
                  have hlc := hmon.leadingCoeff
                  rwa [Polynomial.leadingCoeff, hdeg] at hlc,
              map_one, one_mul, add_comm]
          have h0 : aeval AC (X ^ n + ∑ r ∈ Finset.range n, C (AC.charpoly.coeff r) * X ^ r) = 0 := by
            rw [← hexp]; exact hch
          simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [hAn, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_eq_zero]
        have hsum_mv : (∑ r ∈ Finset.range n, (AC.charpoly.coeff r) • (AC ^ r)) *ᵥ v =
            ∑ r ∈ Finset.range n, (AC.charpoly.coeff r) • ((AC ^ r) *ᵥ v) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hsum_mv]
        have hlin : BC *ᵥ (∑ r ∈ Finset.range n, (AC.charpoly.coeff r) • ((AC ^ r) *ᵥ v)) =
            ∑ r ∈ Finset.range n, (AC.charpoly.coeff r) • (BC *ᵥ ((AC ^ r) *ᵥ v)) := by
          rw [← Matrix.mulVecLin_apply, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, Matrix.mulVecLin_apply]
        rw [hlin]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [hv ⟨r, Finset.mem_range.mp hr⟩, smul_zero]
    have hxC_mem : (fun i => (x i : ℂ)) ∈ K := by
      intro j
      have hreal := (htests_iff x).mp hx j
      ext r
      have hr := congr_fun hreal r
      have hcast := congrArg Complex.ofReal hr
      simp only [Pi.zero_apply, Complex.ofReal_zero] at hcast
      rw [Pi.zero_apply, ← hcast]
      simp only [AC, BC, ← pow_map_ofReal, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
        Complex.ofReal_mul, Matrix.map_apply]
    have hxC_ne : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx0
      ext i
      exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)
    haveI : Nontrivial K := ⟨⟨⟨fun i => (x i : ℂ), hxC_mem⟩, 0, fun h => hxC_ne (congrArg Subtype.val h)⟩⟩
    let T : Module.End ℂ K :=
      { toFun := fun v => ⟨AC *ᵥ v.1, hK_inv v.1 v.2⟩
        map_add' := fun u v => Subtype.ext (Matrix.mulVec_add AC u.1 v.1)
        map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul AC c v.1) }
    obtain ⟨z, hz_eig⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := hz_eig.exists_hasEigenvector
    have hv_eq : AC *ᵥ v.1 = z • v.1 := by
      have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_mem)
      exact h
    have hv1_ne : v.1 ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    have hBv : BC *ᵥ v.1 = 0 := by
      have h0 := v.2 ⟨0, hne_n⟩
      simpa using h0
    have hen := energy_identity A B hAB v.1
    change (∑ i : Fin n, ‖(AC *ᵥ v.1) i‖ ^ 2) + (∑ j : Fin k, ‖(BC *ᵥ v.1) j‖ ^ 2) =
      ∑ i : Fin n, ‖v.1 i‖ ^ 2 at hen
    rw [hv_eq, hBv] at hen
    simp only [Pi.zero_apply, norm_zero, sq, zero_mul, Finset.sum_const_zero, add_zero] at hen
    have h1 : ∑ i : Fin n, ‖(z • v.1) i‖ * ‖(z • v.1) i‖ =
        (‖z‖ * ‖z‖) * ∑ i : Fin n, ‖v.1 i‖ * ‖v.1 i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, norm_mul]; ring
    rw [h1] at hen
    have hv_pos : 0 < ∑ i : Fin n, ‖v.1 i‖ * ‖v.1 i‖ := by
      have hex : ∃ i, v.1 i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv1_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hterm : 0 < ‖v.1 i‖ * ‖v.1 i‖ := mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hi)
      have hle := Finset.single_le_sum (f := fun j => ‖v.1 j‖ * ‖v.1 j‖)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      linarith
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ * ‖z‖ = 1 := by nlinarith
      nlinarith [norm_nonneg z]
    have hz_root : (A.map Complex.ofReal).charpoly.IsRoot z := by
      have htr : AC = (A.map Complex.ofReal)ᵀ := by ext i j; simp [AC]
      rw [← Matrix.charpoly_transpose, ← htr]
      exact charpoly_root_of_eigvec AC z v.1 hv1_ne hv_eq
    have hlt := hstab z hz_root
    linarith
  · intro hinj z hz
    have hle := norm_root_le_one A B hAB z hz
    refine lt_of_le_of_ne hle fun heq => ?_
    have hzT : AC.charpoly.IsRoot z := by
      have htr : AC = (A.map Complex.ofReal)ᵀ := by ext i j; simp [AC]
      rw [htr, Matrix.charpoly_transpose]
      exact hz
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigvec_of_charpoly_root AC z hzT
    have hen := energy_identity A B hAB v
    change (∑ i : Fin n, ‖(AC *ᵥ v) i‖ ^ 2) + (∑ j : Fin k, ‖(BC *ᵥ v) j‖ ^ 2) =
      ∑ i : Fin n, ‖v i‖ ^ 2 at hen
    rw [hv_eig] at hen
    have h1 : ∑ i : Fin n, ‖(z • v) i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, norm_mul, heq]
    rw [h1] at hen
    have hB_sum0 : ∑ j : Fin k, ‖(BC *ᵥ v) j‖ ^ 2 = 0 := by linarith
    have hBv0 : BC *ᵥ v = 0 := by
      ext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hB_sum0 j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hpow_eig : ∀ m : ℕ, (AC ^ m) *ᵥ v = (z ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul, ← pow_succ]
    have hBC_all : ∀ j : Fin n, BC *ᵥ ((AC ^ j.val) *ᵥ v) = 0 := by
      intro j
      rw [hpow_eig j.val, Matrix.mulVec_smul, hBv0, smul_zero]
    let xr : Fin n → ℝ := fun i => (v i).re
    let xi : Fin n → ℝ := fun i => (v i).im
    have hxr0 : (tests A B) *ᵥ xr = 0 := by
      rw [htests_iff]
      intro j
      ext r
      have h := congrArg Complex.re (congr_fun (hBC_all j) r)
      simp only [AC, BC, ← pow_map_ofReal, Matrix.mulVec, dotProduct, Pi.zero_apply,
        Complex.zero_re, Complex.re_sum, Matrix.map_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h
      simpa [xr, Matrix.mulVec, dotProduct] using h
    have hxi0 : (tests A B) *ᵥ xi = 0 := by
      rw [htests_iff]
      intro j
      ext r
      have h := congrArg Complex.im (congr_fun (hBC_all j) r)
      simp only [AC, BC, ← pow_map_ofReal, Matrix.mulVec, dotProduct, Pi.zero_apply,
        Complex.zero_im, Complex.im_sum, Matrix.map_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at h
      simpa [xi, Matrix.mulVec, dotProduct] using h
    have hxr_z := hinj xr hxr0
    have hxi_z := hinj xi hxi0
    apply hv_ne
    ext i
    exact Complex.ext (congr_fun hxr_z i) (congr_fun hxi_z i)

end OMA.S_mo_304281.Proof

theorem OMA.solution : type_of% @OMA.S_mo_304281.main :=
  OMA.S_mo_304281.Proof.solve
