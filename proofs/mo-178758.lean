import OMAStatements.S_mo_178758

namespace OMA.Proof_mo_178758

open OMA.S_mo_178758

private lemma norm_exp_sub_exp (a b : ℝ) (h0 : 0 ≤ b - a) (h2pi : b - a ≤ 2 * Real.pi) :
    ‖Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))‖ =
      2 * Real.sin ((b - a) / 2) := by
  have hsin_nn : 0 ≤ Real.sin ((b - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))‖ ^ 2 =
      (2 * Real.sin ((b - a) / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
    have h1 : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
    have h2 : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
    have hcos_sub : Real.cos (b - a) = Real.cos b * Real.cos a + Real.sin b * Real.sin a :=
      Real.cos_sub b a
    have hdouble : Real.cos (b - a) = 1 - 2 * Real.sin ((b - a) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((b - a) / 2)
      have harg : 2 * ((b - a) / 2) = b - a := by ring
      rw [harg] at h
      linarith [Real.cos_sq_add_sin_sq ((b - a) / 2)]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma exp_add_two_pi (t : ℝ) :
    Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)),
    Complex.exp_two_pi_mul_I, mul_one]

private lemma unit_eq_exp_angle (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧ w = Complex.exp (Complex.I * (α : ℂ)) := by
  let a := Complex.arg w
  have hlt : -Real.pi < a := Complex.neg_pi_lt_arg w
  have hle : a ≤ Real.pi := Complex.arg_le_pi w
  have hexp : Complex.exp (Complex.I * (a : ℂ)) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  by_cases ha : 0 ≤ a
  · exact ⟨a, ha, by linarith [Real.pi_pos], hexp.symm⟩
  · refine ⟨a + 2 * Real.pi, by linarith, by linarith, ?_⟩
    rw [exp_add_two_pi, hexp]

private lemma distanceSum_comp_equiv {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    distanceSum (z ∘ σ) = distanceSum z := by
  unfold distanceSum
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j : Fin n, ‖z (σ j) - z i‖)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp σ (fun j => ‖z j - z i‖)

private lemma distanceSum_by_lag {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    distanceSum z =
      (∑ k ∈ Finset.Ico 1 n, ∑ i : Fin n,
        ‖z ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - z i‖) / 2 := by
  unfold distanceSum
  congr 1
  have h0 : ∑ i : Fin n, ‖z ⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ - z i‖ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext; simp [Nat.mod_eq_of_lt i.isLt]
    rw [hi, sub_self, norm_zero]
  have hadd0 : ∑ k ∈ Finset.Ico 1 n, ∑ i : Fin n, ‖z ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - z i‖ =
      ∑ k ∈ Finset.range n, ∑ i : Fin n, ‖z ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - z i‖ := by
    have hr : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp), h0, zero_add]
  rw [hadd0, Finset.sum_comm (s := Finset.range n) (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine Finset.sum_nbij (fun k => (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have h1 : (i.val + k₁) % n = if i.val + k₁ < n then i.val + k₁ else i.val + k₁ - n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + k₂) % n = if i.val + k₂ < n then i.val + k₂ else i.val + k₂ - n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  · intro j _
    let k := (j.val + n - i.val) % n
    refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hn)), ?_⟩
    ext
    dsimp only [k]
    have hle : i.val ≤ j.val + n := by omega
    have hmod : (i.val + (j.val + n - i.val) % n) % n = j.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hle,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact hmod
  · intro _ _; rfl

theorem solved : ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
    distanceSum z ≤ distanceSum (regular n) := by
  intro n hn z hz
  choose α hα0 hα2pi hα_eq using fun i => unit_eq_exp_angle (z i) (hz i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort α
  let θ : Fin n → ℝ := α ∘ σ
  have hθ_mono : Monotone θ := Tuple.monotone_sort α
  have hθ0 : ∀ i : Fin n, 0 ≤ θ i := fun i => hα0 (σ i)
  have hθ2pi : ∀ i : Fin n, θ i < 2 * Real.pi := fun i => hα2pi (σ i)
  have hzσ : ∀ i : Fin n, (z ∘ σ) i = Complex.exp (Complex.I * (θ i : ℂ)) :=
    fun i => hα_eq (σ i)
  rw [← distanceSum_comp_equiv z σ, distanceSum_by_lag hn (z ∘ σ),
    distanceSum_by_lag hn (regular n)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  let Δ : Fin n → ℝ := fun i =>
    if h : i.val + k < n then θ ⟨i.val + k, h⟩ - θ i
    else θ ⟨i.val + k - n, by omega⟩ + 2 * Real.pi - θ i
  have hΔ_bounds : ∀ i : Fin n, 0 ≤ Δ i ∧ Δ i ≤ 2 * Real.pi := by
    intro i
    dsimp only [Δ]
    split_ifs with h
    · have hle : θ i ≤ θ ⟨i.val + k, h⟩ := hθ_mono (by simp [Fin.le_def])
      have h1 := hθ0 i; have h2 := hθ2pi ⟨i.val + k, h⟩
      exact ⟨by linarith, by linarith⟩
    · have hle : θ ⟨i.val + k - n, by omega⟩ ≤ θ i := hθ_mono (by simp [Fin.le_def]; omega)
      have h1 := hθ0 ⟨i.val + k - n, by omega⟩; have h2 := hθ2pi i
      exact ⟨by linarith, by linarith⟩
  have hΔ_norm : ∀ i : Fin n,
      ‖(z ∘ σ) ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - (z ∘ σ) i‖ = 2 * Real.sin (Δ i / 2) := by
    intro i
    rw [hzσ, hzσ]
    dsimp only [Δ]
    split_ifs with h
    · have hidx : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + k, h⟩ := by
        ext; exact Nat.mod_eq_of_lt h
      rw [hidx]
      have hb := hΔ_bounds i
      dsimp only [Δ] at hb
      rw [dif_pos h] at hb
      exact norm_exp_sub_exp (θ i) (θ ⟨i.val + k, h⟩) hb.1 hb.2
    · have hidx : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + k - n, by omega⟩ := by
        ext
        dsimp only
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hidx, ← exp_add_two_pi (θ ⟨i.val + k - n, by omega⟩)]
      have hb := hΔ_bounds i
      dsimp only [Δ] at hb
      rw [dif_neg h] at hb
      exact norm_exp_sub_exp (θ i) (θ ⟨i.val + k - n, by omega⟩ + 2 * Real.pi) hb.1 hb.2
  have hΔ_sum : ∑ i : Fin n, Δ i = 2 * Real.pi * (k : ℝ) := by
    have hsplit : ∑ i : Fin n, Δ i =
        (∑ i : Fin n, θ ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩) - (∑ i : Fin n, θ i) +
        ∑ i : Fin n, if i.val + k < n then (0 : ℝ) else 2 * Real.pi := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Δ]
      split_ifs with h
      · have hidx : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + k, h⟩ := by
          ext; exact Nat.mod_eq_of_lt h
        rw [hidx]; ring
      · have hidx : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + k - n, by omega⟩ := by
          ext; dsimp only; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; ring
    have hperm : ∑ i : Fin n, θ ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ = ∑ i : Fin n, θ i := by
      refine Finset.sum_nbij (fun i : Fin n => (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i₁ _ i₂ _ heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have h1 : (i₁.val + k) % n = if i₁.val + k < n then i₁.val + k else i₁.val + k - n := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (i₂.val + k) % n = if i₂.val + k < n then i₂.val + k else i₂.val + k - n := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval
        ext; split_ifs at hval <;> omega
      · intro j _
        refine ⟨⟨(j.val + n - k) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only
        have hle : k ≤ j.val + n := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hcount : (∑ i : Fin n, if i.val + k < n then (0 : ℝ) else 2 * Real.pi) =
        2 * Real.pi * (k : ℝ) := by
      rw [show (∑ i : Fin n, if i.val + k < n then (0 : ℝ) else 2 * Real.pi) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val + k < n), (2 * Real.pi) by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> rfl]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin n => ¬ i.val + k < n)).card = k := by
        conv_rhs => rw [← Finset.card_range k]
        have hk1 := hk.1; have hk2 := hk.2
        refine Finset.card_bij (fun i _ => i.val + k - n) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hi_lt := i.isLt
          have hi_ge : n ≤ i.val + k := Nat.le_of_not_lt hi.2
          simp only [Finset.mem_range]; omega
        · intro i₁ h₁ i₂ h₂ heq
          rw [Finset.mem_filter] at h₁ h₂
          have h1_lt := i₁.isLt; have h2_lt := i₂.isLt
          have h1_ge : n ≤ i₁.val + k := Nat.le_of_not_lt h₁.2
          have h2_ge : n ≤ i₂.val + k := Nat.le_of_not_lt h₂.2
          ext; omega
        · intro r hr
          simp only [Finset.mem_range] at hr
          refine ⟨⟨n - k + r, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · dsimp only; omega
      rw [hcard, mul_comm]
    rw [hsplit, hperm, sub_self, zero_add, hcount]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hjensen : ∑ i : Fin n, Real.sin (Δ i / 2) ≤ (n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    have h := strictConcaveOn_sin_Icc.concaveOn.le_map_sum
      (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ => (1 : ℝ) / (n : ℝ))
      (p := fun i => Δ i / 2)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hn_pos.ne'])
      (fun i _ => by have hb := hΔ_bounds i; exact ⟨by linarith, by linarith⟩)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    have havg : (1 / (n : ℝ)) * ∑ i : Fin n, Δ i / 2 = Real.pi * (k : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_div, hΔ_sum]
      field_simp [hn_pos.ne']
    rw [havg] at h
    have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
    have hlhs : (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.sin (Δ i / 2)) =
        ∑ i : Fin n, Real.sin (Δ i / 2) := by field_simp [hn_pos.ne']
    linarith
  have hreg : ∀ i : Fin n,
      ‖regular n ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - regular n i‖ =
        2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    intro i
    unfold regular
    by_cases h : i.val + k < n
    · have hmod : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n).val = i.val + k := Nat.mod_eq_of_lt h
      rw [hmod]
      have hdiff : (2 * Real.pi * ((i.val + k : ℕ) : ℝ) / (n : ℝ)) -
          (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) = 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
        push_cast; ring
      have h0 : 0 ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by positivity
      have h2pi : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hn_pos]
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2.le
        nlinarith [Real.pi_pos]
      rw [norm_exp_sub_exp _ _ (by linarith) (by linarith), hdiff]
      congr 2; ring
    · have hmod : (⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n).val = i.val + k - n := by
        dsimp only
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, ← exp_add_two_pi (2 * Real.pi * ((i.val + k - n : ℕ) : ℝ) / (n : ℝ))]
      have hcast : ((i.val + k - n : ℕ) : ℝ) = (i.val : ℝ) + (k : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hdiff : (2 * Real.pi * ((i.val + k - n : ℕ) : ℝ) / (n : ℝ) + 2 * Real.pi) -
          (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) = 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
        rw [hcast]; field_simp [hn_pos.ne']; ring
      have h0 : 0 ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by positivity
      have h2pi : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hn_pos]
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2.le
        nlinarith [Real.pi_pos]
      rw [norm_exp_sub_exp _ _ (by linarith) (by linarith), hdiff]
      congr 2; ring
  calc ∑ i : Fin n, ‖(z ∘ σ) ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - (z ∘ σ) i‖
      = 2 * ∑ i : Fin n, Real.sin (Δ i / 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => hΔ_norm i
    _ ≤ 2 * ((n : ℝ) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by linarith
    _ = ∑ i : Fin n, ‖regular n ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ - regular n i‖ := by
          rw [Finset.sum_congr rfl fun i _ => hreg i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring

end OMA.Proof_mo_178758

theorem OMA.solution : type_of% @OMA.S_mo_178758.main :=
  OMA.Proof_mo_178758.solved
