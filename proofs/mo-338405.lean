import OMAStatements.S_mo_338405

open Matrix OMA.S_mo_338405

namespace OMA.S_mo_338405.Proof

private lemma base_L_repr (L : ℕ) (hL : 0 < L) :
    ∀ (d m : ℕ), m < L ^ d → ∑ j : Fin d, ((m / L ^ j.1) % L) * L ^ j.1 = m := by
  intro d
  induction d with
  | zero =>
    intro m hm
    simp at hm ⊢
    omega
  | succ d ih =>
    intro m hm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : m / L < L ^ d := by
      rw [Nat.div_lt_iff_lt_mul hL]
      simpa [pow_succ] using hm
    have htail : ∑ j : Fin d, ((m / L ^ (j.1 + 1)) % L) * L ^ (j.1 + 1) =
        (∑ j : Fin d, (((m / L) / L ^ j.1) % L) * L ^ j.1) * L := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [htail, ih (m / L) hdiv_lt]
    have hmod := Nat.div_add_mod m L
    linarith

private lemma part1 (p d L : ℕ) [Fact p.Prime] (hd : 0 < d) (hL : 0 < L)
    (hpL : p ≤ L ^ d) (M : Mat d (ZMod p)) :
    ∃ e : Mat d (Fin L), (M + offset e).det = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  let w : Fin d → ZMod p := fun j => (L : ZMod p) ^ j.1
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congr_fun h0 ⟨0, hd⟩
    simp [w] at h
  let r : Fin d → ZMod p := fun i => -((M *ᵥ w) i)
  let e : Mat d (Fin L) := Matrix.of fun i j => ⟨((r i).val / L ^ j.1) % L, Nat.mod_lt _ hL⟩
  refine ⟨e, ?_⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw_ne, ?_⟩
  ext i
  rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply]
  have hoff : (offset e *ᵥ w) i = r i := by
    simp only [Matrix.mulVec, dotProduct, offset, e, Matrix.of_apply, w]
    have hcast : (∑ j : Fin d, ((((r i).val / L ^ j.1) % L : ℕ) : ZMod p) * (L : ZMod p) ^ j.1) =
        ((∑ j : Fin d, (((r i).val / L ^ j.1) % L) * L ^ j.1 : ℕ) : ZMod p) := by
      push_cast
      rfl
    rw [hcast, base_L_repr L hL d (r i).val (lt_of_lt_of_le (ZMod.val_lt (r i)) hpL),
      ZMod.natCast_zmod_val]
  rw [hoff]
  simp [r]

private lemma part2_L1 (p d : ℕ) [Fact p.Prime] :
    ∃ M : Mat d (ZMod p), ∀ e : Mat d (Fin 1), (M + offset e).det ≠ 0 := by
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  refine ⟨1, fun e => ?_⟩
  have he0 : offset (p := p) e = 0 := by
    ext i j
    have hval : (e i j).val = 0 := by omega
    simp [offset, hval]
  rw [he0, add_zero, Matrix.det_one]
  exact one_ne_zero

private lemma part2_gt (p d L : ℕ) [Fact p.Prime] (hd : 0 < d) (hL : 0 < L)
    (hp : d.factorial * L ^ d < p) :
    ∃ M : Mat d (ZMod p), ∀ e : Mat d (Fin L), (M + offset e).det ≠ 0 := by
  by_cases hL1 : L = 1
  · subst hL1
    exact part2_L1 p d
  have hL2 : 2 ≤ L := by omega
  have hp_gt2 : 2 < p := by
    have h1 : 1 ≤ d.factorial := Nat.factorial_pos d
    have h2 : 2 ≤ L ^ d := by
      calc 2 ≤ L := hL2
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ d := Nat.pow_le_pow_right hL hd
    have h3 : 2 ≤ d.factorial * L ^ d := by nlinarith
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let k : ℕ := L / 2
  let M : Mat d (ZMod p) := Matrix.of fun i j =>
    (2 : ZMod p)⁻¹ * (if i = j then 1 else 0) - (k : ZMod p)
  refine ⟨M, fun e => ?_⟩
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + 2 * ((e i j).val : ℤ) - 2 * (k : ℤ)
  have hA_mod2 : A.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, A, Matrix.of_apply, Matrix.one_apply]
    push_cast
    have h2z : (2 : ZMod 2) = 0 := by decide
    split_ifs <;> simp [h2z]
  have hdet_ne_zero : A.det ≠ 0 := by
    intro h0
    have h1 : ((A.det : ℤ) : ZMod 2) = 1 := by
      change (Int.castRingHom (ZMod 2)) A.det = 1
      rw [RingHom.map_det (Int.castRingHom (ZMod 2)) A]
      change (A.map (Int.castRingHom (ZMod 2))).det = 1
      rw [hA_mod2, Matrix.det_one]
    rw [h0, Int.cast_zero] at h1
    exact zero_ne_one h1
  have hA_entry : ∀ i j : Fin d, |A i j| ≤ (L : ℤ) := by
    intro i j
    simp only [A, Matrix.of_apply]
    have he_lt : (e i j).val < L := (e i j).isLt
    have hk1 : 2 * k ≤ L := Nat.mul_div_le L 2
    have hk2 : L ≤ 2 * k + 1 := by omega
    split_ifs <;> rw [abs_le] <;> constructor <;> omega
  have hdet_bound : |A.det| ≤ (d.factorial : ℤ) * (L : ℤ) ^ d := by
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin d), (L : ℤ) ^ d := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign_prod : |Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| =
              ∏ i : Fin d, |A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, Finset.abs_prod]
          rw [hsign_prod]
          calc ∏ i : Fin d, |A (σ i) i|
              ≤ ∏ _i : Fin d, (L : ℤ) :=
                Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hA_entry (σ i) i)
            _ = (L : ℤ) ^ d := by simp
      _ = (d.factorial : ℤ) * (L : ℤ) ^ d := by
          simp [Fintype.card_perm]
  have hdet_lt_p : |A.det| < (p : ℤ) := by
    have hp_int : (d.factorial : ℤ) * (L : ℤ) ^ d < (p : ℤ) := by exact_mod_cast hp
    exact lt_of_le_of_lt hdet_bound hp_int
  have hnot_dvd : ¬ ((p : ℤ) ∣ A.det) := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hdet_ne_zero hq
    have hq_ge : 1 ≤ |q| := Int.one_le_abs hq_ne
    have habs : |A.det| = (p : ℤ) * |q| := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by positivity
    nlinarith
  have hdet_modp_ne : ((A.det : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hnot_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mp h0)
  have hA_modp : A.map (Int.castRingHom (ZMod p)) = (2 : ZMod p) • (M + offset e) := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, A, Matrix.smul_apply, Matrix.add_apply,
      M, offset, Matrix.of_apply, smul_eq_mul]
    push_cast
    split_ifs
    · rw [mul_one, mul_add, mul_sub, mul_inv_cancel₀ h2_ne]; ring
    · rw [mul_zero, zero_sub]; ring
  have hdet_eq : ((A.det : ℤ) : ZMod p) = (2 : ZMod p) ^ d * (M + offset e).det := by
    change (Int.castRingHom (ZMod p)) A.det = (2 : ZMod p) ^ d * (M + offset e).det
    rw [RingHom.map_det (Int.castRingHom (ZMod p)) A]
    change (A.map (Int.castRingHom (ZMod p))).det = _
    rw [hA_modp, Matrix.det_smul, Fintype.card_fin]
  intro hzero
  rw [hzero, mul_zero] at hdet_eq
  exact hdet_modp_ne hdet_eq

private lemma solve :
    ∀ (p d L : ℕ) [Fact p.Prime], 0 < d → 0 < L →
      ((p ≤ L ^ d → ∀ M : Mat d (ZMod p), ∃ e : Mat d (Fin L), (M + offset e).det = 0) ∧
       (L = 1 ∨ d.factorial * L ^ d < p → ∃ M : Mat d (ZMod p),
         ∀ e : Mat d (Fin L), (M + offset e).det ≠ 0)) := by
  intro p d L _ hd hL
  refine ⟨fun hpL M => part1 p d L hd hL hpL M, fun h => ?_⟩
  rcases h with rfl | hp
  · exact part2_L1 p d
  · exact part2_gt p d L hd hL hp

end OMA.S_mo_338405.Proof

theorem OMA.solution : type_of% @OMA.S_mo_338405.main :=
  OMA.S_mo_338405.Proof.solve
