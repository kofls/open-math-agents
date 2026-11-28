import OMAStatements.S_mo_434426

/-!
Proof of MathOverflow 434426 (`mo-434426`):
Symmetrizing `(m, n)` and `(n, m)` in the double series gives
`1/(s m * (s m + s n)) + 1/(s n * (s n + s m)) = (1/s m) * (1/s n)`.
Hence `2 * ∑' m, ∑' n, term a m n = (∑' m, (m + 1) / a^(m + 1))^2 = (a / (a - 1)^2)^2`,
yielding `a^2 / (2 * (a - 1)^4)`.
-/

namespace MO434426

private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have h1 : Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by simpa using h
  have h2 : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hr1
  have h3 : Summable (fun m : ℕ => ((m : ℝ) * r ^ m + r ^ m) * r) := (h1.add h2).mul_right r
  refine h3.congr fun m => ?_
  push_cast
  ring

private lemma tsum_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) = r / (1 - r) ^ 2 := by
  set S := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)
  have hS : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := summable_nat_mul_pow hr0 hr1
  have hS_shift : S = r + ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * r ^ (m + 2) := by
    have h := hS.tsum_eq_zero_add
    simpa [S, add_assoc] using h
  have hrS : r * S = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 2) := by
    rw [← tsum_mul_left]
    congr 1; ext m; ring
  have hS2 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * r ^ (m + 2)) :=
    (summable_nat_add_iff 1).mpr hS
  have hSr : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) := by
    refine (hS.mul_left r).congr fun m => by ring
  have hsub : (1 - r) * S = r + ∑' m : ℕ, r ^ (m + 2) := by
    have h1 : S - r * S = r + ((∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * r ^ (m + 2)) -
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) := by
      rw [hrS, hS_shift]; ring
    rw [← hS2.tsum_sub hSr] at h1
    have hsimp : (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * r ^ (m + 2) -
        ((m + 1 : ℕ) : ℝ) * r ^ (m + 2)) = fun m : ℕ => r ^ (m + 2) := by
      ext m; push_cast; ring
    rw [hsimp] at h1
    linarith
  have hgeom : r + ∑' m : ℕ, r ^ (m + 2) = r / (1 - r) := by
    have hg : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hr1
    have hg1 : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
      have : (fun m : ℕ => r ^ (m + 1)) = fun m : ℕ => r * r ^ m := by ext m; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    have hg2 : (∑' m : ℕ, r ^ (m + 1)) = r + ∑' m : ℕ, r ^ (m + 2) := by
      have hsum1 : Summable (fun m : ℕ => r ^ (m + 1)) := (summable_nat_add_iff 1).mpr hg
      simpa [add_assoc] using hsum1.tsum_eq_zero_add
    linarith
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have hlin : (1 - r) * S = r / (1 - r) := by linarith
  rw [eq_div_iff (pow_ne_zero 2 h1r)]
  calc S * (1 - r) ^ 2 = ((1 - r) * S) * (1 - r) := by ring
    _ = (r / (1 - r)) * (1 - r) := by rw [hlin]
    _ = r := div_mul_cancel₀ r h1r

private lemma double_tsum_symm (s : ℕ → ℝ) (hs_pos : ∀ m, 0 < s m)
    (hinv_sum : Summable (fun m => 1 / s m)) :
    2 * (∑' m : ℕ, ∑' n : ℕ, 1 / (s m * (s m + s n))) = (∑' m : ℕ, 1 / s m) ^ 2 := by
  let c : ℕ → ℝ := fun m => 1 / s m
  have hc_nn : ∀ m, 0 ≤ c m := fun m => div_nonneg zero_le_one (hs_pos m).le
  have hprod_sum : Summable (fun p : ℕ × ℕ => c p.1 * c p.2) :=
    Summable.mul_of_nonneg hinv_sum hinv_sum hc_nn hc_nn
  let f : ℕ × ℕ → ℝ := fun p => 1 / (s p.1 * (s p.1 + s p.2))
  have hf_nn : ∀ p, 0 ≤ f p := fun p =>
    div_nonneg zero_le_one (mul_nonneg (hs_pos p.1).le (add_pos (hs_pos p.1) (hs_pos p.2)).le)
  have hf_le : ∀ p, f p ≤ c p.1 * c p.2 := by
    intro p
    dsimp only [f, c]
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (mul_pos (hs_pos p.1) (hs_pos p.2))
    nlinarith [hs_pos p.1, hs_pos p.2]
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hprod_sum
  have hf_swap_sum : Summable (fun p : ℕ × ℕ => f (p.2, p.1)) :=
    hf_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hdouble : (∑' m : ℕ, ∑' n : ℕ, f (m, n)) = ∑' p : ℕ × ℕ, f p :=
    (Summable.tsum_prod' hf_sum (fun m => hf_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))).symm
  have hswap : (∑' p : ℕ × ℕ, f (p.2, p.1)) = ∑' p : ℕ × ℕ, f p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq f
  have hpair : ∀ p : ℕ × ℕ, f p + f (p.2, p.1) = c p.1 * c p.2 := by
    intro p
    dsimp only [f, c]
    have hx : s p.1 ≠ 0 := (hs_pos p.1).ne'
    have hy : s p.2 ≠ 0 := (hs_pos p.2).ne'
    have hxy : s p.1 + s p.2 ≠ 0 := (add_pos (hs_pos p.1) (hs_pos p.2)).ne'
    have hden1 : s p.1 * (s p.1 + s p.2) ≠ 0 := mul_ne_zero hx hxy
    have hden2 : s p.2 * (s p.2 + s p.1) ≠ 0 := mul_ne_zero hy (add_pos (hs_pos p.2) (hs_pos p.1)).ne'
    rw [div_add_div _ _ hden1 hden2, one_div_mul_one_div,
      div_eq_div_iff (mul_ne_zero hden1 hden2) (mul_ne_zero hx hy)]
    ring
  have hprod_eq : (∑' p : ℕ × ℕ, c p.1 * c p.2) = (∑' m : ℕ, c m) * (∑' n : ℕ, c n) := by
    rw [Summable.tsum_prod' hprod_sum (fun m => hinv_sum.mul_left (c m))]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
  rw [hdouble, sq]
  calc 2 * (∑' p : ℕ × ℕ, f p)
      = (∑' p : ℕ × ℕ, f p) + (∑' p : ℕ × ℕ, f (p.2, p.1)) := by rw [hswap]; ring
    _ = ∑' p : ℕ × ℕ, (f p + f (p.2, p.1)) := (hf_sum.tsum_add hf_swap_sum).symm
    _ = ∑' p : ℕ × ℕ, c p.1 * c p.2 := by simp_rw [hpair]
    _ = (∑' m : ℕ, c m) * (∑' n : ℕ, c n) := hprod_eq

theorem main : ∀ a : ℝ, 1 < a →
    (∑' m : ℕ, ∑' n : ℕ, OMA.S_mo_434426.term a m n) = a ^ 2 / (2 * (a - 1) ^ 4) := by
  intro a ha
  have ha0 : 0 < a := by linarith
  have hr0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hr1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hscale_pos : ∀ m, 0 < OMA.S_mo_434426.scale a m := fun m => by
    dsimp only [OMA.S_mo_434426.scale]; positivity
  have hinv_eq : (fun m : ℕ => 1 / OMA.S_mo_434426.scale a m) =
      fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (a⁻¹) ^ (m + 1) := by
    ext m
    dsimp only [OMA.S_mo_434426.scale]
    rw [inv_pow, one_div_div, div_eq_mul_inv]
  have hinv_sum : Summable (fun m => 1 / OMA.S_mo_434426.scale a m) := by
    rw [hinv_eq]
    exact summable_nat_mul_pow hr0 hr1
  have hsym := double_tsum_symm (OMA.S_mo_434426.scale a) hscale_pos hinv_sum
  have hSc : (∑' m : ℕ, 1 / OMA.S_mo_434426.scale a m) = a / (a - 1) ^ 2 := by
    rw [hinv_eq, tsum_nat_mul_pow hr0 hr1]
    have ha_ne : a ≠ 0 := ha0.ne'
    have ha1_ne : a - 1 ≠ 0 := by linarith
    field_simp [ha_ne, ha1_ne]
  rw [hSc] at hsym
  have ha1_ne : a - 1 ≠ 0 := by linarith
  have hgoal : 2 * (∑' m : ℕ, ∑' n : ℕ, OMA.S_mo_434426.term a m n) =
      2 * (a ^ 2 / (2 * (a - 1) ^ 4)) := by
    change 2 * (∑' m : ℕ, ∑' n : ℕ, 1 / (OMA.S_mo_434426.scale a m *
      (OMA.S_mo_434426.scale a m + OMA.S_mo_434426.scale a n))) = _
    rw [hsym]
    field_simp [ha1_ne]
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hgoal

end MO434426

theorem OMA.solution : type_of% @OMA.S_mo_434426.main := MO434426.main
