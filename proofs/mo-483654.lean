import OMAStatements.S_mo_483654

/-!
Proof of MathOverflow 483654 (`mo-483654`):
For a nonnegative `n × n` real matrix `A`, let `r i = ∑ j, A i j`, `c j = ∑ i, A i j`,
`S = ∑ i, ∑ j, A i j`, and `T = ∑ i, ∑ j, A i j * r i * c j = 1ᵀ (Aᵀ A Aᵀ) 1`.
If `S > 0`, set `x = S / n > 0`. For each `(i, j)` with `A i j > 0`:
  `a = A i j * r i * c j / x^2`, `b = A i j * x / r i`, `c = A i j * x / c j`
satisfy `a * b * c = (A i j)^3`, so pure polynomial AM-GM `(a + b + c)^3 ≥ 27 a b c` yields
  `3 * A i j ≤ a + b + c`.
Summing over all `(i, j)` gives `3 * S ≤ T / x^2 + n * x + n * x = T * n^2 / S^2 + 2 * S`,
whence `S^3 ≤ n^2 * T`.
-/

namespace MO483654

open scoped BigOperators Matrix

private lemma amgm_three_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)))
      (mul_nonneg hc (sq_nonneg _))
  have h2 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
      (1 / 2 : ℝ) * ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    ring
  have hdiff : 0 ≤ (a + b + c) ^ 3 - 27 * (a * b * c) := by
    rw [hid]
    have h2pos : (0 : ℝ) ≤ 2 := by
      rw [← one_add_one_eq_two]
      exact add_nonneg zero_le_one zero_le_one
    have h3pos : (0 : ℝ) ≤ 3 := by
      have : (2 : ℝ) + 1 = 3 := by ring
      rw [← this]
      exact add_nonneg h2pos zero_le_one
    exact add_nonneg (mul_nonneg (div_nonneg zero_le_one h2pos) h2) (mul_nonneg h3pos h1)
  exact sub_nonneg.mp hdiff

private lemma three_mul_le_add_add {u a b c : ℝ} (_hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcube : u ^ 3 = a * b * c) : 3 * u ≤ a + b + c := by
  have hamgm : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := amgm_three_cube ha hb hc
  have hpow : (3 * u) ^ 3 ≤ (a + b + c) ^ 3 := by
    calc (3 * u) ^ 3 = 27 * u ^ 3 := by ring
      _ = 27 * (a * b * c) := by rw [hcube]
      _ ≤ (a + b + c) ^ 3 := hamgm
  by_contra hlt
  have hgt : a + b + c < 3 * u := not_le.mp hlt
  have hpos1 : 0 < 3 * u - (a + b + c) := sub_pos.mpr hgt
  have habc_nn : 0 ≤ a + b + c := add_nonneg (add_nonneg ha hb) hc
  have h3u_pos : 0 < 3 * u := lt_of_le_of_lt habc_nn hgt
  have hpos2 : 0 < (3 * u) ^ 2 + 3 * u * (a + b + c) + (a + b + c) ^ 2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h3u_pos) (mul_nonneg h3u_pos.le habc_nn))
      (sq_nonneg _)
  have hdiff : (3 * u) ^ 3 - (a + b + c) ^ 3 =
      (3 * u - (a + b + c)) * ((3 * u) ^ 2 + 3 * u * (a + b + c) + (a + b + c) ^ 2) := by ring
  have hstrict : (a + b + c) ^ 3 < (3 * u) ^ 3 := sub_pos.mp (hdiff ▸ mul_pos hpos1 hpos2)
  exact not_lt_of_ge hpow hstrict

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) →
    ((1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ 1)) ^ 3 ≤
      (n : ℝ) ^ 2 * ((1 : Fin n → ℝ) ⬝ᵥ ((Aᵀ * A * Aᵀ) *ᵥ 1)) := by
  intro n A hA
  let r : Fin n → ℝ := fun i => ∑ j : Fin n, A i j
  let c : Fin n → ℝ := fun j => ∑ i : Fin n, A i j
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j
  let T : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j * r i * c j
  have hLHS : (1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ 1) = S := by
    simp [dotProduct, Matrix.mulVec, S]
  have hRHS : (1 : Fin n → ℝ) ⬝ᵥ ((Aᵀ * A * Aᵀ) *ᵥ 1) = T := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Pi.one_apply,
      one_mul, mul_one, T, r, c]
    calc ∑ x : Fin n, ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, A k x * A k j) * A i j
        = ∑ x : Fin n, ∑ j : Fin n, ∑ i : Fin n, (∑ k : Fin n, A k x * A k j) * A i j := by
            congr 1; ext x; exact Finset.sum_comm
      _ = ∑ x : Fin n, ∑ j : Fin n, (∑ k : Fin n, A k x * A k j) * (∑ i : Fin n, A i j) := by
            congr 1; ext x; congr 1; ext j; rw [← Finset.mul_sum]
      _ = ∑ x : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A k x * A k j) * (∑ i : Fin n, A i j) := by
            congr 1; ext x; congr 1; ext j; rw [Finset.sum_mul]
      _ = ∑ x : Fin n, ∑ k : Fin n, ∑ j : Fin n, (A k x * A k j) * (∑ i : Fin n, A i j) := by
            congr 1; ext x; exact Finset.sum_comm
      _ = ∑ k : Fin n, ∑ x : Fin n, ∑ j : Fin n, (A k x * A k j) * (∑ i : Fin n, A i j) :=
            Finset.sum_comm
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ x : Fin n, A k x * (A k j * (∑ i : Fin n, A i j)) := by
            congr 1; ext k; rw [Finset.sum_comm]
            congr 1; ext j; congr 1; ext x; ring
      _ = ∑ k : Fin n, ∑ j : Fin n, (∑ x : Fin n, A k x) * (A k j * (∑ i : Fin n, A i j)) := by
            congr 1; ext k; congr 1; ext j; rw [← Finset.sum_mul]
      _ = ∑ k : Fin n, ∑ j : Fin n, A k j * (∑ x : Fin n, A k x) * (∑ i : Fin n, A i j) := by
            congr 1; ext k; congr 1; ext j; ring
  rw [hLHS, hRHS]
  have hr_nn : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg (fun j _ => hA i j)
  have hc_nn : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hA i j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun i _ => hr_nn i)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hA i j) (hr_nn i)) (hc_nn j)))
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]; simp [mul_nonneg (sq_nonneg (n : ℝ)) hT_nn]
  · have hn_pos_nat : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0
      simp [S] at hS_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    let x : ℝ := S / (n : ℝ)
    have hx_pos : 0 < x := div_pos hS_pos hn_pos
    have hpt : ∀ i j : Fin n,
        3 * A i j ≤ A i j * r i * c j / x ^ 2 +
          (if r i = 0 then 0 else A i j * x / r i) +
          (if c j = 0 then 0 else A i j * x / c j) := by
      intro i j
      rcases eq_or_lt_of_le (hA i j) with h0 | hpos
      · rw [← h0]; simp
      · have hri_pos : 0 < r i := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun k _ => hA i k) (Finset.mem_univ j))
        have hcj_pos : 0 < c j := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun k _ => hA k j) (Finset.mem_univ i))
        rw [if_neg hri_pos.ne', if_neg hcj_pos.ne']
        apply three_mul_le_add_add (hA i j)
        · exact div_nonneg (mul_nonneg (mul_nonneg (hA i j) (hr_nn i)) (hc_nn j)) (sq_nonneg x)
        · exact div_nonneg (mul_nonneg (hA i j) hx_pos.le) (hr_nn i)
        · exact div_nonneg (mul_nonneg (hA i j) hx_pos.le) (hc_nn j)
        · have hxne : x ≠ 0 := hx_pos.ne'
          have hrne : r i ≠ 0 := hri_pos.ne'
          have hcne : c j ≠ 0 := hcj_pos.ne'
          have hden : x ^ 2 * r i * c j ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hxne) hrne) hcne
          rw [div_mul_div_comm, div_mul_div_comm]
          rw [eq_div_iff hden]
          ring
    have hsum_le :
        ∑ i : Fin n, ∑ j : Fin n, (3 * A i j) ≤
          ∑ i : Fin n, ∑ j : Fin n, (A i j * r i * c j / x ^ 2 +
            (if r i = 0 then 0 else A i j * x / r i) +
            (if c j = 0 then 0 else A i j * x / c j)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
    have hsum_lhs : (∑ i : Fin n, ∑ j : Fin n, (3 * A i j)) = 3 * S := by
      simp_rw [← Finset.mul_sum]; rfl
    have hsum_1 : (∑ i : Fin n, ∑ j : Fin n, A i j * r i * c j / x ^ 2) = T / x ^ 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; rfl
    have hsum_2 : (∑ i : Fin n, ∑ j : Fin n, if r i = 0 then 0 else A i j * x / r i) ≤ S := by
      have hrow : ∀ i : Fin n, (∑ j : Fin n, if r i = 0 then 0 else A i j * x / r i) ≤ x := by
        intro i
        by_cases hri : r i = 0
        · simp [hri, hx_pos.le]
        · simp only [if_neg hri, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
          change r i * x / r i ≤ x
          rw [mul_div_cancel_left₀ x hri]
      calc (∑ i : Fin n, ∑ j : Fin n, if r i = 0 then 0 else A i j * x / r i)
          ≤ ∑ _i : Fin n, x := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (n : ℝ) * x := by simp
        _ = S := by dsimp only [x]; exact mul_div_cancel₀ S hn_pos.ne'
    have hsum_3 : (∑ i : Fin n, ∑ j : Fin n, if c j = 0 then 0 else A i j * x / c j) ≤ S := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin n, (∑ i : Fin n, if c j = 0 then 0 else A i j * x / c j) ≤ x := by
        intro j
        by_cases hcj : c j = 0
        · simp [hcj, hx_pos.le]
        · simp only [if_neg hcj, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
          change c j * x / c j ≤ x
          rw [mul_div_cancel_left₀ x hcj]
      calc (∑ j : Fin n, ∑ i : Fin n, if c j = 0 then 0 else A i j * x / c j)
          ≤ ∑ _j : Fin n, x := Finset.sum_le_sum (fun j _ => hcol j)
        _ = (n : ℝ) * x := by simp
        _ = S := by dsimp only [x]; exact mul_div_cancel₀ S hn_pos.ne'
    have hsum_rhs :
        (∑ i : Fin n, ∑ j : Fin n, (A i j * r i * c j / x ^ 2 +
          (if r i = 0 then 0 else A i j * x / r i) +
          (if c j = 0 then 0 else A i j * x / c j))) =
        (∑ i : Fin n, ∑ j : Fin n, A i j * r i * c j / x ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if r i = 0 then 0 else A i j * x / r i) +
        (∑ i : Fin n, ∑ j : Fin n, if c j = 0 then 0 else A i j * x / c j) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsum_lhs, hsum_rhs, hsum_1] at hsum_le
    have h3S_le : 3 * S ≤ T / x ^ 2 + S + S :=
      le_trans hsum_le (add_le_add (add_le_add (le_refl (T / x ^ 2)) hsum_2) hsum_3)
    have hS_le : S ≤ T / x ^ 2 := by
      have hsub : 3 * S - (S + S) ≤ (T / x ^ 2 + S + S) - (S + S) := sub_le_sub_right h3S_le _
      have h1 : 3 * S - (S + S) = S := by ring
      have h2 : T / x ^ 2 + S + S - (S + S) = T / x ^ 2 := by ring
      rwa [h1, h2] at hsub
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hmul : S * x ^ 2 ≤ T := (le_div_iff₀ hx2_pos).mp hS_le
    have hcalc : S ^ 3 = (n : ℝ) ^ 2 * (S * x ^ 2) := by
      dsimp only [x]
      rw [div_pow, mul_div_assoc', ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn_pos.ne')]
      ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hmul (sq_nonneg (n : ℝ))

end MO483654

theorem OMA.solution : type_of% @OMA.S_mo_483654.main := MO483654.main
