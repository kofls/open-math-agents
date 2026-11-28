import OMAStatements.S_mo_364129

/-!
Proof of MathOverflow 364129 (`mo-364129`):
For any `r ∈ Γ ≤ (ZMod N)ˣ`, reindexing `j = r * i` rewrites the sum as
`∑ j : ZMod N, (v (r⁻¹ * j) - v j : ℂ) * ζ ^ (j * n).val`.
Since `∑ j, (v (r⁻¹ * j) - v j) = 0`, the `n = 0` Fourier mode vanishes automatically,
so the hypothesis states that every discrete Fourier coefficient of
`w j = (v (r⁻¹ * j) - v j : ℂ)` is zero. By discrete Fourier inversion (orthogonality of
primitive `N`-th roots of unity), `w = 0`, i.e., `v (r * i) = v i` for all `i`.
-/

namespace MO364129

private lemma pow_val_mul_eq {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b : ZMod N) : ζ ^ a.val * ζ ^ b.val = ζ ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : (a.val + b.val) % N + N * ((a.val + b.val) / N) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) N
  conv_lhs => rw [← hmod]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private lemma sum_zmod_pow_eq {N : ℕ} [NeZero N] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a : ZMod N) : (∑ n : ZMod N, ζ ^ (a * n).val) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [if_neg ha]
    have hmul : ζ ^ a.val * (∑ n : ZMod N, ζ ^ (a * n).val) = ∑ n : ZMod N, ζ ^ (a * n).val := by
      rw [Finset.mul_sum]
      have hterm : ∀ n : ZMod N, ζ ^ a.val * ζ ^ (a * n).val = ζ ^ (a * (n + 1)).val := by
        intro n
        rw [pow_val_mul_eq hζ]
        congr 2
        ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
    have hne1 : ζ ^ a.val ≠ 1 := by
      intro h1
      have hdvd : N ∣ a.val := hζ.dvd_of_pow_eq_one a.val h1
      have hlt : a.val < N := ZMod.val_lt a
      have hv0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact ha ((ZMod.val_eq_zero a).mp hv0)
    have hzero : (ζ ^ a.val - 1) * (∑ n : ZMod N, ζ ^ (a * n).val) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

theorem main : ∀ (N : ℕ) [NeZero N] (ζ : ℂ), IsPrimitiveRoot ζ N →
    ∀ (Γ : Subgroup (ZMod N)ˣ) (v : ZMod N → ℚ), v 0 = 0 →
    ((∀ n : ZMod N, n ≠ 0 → ∀ r ∈ Γ,
      ∑ i : ZMod N, (v i : ℂ) * (ζ ^ ((r : ZMod N) * i * n).val - ζ ^ (i * n).val) = 0) ↔
    ∀ r ∈ Γ, ∀ i : ZMod N, v ((r : ZMod N) * i) = v i) := by
  intro N _ ζ hζ Γ v _
  constructor
  · intro hsum r hr
    let w : ZMod N → ℂ := fun j => (v ((r⁻¹ : (ZMod N)ˣ) * j) : ℂ) - (v j : ℂ)
    have hsum_eq : ∀ n : ZMod N,
        (∑ j : ZMod N, w j * ζ ^ (j * n).val) =
          ∑ i : ZMod N, (v i : ℂ) * (ζ ^ ((r : ZMod N) * i * n).val - ζ ^ (i * n).val) := by
      intro n
      have h1 : (∑ j : ZMod N, (v ((r⁻¹ : (ZMod N)ˣ) * j) : ℂ) * ζ ^ (j * n).val) =
          ∑ i : ZMod N, (v i : ℂ) * ζ ^ ((r : ZMod N) * i * n).val := by
        refine (Fintype.sum_equiv (Units.mulLeft r) _ _ fun i => ?_).symm
        change (v i : ℂ) * ζ ^ ((r : ZMod N) * i * n).val =
          (v (((r⁻¹ : (ZMod N)ˣ) : ZMod N) * ((r : ZMod N) * i)) : ℂ) *
            ζ ^ (((r : ZMod N) * i) * n).val
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      simp only [w, sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [h1]
    have hfourier : ∀ n : ZMod N, ∑ j : ZMod N, w j * ζ ^ (j * n).val = 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp only [mul_zero, ZMod.val_zero, pow_zero, mul_one, w, Finset.sum_sub_distrib]
        have hperm : (∑ j : ZMod N, (v ((r⁻¹ : (ZMod N)ˣ) * j) : ℂ)) =
            ∑ i : ZMod N, (v i : ℂ) :=
          Fintype.sum_equiv (Units.mulLeft r⁻¹) _ _ (fun _ => rfl)
        rw [hperm, sub_self]
      · rw [hsum_eq n]
        exact hsum n hn r hr
    have hw0 : ∀ k : ZMod N, w k = 0 := by
      intro k
      have hinv : (∑ n : ZMod N, (∑ j : ZMod N, w j * ζ ^ (j * n).val) * ζ ^ ((-k) * n).val) = 0 := by
        simp_rw [hfourier, zero_mul, Finset.sum_const_zero]
      have hswap : (∑ n : ZMod N, (∑ j : ZMod N, w j * ζ ^ (j * n).val) * ζ ^ ((-k) * n).val) =
          ∑ j : ZMod N, w j * ∑ n : ZMod N, ζ ^ ((j - k) * n).val := by
        calc ∑ n : ZMod N, (∑ j : ZMod N, w j * ζ ^ (j * n).val) * ζ ^ ((-k) * n).val
            = ∑ n : ZMod N, ∑ j : ZMod N, w j * (ζ ^ (j * n).val * ζ ^ ((-k) * n).val) := by
                congr 1; ext n; rw [Finset.sum_mul]; congr 1; ext j; ring
          _ = ∑ j : ZMod N, ∑ n : ZMod N, w j * (ζ ^ (j * n).val * ζ ^ ((-k) * n).val) :=
                Finset.sum_comm
          _ = ∑ j : ZMod N, w j * ∑ n : ZMod N, ζ ^ ((j - k) * n).val := by
                congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext n
                rw [pow_val_mul_eq hζ]
                congr 3
                ring
      rw [hswap] at hinv
      simp_rw [sum_zmod_pow_eq hζ] at hinv
      have hsingle : (∑ j : ZMod N, w j * (if j - k = 0 then (N : ℂ) else 0)) = w k * (N : ℂ) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          rw [if_neg (sub_ne_zero.mpr hjk), mul_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hsingle] at hinv
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      exact (mul_eq_zero.mp hinv).resolve_right hN
    intro i
    have hwk := hw0 ((r : ZMod N) * i)
    have hinv_r : ((r⁻¹ : (ZMod N)ˣ) : ZMod N) * ((r : ZMod N) * i) = i := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    simp only [w, hinv_r, sub_eq_zero] at hwk
    exact_mod_cast hwk.symm
  · intro hinv n _ r hr
    have h1 : (∑ i : ZMod N, (v i : ℂ) * ζ ^ ((r : ZMod N) * i * n).val) =
        ∑ j : ZMod N, (v j : ℂ) * ζ ^ (j * n).val := by
      refine Fintype.sum_equiv (Units.mulLeft r) _ _ fun i => ?_
      change (v i : ℂ) * ζ ^ ((r : ZMod N) * i * n).val =
        (v ((r : ZMod N) * i) : ℂ) * ζ ^ ((r : ZMod N) * i * n).val
      rw [hinv r hr i]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1, sub_self]

end MO364129

theorem OMA.solution : type_of% @OMA.S_mo_364129.main := MO364129.main
