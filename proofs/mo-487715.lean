import OMAStatements.S_mo_487715

namespace OMA.S_mo_487715.Proof

open Polynomial Finset

private lemma clause1 (d : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ d)) :
    ∀ i < 2 ^ d, IsPrimitiveRoot (frequency ζ i) (2 * 2 ^ d) := by
  intro i _
  have hcop : Nat.Coprime (2 * i + 1) (2 * 2 ^ d) := by
    have h2 : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
    rw [h2]
    exact Nat.Coprime.pow_right (d + 1) (Nat.coprime_two_right.mpr (by simp))
  exact hζ.pow_of_coprime (2 * i + 1) hcop

private lemma freq_pow_n (d : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ d)) (i : ℕ) :
    (frequency ζ i) ^ (2 ^ d) = -1 := by
  have hζn : ζ ^ (2 ^ d) = -1 := by
    have hsq : (ζ ^ (2 ^ d)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hζ.pow_eq_one]
    have hne : ζ ^ (2 ^ d) ≠ 1 := by
      intro h1
      have hdvd := hζ.dvd_of_pow_eq_one (2 ^ d) h1
      have hpos : 0 < 2 ^ d := by positivity
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne
    · exact hm1
  unfold frequency
  rw [← pow_mul, mul_comm (2 * i + 1) (2 ^ d), pow_mul, hζn]
  simp [pow_add, pow_mul]

private lemma clause2 (d : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ d)) :
    ∀ z : ℂ, z ^ (2 ^ d) = -1 ↔ ∃ i < 2 ^ d, frequency ζ i = z := by
  intro z
  constructor
  · intro hz
    have h2n : z ^ (2 * 2 ^ d) = 1 := by
      rw [mul_comm, pow_mul, hz]; norm_num
    have hpos : 0 < 2 * 2 ^ d := by positivity
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one h2n
    have hζn : ζ ^ (2 ^ d) = -1 := by
      have := freq_pow_n d ζ hζ 0
      simpa [frequency] using this
    have hk_odd : k % 2 = 1 := by
      have hzk : (-1 : ℂ) ^ k = -1 := by
        calc (-1 : ℂ) ^ k = (ζ ^ (2 ^ d)) ^ k := by rw [hζn]
          _ = (ζ ^ k) ^ (2 ^ d) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = z ^ (2 ^ d) := by rw [hk_eq]
          _ = -1 := hz
      by_contra hne
      have heven : k % 2 = 0 := by omega
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero heven
      rcases h2k with ⟨m, rfl⟩
      rw [pow_mul] at hzk
      norm_num at hzk
    refine ⟨k / 2, by omega, ?_⟩
    unfold frequency
    have hk_repr : 2 * (k / 2) + 1 = k := by omega
    rw [hk_repr, hk_eq]
  · rintro ⟨i, _, rfl⟩
    exact freq_pow_n d ζ hζ i

private lemma sum_freq_ortho (d : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ d))
    (k l : ℕ) (hk : k < 2 ^ d) (hl : l < 2 ^ d) :
    ∑ j ∈ range (2 ^ d), (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l) =
      if k = l then ((2 ^ d : ℕ) : ℂ) else 0 := by
  set n := 2 ^ d
  have hnorm1 : ∀ j : ℕ, ‖frequency ζ j‖ = 1 := fun j =>
    (clause1 d ζ hζ 0 (by positivity)).norm'_eq_one (by positivity) |> fun _ => by
      have hpow : (frequency ζ j) ^ (2 * n) = 1 := by
        unfold frequency
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (by positivity)
  have hmul_conj : ∀ (z : ℂ), ‖z‖ = 1 → z * starRingEnd ℂ z = 1 := by
    intro z hz
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hterm : ∀ j : ℕ, (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ k) = 1 := by
      intro j
      rw [map_pow, ← mul_pow, hmul_conj _ (hnorm1 j), one_pow]
    simp_rw [hterm]
    simp
  · rw [if_neg hkl]
    have hsum_zero : ∀ a : ℕ, 0 < a → a < n →
        ∑ j ∈ range n, (frequency ζ j) ^ a = 0 := by
      intro a ha0 han
      have hterm : ∀ j : ℕ, (frequency ζ j) ^ a = ζ ^ a * (ζ ^ (2 * a)) ^ j := by
        intro j
        unfold frequency
        rw [← pow_mul, ← pow_mul]
        have heq : (2 * j + 1) * a = a + 2 * a * j := by ring
        rw [heq, pow_add]
      simp_rw [hterm, ← Finset.mul_sum]
      have hr_ne : ζ ^ (2 * a) ≠ 1 := by
        intro h1
        have hdvd := hζ.dvd_of_pow_eq_one (2 * a) h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hr_pow : (ζ ^ (2 * a)) ^ n = 1 := by
        rw [← pow_mul]
        have : 2 * a * n = (2 * n) * a := by ring
        rw [this, pow_mul, hζ.pow_eq_one, one_pow]
      have hgeom := mul_geom_sum (ζ ^ (2 * a)) n
      rw [hr_pow, sub_self] at hgeom
      have hs0 : ∑ j ∈ range n, (ζ ^ (2 * a)) ^ j = 0 :=
        (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr_ne)
      rw [hs0, mul_zero]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hconj_eq : ∀ j : ℕ,
          (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l) =
            starRingEnd ℂ ((frequency ζ j) ^ (l - k)) := by
        intro j
        have hl_eq : l = k + (l - k) := by omega
        conv_lhs => rw [hl_eq]
        rw [pow_add, map_mul, ← mul_assoc, map_pow, ← mul_pow, hmul_conj _ (hnorm1 j),
          one_pow, one_mul]
      simp_rw [hconj_eq, ← map_sum]
      rw [hsum_zero (l - k) (by omega) (by omega), map_zero]
    · have hpos_eq : ∀ j : ℕ,
          (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l) =
            (frequency ζ j) ^ (k - l) := by
        intro j
        have hk_eq : k = (k - l) + l := by omega
        conv_lhs => rw [hk_eq]
        rw [pow_add, mul_assoc, map_pow, ← mul_pow, hmul_conj _ (hnorm1 j), one_pow, mul_one]
      simp_rw [hpos_eq]
      exact hsum_zero (k - l) (by omega) (by omega)

private lemma parseval_single (d : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ d))
    (f : ℤ[X]) :
    ((2 ^ d : ℕ) : ℝ) * coefficientNormSq (2 ^ d) (representative (2 ^ d) f) =
      ∑ j ∈ range (2 ^ d), ‖aeval (frequency ζ j) f‖ ^ 2 := by
  set n := 2 ^ d
  set g := representative n f
  have hn_pos : 0 < n := by positivity
  have hmon : (X ^ n + 1 : ℤ[X]).Monic := by
    have := Polynomial.monic_X_pow_add_C (1 : ℤ) hn_pos.ne'
    simpa only [map_one] using this
  have hdeg_mod : g.degree < (X ^ n + 1 : ℤ[X]).degree :=
    Polynomial.degree_modByMonic_lt f hmon
  have hdeg_xn : (X ^ n + 1 : ℤ[X]).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow n
    · rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact_mod_cast hn_pos
  have hcoeff_zero : ∀ k, n ≤ k → g.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_degree_lt
    rw [hdeg_xn] at hdeg_mod
    exact lt_of_lt_of_le hdeg_mod (by exact_mod_cast hk)
  have haeval_eq : ∀ j : ℕ, aeval (frequency ζ j) f = aeval (frequency ζ j) g := by
    intro j
    have hdiv := Polynomial.modByMonic_add_div f (X ^ n + 1 : ℤ[X])
    have hq := congrArg (aeval (frequency ζ j)) hdiv
    have hfn : (frequency ζ j) ^ n = -1 := freq_pow_n d ζ hζ j
    simp only [map_add, map_mul, map_pow, aeval_X, map_one, hfn, neg_add_cancel,
      zero_mul, add_zero] at hq
    exact hq.symm
  have haeval_g : ∀ j : ℕ, aeval (frequency ζ j) g =
      ∑ k ∈ range n, (g.coeff k : ℂ) * (frequency ζ j) ^ k := by
    intro j
    rw [Polynomial.aeval_eq_sum_range' (n := n)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Algebra.smul_def]
    · by_cases hg0 : g = 0
      · rw [hg0]; simp; positivity
      · rw [Polynomial.degree_eq_natDegree hg0, hdeg_xn] at hdeg_mod
        exact_mod_cast hdeg_mod
  have hC : ((n : ℂ) * ∑ k ∈ range n, ((‖(g.coeff k : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j ∈ range n, ((‖aeval (frequency ζ j) f‖ ^ 2 : ℝ) : ℂ) := by
    have hrhs : ∑ j ∈ range n, ((‖aeval (frequency ζ j) f‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ range n, ∑ l ∈ range n,
          (g.coeff k : ℂ) * starRingEnd ℂ (g.coeff l : ℂ) *
            ∑ j ∈ range n, (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l) := by
      have h1 : ∀ j ∈ range n, ((‖aeval (frequency ζ j) f‖ ^ 2 : ℝ) : ℂ) =
          ∑ k ∈ range n, ∑ l ∈ range n,
            (g.coeff k : ℂ) * starRingEnd ℂ (g.coeff l : ℂ) *
              ((frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l)) := by
        intro j _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, haeval_eq j, haeval_g j, map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
    rw [hrhs]
    have hdiag : ∑ k ∈ range n, ∑ l ∈ range n,
          (g.coeff k : ℂ) * starRingEnd ℂ (g.coeff l : ℂ) *
            ∑ j ∈ range n, (frequency ζ j) ^ k * starRingEnd ℂ ((frequency ζ j) ^ l) =
        ∑ k ∈ range n, (g.coeff k : ℂ) * starRingEnd ℂ (g.coeff k : ℂ) * (n : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single k]
      · rw [sum_freq_ortho d ζ hζ k k (mem_range.mp hk) (mem_range.mp hk), if_pos rfl]
      · intro l hl hlk
        rw [sum_freq_ortho d ζ hζ k l (mem_range.mp hk) (mem_range.mp hl), if_neg (Ne.symm hlk),
          mul_zero]
      · intro hk'; exact absurd hk hk'
    rw [hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  have hre := congrArg Complex.re hC
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.ofReal_re] at hre
  simpa [coefficientNormSq, n, g] using hre

private lemma main_proof : ∀ d : ℕ, let n := 2^d
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (2*n) →
      (∀ i < n, IsPrimitiveRoot (frequency ζ i) (2*n)) ∧
      (∀ z : ℂ, z^n = -1 ↔ ∃ i < n, frequency ζ i = z) ∧
      ∀ m : ℕ, ∀ s : Fin m → ℤ[X], ∀ c : ℤ[X],
        (n:ℝ) * ∑ i, coefficientNormSq n (representative n (c*s i)) =
          ∑ j ∈ Finset.range n, ‖aeval (frequency ζ j) c‖^2 *
            ∑ i, ‖aeval (frequency ζ j) (s i)‖^2 := by
  intro d n ζ hζ
  refine ⟨clause1 d ζ hζ, clause2 d ζ hζ, fun m s c => ?_⟩
  rw [Finset.mul_sum]
  have h1 : ∑ i : Fin m, (n : ℝ) * coefficientNormSq n (representative n (c * s i)) =
      ∑ i : Fin m, ∑ j ∈ range n, ‖aeval (frequency ζ j) (c * s i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [n] using parseval_single d ζ hζ (c * s i)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, norm_mul, mul_pow]

end OMA.S_mo_487715.Proof

theorem OMA.solution : type_of% @OMA.S_mo_487715.main :=
  OMA.S_mo_487715.Proof.main_proof
