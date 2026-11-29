import OMAStatements.S_oeis_a179873

namespace OMA.S_oeis_a179873

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

/-!
Proof of Jaroslav Krizek's conjecture for OEIS A179873:
the sequence `a n = S2 (h n) / S1 (h n)` is nondecreasing and every term is odd.

Key identities for every `h ≥ 2`:
1. `2 * S1 h = h * Nat.totient h` (pairing `k` with `h - k`).
2. `6 * (S2 h : ℤ) = 2 * h^2 * φ(h) + h * ∏_{p ∈ h.primeFactors} (1 - p)`
   via Möbius inversion on `∑_{k=1}^h k^2 [gcd(k,h) = 1]`.
3. Writing `rad h = ∏_{p ∈ h.primeFactors} p`, we have
   `φ(h) * rad h = h * ∏_{p ∈ h.primeFactors} (p - 1)`.
4. Consequently, if `S1 h ∣ S2 h` with quotient `q = S2 h / S1 h`, then
   `3 * q * h = 2 * h^2 + (-1)^(h.primeFactors.card) * rad h`.
   Hence `h ∣ rad h`, so `rad h = h` (i.e. `h` is squarefree), and cancelling `h` gives
   `3 * (q : ℤ) = 2 * (h : ℤ) + (-1)^(h.primeFactors.card)`.
5. Therefore `3 * q = 2 * h ± 1`, so `q` is always odd, and for any `2 ≤ h₁ < h₂` in `H`,
   `3 * q₁ ≤ 2 * h₁ + 1 ≤ 2 * h₂ - 1 ≤ 3 * q₂`, hence `q₁ ≤ q₂`.
6. Every prime `p ≡ 2 (mod 3)` lies in `H`, and there are infinitely many such primes
   (via `3 * N! - 1`), so `H` is infinite and `h n = Nat.nth (· ∈ H) (n - 1)` is strictly
   increasing with `h n ∈ H`.
-/

private lemma S1_one : S1 1 = 1 := by
  decide

private lemma S2_one : S2 1 = 1 := by
  decide

private lemma one_mem_H : (1 : ℕ) ∈ H := by
  exact ⟨le_rfl, by rw [S1_one, S2_one]⟩

private lemma two_mul_S1 (h : ℕ) (hh : 2 ≤ h) : 2 * S1 h = h * Nat.totient h := by
  unfold S1
  set s := (Finset.Icc 1 h).filter (fun k => Nat.gcd k h = 1)
  have hmem_iff : ∀ k, k ∈ s ↔ k < h ∧ Nat.gcd k h = 1 := by
    intro k
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkh⟩, hgcd⟩
      have hne : k ≠ h := by
        intro heq
        subst heq
        rw [Nat.gcd_self] at hgcd
        omega
      exact ⟨by omega, hgcd⟩
    · rintro ⟨hklt, hgcd⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        rw [Nat.gcd_zero_left] at hgcd
        omega
      exact ⟨⟨hk1, by omega⟩, hgcd⟩
  have hcard : s.card = Nat.totient h := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext k
    rw [hmem_iff, Finset.mem_filter, Finset.mem_range, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  have hinv : ∀ k ∈ s, h - k ∈ s := by
    intro k hk
    rw [hmem_iff] at hk ⊢
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      rw [Nat.gcd_zero_left] at hk
      omega
    refine ⟨by omega, ?_⟩
    have hcop : Nat.Coprime (h - k) h := by
      rw [Nat.coprime_comm]
      have hsub : Nat.Coprime h (h - k) ↔ Nat.Coprime h k :=
        Nat.coprime_self_sub_right (by omega : k ≤ h)
      exact hsub.mpr (Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr hk.2))
    exact Nat.coprime_iff_gcd_eq_one.mp hcop
  have hsum_eq : ∑ k ∈ s, (h - k) = ∑ k ∈ s, k := by
    refine Finset.sum_bij (fun k _ => h - k) hinv ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (hmem_iff k₁).mp hk₁
      have h2 := (hmem_iff k₂).mp hk₂
      omega
    · intro k hk
      refine ⟨h - k, hinv k hk, ?_⟩
      have h1 := (hmem_iff k).mp hk
      omega
    · intro _ _
      rfl
  calc 2 * ∑ k ∈ s, k
      = (∑ k ∈ s, k) + (∑ k ∈ s, (h - k)) := by rw [two_mul, hsum_eq]
    _ = ∑ k ∈ s, (k + (h - k)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ _k ∈ s, h := Finset.sum_congr rfl fun k hk => by
          have h1 := (hmem_iff k).mp hk
          omega
    _ = h * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = h * Nat.totient h := by rw [hcard]

private lemma six_mul_sum_sq (m : ℕ) :
    6 * (∑ j ∈ Finset.Icc 1 m, (j : ℤ) ^ 2) =
      2 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma sum_moebius_mul_id (h : ℕ) (hh : 1 ≤ h) :
    ∑ d ∈ h.divisors, (μ d : ℤ) * (d : ℤ) =
      ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) := by
  -- Define multiplicative function f(n) = ∑_{d ∣ n} μ(d) * d
  have hmul : ∀ a b : ℕ, Nat.Coprime a b →
      (∑ d ∈ (a * b).divisors, (μ d : ℤ) * (d : ℤ)) =
      (∑ d ∈ a.divisors, (μ d : ℤ) * (d : ℤ)) * (∑ d ∈ b.divisors, (μ d : ℤ) * (d : ℤ)) := by
    intro a b hab
    have hdiv : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
      rw [Nat.divisors_mul, Finset.mul_def]
    rw [hdiv, Finset.sum_mul_sum, Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [Nat.mem_divisors] at hx hy
      have hcop : Nat.Coprime x y := hab.coprime_dvd_left hx.1 |>.coprime_dvd_right hy.1
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast
      ring
    · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      have hcop1 : Nat.Coprime x₁ y₂ := hab.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
      have hcop2 : Nat.Coprime x₂ y₁ := hab.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
      have hd1 : x₁ ∣ x₂ := hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x₁ y₁)
      have hd2 : x₂ ∣ x₁ := hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right x₂ y₂)
      have hx : x₁ = x₂ := Nat.dvd_antisymm hd1 hd2
      have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero h1.1.2)
      have hy : y₁ = y₂ := mul_left_cancel₀ (Nat.ne_of_gt hxpos) (hx ▸ heq)
      exact Prod.ext hx hy
  have hpp : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      ∑ d ∈ (p ^ k).divisors, (μ d : ℤ) * (d : ℤ) = 1 - (p : ℤ) := by
    intro p k hp hk
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hge2 : 2 ≤ k + 1 := by omega
    rw [show k + 1 = (k - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range (k - 1), (μ (p ^ (x + 1 + 1)) : ℤ) * ((p ^ (x + 1 + 1) : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnsq : ¬ Squarefree (p ^ (x + 1 + 1)) := by
        intro hsq
        have hdvd : p * p ∣ p ^ (x + 1 + 1) := by
          rw [← pow_two]
          exact pow_dvd_pow p (by omega)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simp
    rw [htail, zero_add]
    simp only [zero_add, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring
  induction h using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
    rw [hpp p k hp hk, Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  | coprime a b ha hb hab iha ihb =>
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    rw [hmul a b hab, iha ha1, ihb hb1, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union hab.disjoint_primeFactors]

private lemma sum_moebius_eq_zero_of_two_le (h : ℕ) (hh : 2 ≤ h) :
    ∑ d ∈ h.divisors, (μ d : ℤ) = 0 := by
  have h1 : ((μ : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) h =
      ∑ d ∈ h.divisors, (μ d : ℤ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h1
  have hne : h ≠ 1 := by omega
  simp [ArithmeticFunction.one_apply_ne hne] at h1
  exact h1.symm

private lemma sum_moebius_mul_div (h : ℕ) (hh : 1 ≤ h) :
    ∑ d ∈ h.divisors, (μ d : ℤ) * ((h / d : ℕ) : ℤ) = (Nat.totient h : ℤ) := by
  have htot : ∀ n : ℕ, ((n : ℕ) : ℤ) = ∑ e ∈ n.divisors, (Nat.totient e : ℤ) := fun n => by
    exact_mod_cast (Nat.sum_totient n).symm
  calc ∑ d ∈ h.divisors, (μ d : ℤ) * ((h / d : ℕ) : ℤ)
      = ∑ d ∈ h.divisors, ∑ e ∈ (h / d).divisors, (μ d : ℤ) * (Nat.totient e : ℤ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [htot (h / d), Finset.mul_sum]
    _ = ∑ d ∈ h.divisors, ∑ e ∈ h.divisors,
          if e ∣ h / d then (μ d : ℤ) * (Nat.totient e : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Nat.mem_divisors] at hd
        rw [← Finset.sum_filter]
        congr 1
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter]
        have hhd_pos : 0 < h / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1)
          (Nat.pos_of_dvd_of_pos hd.1 (by omega))
        constructor
        · rintro ⟨hed, _⟩
          exact ⟨⟨dvd_trans hed (Nat.div_dvd_of_dvd hd.1), by omega⟩, hed⟩
        · rintro ⟨⟨_, _⟩, hed⟩
          exact ⟨hed, by omega⟩
    _ = ∑ e ∈ h.divisors, ∑ d ∈ h.divisors,
          if e ∣ h / d then (μ d : ℤ) * (Nat.totient e : ℤ) else 0 := Finset.sum_comm
    _ = ∑ e ∈ h.divisors, (∑ d ∈ (h / e).divisors, (μ d : ℤ)) * (Nat.totient e : ℤ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Nat.mem_divisors] at he
        rw [← Finset.sum_filter, Finset.sum_mul]
        congr 1
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter]
        have hhe_pos : 0 < h / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1)
          (Nat.pos_of_dvd_of_pos he.1 (by omega))
        constructor
        · rintro ⟨⟨hdh, _⟩, hed⟩
          have hde : d * e ∣ h := by
            have := Nat.mul_dvd_mul_left d hed
            rwa [Nat.mul_div_cancel' hdh] at this
          refine ⟨?_, by omega⟩
          have : d * e ∣ e * (h / e) := by rwa [Nat.mul_div_cancel' he.1]
          have hepos : 0 < e := Nat.pos_of_dvd_of_pos he.1 (by omega)
          exact (Nat.mul_dvd_mul_iff_left hepos).mp (mul_comm d e ▸ this)
        · rintro ⟨hdhe, _⟩
          have hde : d * e ∣ h := by
            have := Nat.mul_dvd_mul_right hdhe e
            rwa [Nat.div_mul_cancel he.1] at this
          have hdh : d ∣ h := dvd_trans (dvd_mul_right d e) hde
          refine ⟨⟨hdh, by omega⟩, ?_⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdh (by omega)
          have : d * e ∣ d * (h / d) := by rwa [Nat.mul_div_cancel' hdh]
          exact (Nat.mul_dvd_mul_iff_left hdpos).mp this
    _ = (Nat.totient h : ℤ) := by
        have hmem : h ∈ h.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ e ∈ h.divisors.erase h,
            (∑ d ∈ (h / e).divisors, (μ d : ℤ)) * (Nat.totient e : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          simp only [Finset.mem_erase, Nat.mem_divisors] at he
          have hle : e ≤ h := Nat.le_of_dvd (by omega) he.2.1
          have hlt : e < h := lt_of_le_of_ne hle he.1
          have hq : 2 ≤ h / e := by
            have hmul := Nat.mul_div_cancel' he.2.1
            have : 1 ≤ h / e := Nat.div_pos hle (Nat.pos_of_dvd_of_pos he.2.1 (by omega))
            by_contra hlt2
            have h1 : h / e = 1 := by omega
            rw [h1, mul_one] at hmul
            omega
          rw [sum_moebius_eq_zero_of_two_le (h / e) hq, zero_mul]
        rw [hrest, add_zero, Nat.div_self (by omega)]
        simp

private lemma six_mul_S2 (h : ℕ) (hh : 2 ≤ h) :
    6 * (S2 h : ℤ) =
      2 * (h : ℤ) ^ 2 * (Nat.totient h : ℤ) +
      (h : ℤ) * ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) := by
  -- Express S2 h via Möbius inversion
  have hS2_eq : (S2 h : ℤ) =
      ∑ k ∈ Finset.Icc 1 h, (∑ d ∈ (Nat.gcd k h).divisors, (μ d : ℤ)) * (k : ℤ) ^ 2 := by
    unfold S2
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hg : Nat.gcd k h = 1
    · simp [hg]
    · have hmu : ∑ d ∈ (Nat.gcd k h).divisors, (μ d : ℤ) = 0 := by
        have hpos : 0 < Nat.gcd k h := Nat.gcd_pos_of_pos_right k (by omega)
        exact sum_moebius_eq_zero_of_two_le (Nat.gcd k h) (by omega)
      simp [hg, hmu]
  -- Swap sums over k and d
  have hswap :
      (∑ k ∈ Finset.Icc 1 h, (∑ d ∈ (Nat.gcd k h).divisors, (μ d : ℤ)) * (k : ℤ) ^ 2) =
      ∑ d ∈ h.divisors, (μ d : ℤ) * ((d : ℤ) ^ 2 * ∑ j ∈ Finset.Icc 1 (h / d), (j : ℤ) ^ 2) := by
    calc (∑ k ∈ Finset.Icc 1 h, (∑ d ∈ (Nat.gcd k h).divisors, (μ d : ℤ)) * (k : ℤ) ^ 2)
        = ∑ k ∈ Finset.Icc 1 h, ∑ d ∈ h.divisors,
            if d ∣ k then (μ d : ℤ) * (k : ℤ) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          congr 1
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨hdk, hdh⟩, _⟩
            exact ⟨⟨hdh, by omega⟩, hdk⟩
          · rintro ⟨⟨hdh, _⟩, hdk⟩
            have hpos : 0 < Nat.gcd k h := Nat.gcd_pos_of_pos_right k (by omega)
            exact ⟨⟨hdk, hdh⟩, by omega⟩
      _ = ∑ d ∈ h.divisors, ∑ k ∈ Finset.Icc 1 h,
            if d ∣ k then (μ d : ℤ) * (k : ℤ) ^ 2 else 0 := Finset.sum_comm
      _ = ∑ d ∈ h.divisors, (μ d : ℤ) * ((d : ℤ) ^ 2 * ∑ j ∈ Finset.Icc 1 (h / d), (j : ℤ) ^ 2) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Nat.mem_divisors] at hd
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k / d) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            simp only [Finset.mem_Icc]
            have h1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hdpos
            have h2 : k / d ≤ h / d := Nat.div_le_div_right hk.1.2
            exact ⟨h1, h2⟩
          · intro k₁ hk₁ k₂ hk₂ heq
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
            have h1 := Nat.mul_div_cancel' hk₁.2
            have h2 := Nat.mul_div_cancel' hk₂.2
            rw [← h1, ← h2, heq]
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            refine ⟨d * j, ?_, Nat.mul_div_cancel_left j hdpos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hle : d * j ≤ h := by
              calc d * j ≤ d * (h / d) := Nat.mul_le_mul_left d hj.2
                _ = h := Nat.mul_div_cancel' hd.1
            exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right d j⟩
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            have hk_eq : (k : ℤ) = (d : ℤ) * ((k / d : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hk.2).symm
            rw [hk_eq]
            ring
  rw [hS2_eq, hswap, Finset.mul_sum]
  have hterm : ∀ d ∈ h.divisors,
      6 * ((μ d : ℤ) * ((d : ℤ) ^ 2 * ∑ j ∈ Finset.Icc 1 (h / d), (j : ℤ) ^ 2)) =
      2 * (h : ℤ) ^ 2 * ((μ d : ℤ) * ((h / d : ℕ) : ℤ)) +
      3 * (h : ℤ) ^ 2 * (μ d : ℤ) +
      (h : ℤ) * ((μ d : ℤ) * (d : ℤ)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hmul : (d : ℤ) * ((h / d : ℕ) : ℤ) = (h : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd.1
    have hsq := six_mul_sum_sq (h / d)
    calc 6 * ((μ d : ℤ) * ((d : ℤ) ^ 2 * ∑ j ∈ Finset.Icc 1 (h / d), (j : ℤ) ^ 2))
        = (μ d : ℤ) * (d : ℤ) ^ 2 * (6 * ∑ j ∈ Finset.Icc 1 (h / d), (j : ℤ) ^ 2) := by ring
      _ = (μ d : ℤ) * (d : ℤ) ^ 2 * (2 * ((h / d : ℕ) : ℤ) ^ 3 + 3 * ((h / d : ℕ) : ℤ) ^ 2 +
            ((h / d : ℕ) : ℤ)) := by rw [hsq]
      _ = 2 * ((d : ℤ) * ((h / d : ℕ) : ℤ)) ^ 2 * ((μ d : ℤ) * ((h / d : ℕ) : ℤ)) +
          3 * ((d : ℤ) * ((h / d : ℕ) : ℤ)) ^ 2 * (μ d : ℤ) +
          ((d : ℤ) * ((h / d : ℕ) : ℤ)) * ((μ d : ℤ) * (d : ℤ)) := by ring
      _ = _ := by rw [hmul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_moebius_mul_div h (by omega), sum_moebius_eq_zero_of_two_le h hh,
    sum_moebius_mul_id h (by omega)]
  ring

private def rad (h : ℕ) : ℕ := ∏ p ∈ h.primeFactors, p

private lemma rad_dvd (h : ℕ) (hh : 1 ≤ h) : rad h ∣ h := by
  unfold rad
  exact Nat.prod_primeFactors_dvd h

private lemma rad_pos (h : ℕ) : 0 < rad h := by
  unfold rad
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).pos

private lemma totient_mul_rad (h : ℕ) (hh : 1 ≤ h) :
    Nat.totient h * rad h = h * ∏ p ∈ h.primeFactors, (p - 1) := by
  induction h using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [rad]
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    unfold rad
    rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton, Finset.prod_singleton]
    have hpow : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    calc p ^ (k - 1) * (p - 1) * p
        = (p ^ (k - 1) * p) * (p - 1) := by ring
      _ = p ^ k * (p - 1) := by rw [hpow]
  | coprime a b ha hb hab iha ihb =>
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hrad : rad (a * b) = rad a * rad b := by
      unfold rad
      rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
    have hpm : ∏ p ∈ (a * b).primeFactors, (p - 1) =
        (∏ p ∈ a.primeFactors, (p - 1)) * (∏ p ∈ b.primeFactors, (p - 1)) := by
      rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
    rw [Nat.totient_mul hab, hrad, hpm]
    calc Nat.totient a * Nat.totient b * (rad a * rad b)
        = (Nat.totient a * rad a) * (Nat.totient b * rad b) := by ring
      _ = (a * ∏ p ∈ a.primeFactors, (p - 1)) * (b * ∏ p ∈ b.primeFactors, (p - 1)) := by
            rw [iha ha1, ihb hb1]
      _ = _ := by ring

private lemma prod_one_sub_eq (h : ℕ) :
    ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) =
      (-1 : ℤ) ^ h.primeFactors.card * ((∏ p ∈ h.primeFactors, (p - 1) : ℕ) : ℤ) := by
  rw [Nat.cast_prod]
  have hfac : ∀ p ∈ h.primeFactors, (1 - (p : ℤ)) = (-1 : ℤ) * (((p - 1 : ℕ) : ℤ)) := by
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]

private lemma quotient_eq_of_mem_H (m : ℕ) (hm : 2 ≤ m) (hmem : m ∈ H) :
    3 * ((S2 m / S1 m : ℕ) : ℤ) = 2 * (m : ℤ) + (-1 : ℤ) ^ m.primeFactors.card := by
  set q := S2 m / S1 m
  have hdvd : S1 m ∣ S2 m := hmem.2
  have hS2_eq : S2 m = q * S1 m := (Nat.div_mul_cancel hdvd).symm
  have h1 : 2 * S1 m = m * Nat.totient m := two_mul_S1 m hm
  have h2 := six_mul_S2 m hm
  rw [prod_one_sub_eq m] at h2
  have hLHS : 6 * (S2 m : ℤ) = 3 * (q : ℤ) * (m : ℤ) * (Nat.totient m : ℤ) := by
    have hS2Z : (S2 m : ℤ) = (q : ℤ) * (S1 m : ℤ) := by exact_mod_cast hS2_eq
    have h1Z : 2 * (S1 m : ℤ) = (m : ℤ) * (Nat.totient m : ℤ) := by exact_mod_cast h1
    calc 6 * (S2 m : ℤ) = 3 * (q : ℤ) * (2 * (S1 m : ℤ)) := by rw [hS2Z]; ring
      _ = 3 * (q : ℤ) * (m : ℤ) * (Nat.totient m : ℤ) := by rw [h1Z]; ring
  rw [hLHS] at h2
  have hphi_pos : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  have hphi_ne : (Nat.totient m : ℤ) ≠ 0 := by positivity
  have hm_ne : (m : ℤ) ≠ 0 := by positivity
  -- Multiply h2 by m and use m * ∏(p-1) = φ(m) * rad(m)
  have hrad_rel : (Nat.totient m : ℤ) * (rad m : ℤ) =
      (m : ℤ) * ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ) := by
    exact_mod_cast totient_mul_rad m (by omega)
  have h3 : (Nat.totient m : ℤ) * (3 * (q : ℤ) * (m : ℤ)) =
      (Nat.totient m : ℤ) * (2 * (m : ℤ) ^ 2 + (-1 : ℤ) ^ m.primeFactors.card * (rad m : ℤ)) := by
    calc (Nat.totient m : ℤ) * (3 * (q : ℤ) * (m : ℤ))
        = 3 * (q : ℤ) * (m : ℤ) * (Nat.totient m : ℤ) := by ring
      _ = 2 * (m : ℤ) ^ 2 * (Nat.totient m : ℤ) +
          (m : ℤ) * ((-1 : ℤ) ^ m.primeFactors.card *
            ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ)) := h2
      _ = 2 * (m : ℤ) ^ 2 * (Nat.totient m : ℤ) +
          (-1 : ℤ) ^ m.primeFactors.card *
            ((m : ℤ) * ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℤ)) := by ring
      _ = 2 * (m : ℤ) ^ 2 * (Nat.totient m : ℤ) +
          (-1 : ℤ) ^ m.primeFactors.card * ((Nat.totient m : ℤ) * (rad m : ℤ)) := by rw [← hrad_rel]
      _ = _ := by ring
  have h4 : 3 * (q : ℤ) * (m : ℤ) =
      2 * (m : ℤ) ^ 2 + (-1 : ℤ) ^ m.primeFactors.card * (rad m : ℤ) :=
    mul_left_cancel₀ hphi_ne h3
  have hdvd_rad : (m : ℤ) ∣ (rad m : ℤ) := by
    have hsign : (m : ℤ) ∣ (-1 : ℤ) ^ m.primeFactors.card * (rad m : ℤ) :=
      ⟨3 * (q : ℤ) - 2 * (m : ℤ), by linarith⟩
    have hsq : (-1 : ℤ) ^ m.primeFactors.card * ((-1 : ℤ) ^ m.primeFactors.card * (rad m : ℤ)) =
        (rad m : ℤ) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← hsq]
    exact dvd_mul_of_dvd_right hsign _
  have hm_dvd_rad : m ∣ rad m := Int.ofNat_dvd.mp hdvd_rad
  have hrad_eq : rad m = m := Nat.dvd_antisymm (rad_dvd m (by omega)) hm_dvd_rad
  rw [hrad_eq] at h4
  have h5 : (m : ℤ) * (3 * (q : ℤ)) =
      (m : ℤ) * (2 * (m : ℤ) + (-1 : ℤ) ^ m.primeFactors.card) := by
    linarith
  exact mul_left_cancel₀ hm_ne h5

private lemma prime_mod_three_mem_H (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) : p ∈ H := by
  refine ⟨hp.one_le, ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have h1 := two_mul_S1 p hp2
  have h2 := six_mul_S2 p hp2
  rw [Nat.totient_prime hp] at h1 h2
  rw [hp.primeFactors, Finset.prod_singleton] at h2
  have hdvd3 : 3 ∣ 2 * p - 1 := by omega
  obtain ⟨k, hk⟩ := hdvd3
  have hkZ : 2 * (p : ℤ) - 1 = 3 * (k : ℤ) := by
    have : 2 * p - 1 = 3 * k := hk
    omega
  have hS2_mul : (S2 p : ℤ) = (k : ℤ) * (S1 p : ℤ) := by
    have h1Z : 2 * (S1 p : ℤ) = (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast h1
    have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hpm1] at h1Z h2
    have hfactor : 2 * (p : ℤ) ^ 2 * ((p : ℤ) - 1) + (p : ℤ) * (1 - (p : ℤ)) =
        (p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) := by ring
    rw [hfactor, hkZ, ← h1Z] at h2
    linarith
  have hS2_nat : S2 p = k * S1 p := by exact_mod_cast hS2_mul
  exact ⟨k, by rw [hS2_nat, mul_comm]⟩

private lemma exists_prime_mod_three_gt (N : ℕ) : ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 3 = 2 := by
  set M := max N 2
  set K := 3 * M.factorial - 1
  have hfac : 2 ≤ M.factorial := by
    have : 2 ≤ M := le_max_right N 2
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ M.factorial := Nat.factorial_le this
  have hK_mod : K % 3 = 2 := by omega
  have hK_gt1 : 1 < K := by omega
  -- Some prime factor of K is ≡ 2 (mod 3), because 3 ∤ K and a product of primes ≡ 1 (mod 3) is ≡ 1 (mod 3)
  have hex_fac : ∀ n : ℕ, 1 ≤ n → n % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1 hnmod
      have hn_ne1 : n ≠ 1 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn_ne1
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h3n : 3 ∣ n := dvd_trans h3p hpdvd
        omega
      by_cases hp2 : p % 3 = 2
      · exact ⟨p, hp, hpdvd, hp2⟩
      · have hp1 : p % 3 = 1 := by omega
        obtain ⟨q, rfl⟩ := hpdvd
        have hq1 : 1 ≤ q := by
          by_contra hq0
          have : q = 0 := by omega
          subst this
          omega
        have hq_lt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hqmod : q % 3 = 2 := by
          have : (p * q) % 3 = (p % 3 * (q % 3)) % 3 := Nat.mul_mod p q 3
          rw [hp1, one_mul, Nat.mod_mod] at this
          omega
        obtain ⟨r, hrp, hrdvd, hrmod⟩ := ih q hq_lt hq1 hqmod
        exact ⟨r, hrp, dvd_mul_of_dvd_right hrdvd p, hrmod⟩
  obtain ⟨p, hp, hpdvd, hpmod⟩ := hex_fac K (by omega) hK_mod
  have hgt : N < p := by
    by_contra hle
    have hpM : p ≤ M := le_trans (by omega) (le_max_left N 2)
    have hpfac : p ∣ M.factorial := Nat.dvd_factorial hp.pos hpM
    have hp3fac : p ∣ 3 * M.factorial := dvd_mul_of_dvd_right hpfac 3
    have hKadd : K + 1 = 3 * M.factorial := by omega
    have hp1 : p ∣ 1 := by
      have := (Nat.dvd_add_right hpdvd).mp (hKadd ▸ hp3fac)
      exact this
    exact hp.not_dvd_one hp1
  exact ⟨p, hgt, hp, hpmod⟩

private lemma H_infinite : H.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hgt, hp, hpmod⟩ := exists_prime_mod_three_gt N
  exact ⟨p, prime_mod_three_mem_H p hp hpmod, hgt⟩

private lemma odd_of_mem_H (m : ℕ) (hm : m ∈ H) : Odd (S2 m / S1 m) := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [S2_one, S1_one]
    exact ⟨0, rfl⟩
  · have hm2 : 2 ≤ m := by have := hm.1; omega
    have hq := quotient_eq_of_mem_H m hm2 hm
    set q := S2 m / S1 m
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | hodd
    · exfalso
      have hsign : (-1 : ℤ) ^ m.primeFactors.card = 1 ∨ (-1 : ℤ) ^ m.primeFactors.card = -1 := by
        rcases Nat.even_or_odd m.primeFactors.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; rw [hk, ← two_mul, pow_mul]; norm_num
        · right; rw [hk, pow_add, pow_mul]; norm_num
      have hqZ : (q : ℤ) = 2 * (t : ℤ) := by omega
      rcases hsign with hs | hs <;> omega
    · exact hodd

private lemma mono_of_mem_H {m₁ m₂ : ℕ} (h1 : m₁ ∈ H) (h2 : m₂ ∈ H) (hlt : m₁ < m₂) :
    S2 m₁ / S1 m₁ ≤ S2 m₂ / S1 m₂ := by
  by_cases hm1 : m₁ = 1
  · subst hm1
    rw [S2_one, S1_one, Nat.div_one]
    obtain ⟨t, ht⟩ := odd_of_mem_H m₂ h2
    omega
  · have h1ge2 : 2 ≤ m₁ := by have := h1.1; omega
    have h2ge2 : 2 ≤ m₂ := by omega
    have hq1 := quotient_eq_of_mem_H m₁ h1ge2 h1
    have hq2 := quotient_eq_of_mem_H m₂ h2ge2 h2
    have hsign_le : ∀ k : ℕ, (-1 : ℤ) ^ k ≤ 1 := fun k => by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ← two_mul, pow_mul]; norm_num
      · rw [ht, pow_add, pow_mul]; norm_num
    have hsign_ge : ∀ k : ℕ, -1 ≤ (-1 : ℤ) ^ k := fun k => by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ← two_mul, pow_mul]; norm_num
      · rw [ht, pow_add, pow_mul]; norm_num
    have hs1 := hsign_le m₁.primeFactors.card
    have hs2 := hsign_ge m₂.primeFactors.card
    omega

private theorem solution_proof : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) ∧ Odd (a n) := by
  intro n hn
  unfold a h
  have hm1 : Nat.nth (· ∈ H) (n - 1) ∈ H := Nat.nth_mem_of_infinite H_infinite (n - 1)
  have hm2 : Nat.nth (· ∈ H) (n + 1 - 1) ∈ H := Nat.nth_mem_of_infinite H_infinite (n + 1 - 1)
  have hlt : Nat.nth (· ∈ H) (n - 1) < Nat.nth (· ∈ H) (n + 1 - 1) :=
    Nat.nth_strictMono H_infinite (by omega)
  exact ⟨mono_of_mem_H hm1 hm2 hlt, odd_of_mem_H _ hm1⟩

end OMA.S_oeis_a179873

theorem OMA.solution : type_of% @OMA.S_oeis_a179873.main :=
  OMA.S_oeis_a179873.solution_proof
