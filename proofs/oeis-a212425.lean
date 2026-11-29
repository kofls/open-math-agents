import OMAStatements.S_oeis_a212425

namespace OMA.S_oeis_a212425

open PowerSeries
open scoped PowerSeries

noncomputable section

/-! ### Generic PowerSeries helpers -/

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) : ∀ d n : ℕ, n < d → coeff n (f ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hf0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_eq_zero_of_lt_two_mul {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hf1 : coeff 1 f = 0) :
    ∀ d n : ℕ, n < 2 * d → coeff n (f ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 < 2
    · rcases (show p.2 = 0 ∨ p.2 = 1 by omega) with h0 | h1
      · rw [h0, coeff_zero_eq_constantCoeff, hf0, mul_zero]
      · rw [h1, hf1, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_congr {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (m : ℕ) (hfg : ∀ j ≤ m, coeff j f = coeff j g) :
    ∀ d n : ℕ, n ≤ m → coeff n (f ^ d) = coeff n (g ^ d) := by
  intro d
  induction d with
  | zero => intro n _; simp
  | succ d ih =>
    intro n hn
    rw [pow_succ f d, pow_succ g d, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), hfg p.2 (by omega)]

private lemma coeff_pow_congr_of_zero_const {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (m : ℕ) (hfg : ∀ j ≤ m, coeff j f = coeff j g) :
    ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, n ≤ m + (d - 1) → coeff n (f ^ d) = coeff n (g ^ d) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro _ n hn
    rcases d with _ | d
    · simpa using hfg n (by omega)
    · rw [pow_succ f (d + 1), pow_succ g (d + 1), coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, coeff_zero_eq_constantCoeff, hf0, hg0,
          mul_zero, mul_zero]
      · by_cases hp1 : p.1 < d + 1
        · rw [coeff_pow_eq_zero_of_lt hf0 (d + 1) p.1 hp1,
            coeff_pow_eq_zero_of_lt hg0 (d + 1) p.1 hp1, zero_mul, zero_mul]
        · rw [ih (by omega) p.1 (by omega), hfg p.2 (by omega)]

private lemma coeff_subst_range {R : Type*} [CommRing R] (b f : R⟦X⟧)
    (hb0 : constantCoeff b = 0) (e : ℕ) :
    coeff e (subst b f) = ∑ d ∈ Finset.range (e + 1), coeff d f * coeff e (b ^ d) := by
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero hb0
  rw [PowerSeries.coeff_subst' hb f e]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hd
    rw [coeff_pow_eq_zero_of_lt hb0 d e (by omega), mul_zero]

private lemma coeff_subst_congr {R : Type*} [CommRing R] {b₁ b₂ f₁ f₂ : R⟦X⟧}
    (hb₁ : constantCoeff b₁ = 0) (hb₂ : constantCoeff b₂ = 0)
    (m : ℕ) (hf : ∀ j ≤ m, coeff j f₁ = coeff j f₂)
    (hb : ∀ j ≤ m, coeff j b₁ = coeff j b₂) :
    ∀ n ≤ m, coeff n (subst b₁ f₁) = coeff n (subst b₂ f₂) := by
  intro n hn
  rw [coeff_subst_range b₁ f₁ hb₁ n, coeff_subst_range b₂ f₂ hb₂ n]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [hf d (by omega), coeff_pow_congr m hb d n hn]

private lemma coeff_sum_C_X_pow {R : Type*} [CommRing R] (f : ℕ → R) (N m : ℕ) :
    coeff m (∑ i : Fin N, C (f i.1) * (X : R⟦X⟧) ^ i.1) = if m < N then f m else 0 := by
  rw [map_sum]
  by_cases hm : m < N
  · rw [if_pos hm, Finset.sum_eq_single ⟨m, hm⟩]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      exact hne (Fin.ext heq.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

private lemma coeff_pow_mod_zero {R : Type*} [CommRing R] {f : R⟦X⟧} (M r : ℕ)
    (hf : ∀ n : ℕ, n % M ≠ r % M → coeff n f = 0) :
    ∀ d n : ℕ, n % M ≠ (r * d) % M → coeff n (f ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro n hn
    have hn0 : n ≠ 0 := by
      intro h0; subst h0; simp at hn
    simp [coeff_one, hn0]
  | succ d ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hj : p.2 % M = r % M
    · by_cases hi : p.1 % M = (r * d) % M
      · exfalso
        apply hn
        rw [← hp, Nat.add_mod, hi, hj, ← Nat.add_mod, show r * d + r = r * (d + 1) by ring]
      · rw [ih p.1 hi, zero_mul]
    · rw [hf p.2 hj, mul_zero]

private lemma natCast_zmod_eq (M : ℕ) (n : ℕ) :
    (n : ZMod M) = ((n % M : ℕ) : ZMod M) := by
  conv_lhs => rw [← Nat.div_add_mod n M]
  push_cast
  have hM : (M : ZMod M) = 0 := ZMod.natCast_self M
  rw [hM, zero_mul, zero_add]

/-! ### Self-contained formal derivative on `ℤ⟦X⟧` -/

private def deriv (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℤ) * coeff (n + 1) f

private lemma coeff_deriv (f : ℤ⟦X⟧) (n : ℕ) :
    coeff n (deriv f) = ((n + 1 : ℕ) : ℤ) * coeff (n + 1) f := by
  rw [deriv, coeff_mk]

private lemma deriv_add (f g : ℤ⟦X⟧) : deriv (f + g) = deriv f + deriv g := by
  ext n
  rw [coeff_deriv, map_add, map_add, coeff_deriv, coeff_deriv, mul_add]

private lemma deriv_sub (f g : ℤ⟦X⟧) : deriv (f - g) = deriv f - deriv g := by
  ext n
  rw [coeff_deriv, map_sub, map_sub, coeff_deriv, coeff_deriv, mul_sub]

private lemma deriv_X : deriv (X : ℤ⟦X⟧) = 1 := by
  ext n
  rw [coeff_deriv, coeff_X, coeff_one]
  cases n with
  | zero => simp
  | succ n => simp

private lemma deriv_C_mul (c : ℤ) (f : ℤ⟦X⟧) : deriv (C c * f) = C c * deriv f := by
  ext n
  rw [coeff_deriv, coeff_C_mul, coeff_C_mul, coeff_deriv]
  ring

private lemma deriv_mul (f g : ℤ⟦X⟧) : deriv (f * g) = deriv f * g + f * deriv g := by
  ext n
  rw [coeff_deriv, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum]
  have hsplit :
      ∑ p ∈ Finset.antidiagonal (n + 1), ((n + 1 : ℕ) : ℤ) * (coeff p.1 f * coeff p.2 g) =
      (∑ p ∈ Finset.antidiagonal (n + 1), (p.1 : ℤ) * coeff p.1 f * coeff p.2 g) +
      (∑ p ∈ Finset.antidiagonal (n + 1), coeff p.1 f * ((p.2 : ℤ) * coeff p.2 g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hadd : ((n + 1 : ℕ) : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by exact_mod_cast hp.symm
    rw [hadd]; ring
  rw [hsplit]
  congr 1
  · have hmem : (0, n + 1) ∈ Finset.antidiagonal (n + 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun p _ => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal]
      have hp1 : p.1 ≠ 0 := by intro h0; apply hp.1; ext <;> omega
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp₁ hp₂
      have h1 : p₁.1 ≠ 0 := by intro h0; apply hp₁.1; ext <;> omega
      have h2 : p₂.1 ≠ 0 := by intro h0; apply hp₂.1; ext <;> omega
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      refine ⟨(q.1 + 1, q.2), ?_, by ext <;> simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      refine ⟨?_, by omega⟩
      intro h; have := congrArg Prod.fst h; dsimp at this; omega
    · intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := by intro h0; apply hp.1; ext <;> omega
      rw [coeff_deriv, show p.1 - 1 + 1 = p.1 by omega]
  · have hmem : (n + 1, 0) ∈ Finset.antidiagonal (n + 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_bij (fun p _ => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal]
      have hp2 : p.2 ≠ 0 := by intro h0; apply hp.1; ext <;> omega
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp₁ hp₂
      have h1 : p₁.2 ≠ 0 := by intro h0; apply hp₁.1; ext <;> omega
      have h2 : p₂.2 ≠ 0 := by intro h0; apply hp₂.1; ext <;> omega
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      refine ⟨(q.1, q.2 + 1), ?_, by ext <;> simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      refine ⟨?_, by omega⟩
      intro h; have := congrArg Prod.snd h; dsimp at this; omega
    · intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := by intro h0; apply hp.1; ext <;> omega
      rw [coeff_deriv, show p.2 - 1 + 1 = p.2 by omega]

private lemma deriv_pow (f : ℤ⟦X⟧) : ∀ d : ℕ, deriv (f ^ d) = (d : ℤ⟦X⟧) * f ^ (d - 1) * deriv f := by
  intro d
  induction d with
  | zero =>
    ext n
    rw [pow_zero, coeff_deriv, coeff_one, if_neg (Nat.succ_ne_zero n), mul_zero]
    simp
  | succ d ih =>
    rw [pow_succ, deriv_mul, ih]
    rcases d with _ | d
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ f d]
      ring

private lemma deriv_subst {a f : ℤ⟦X⟧} (ha0 : constantCoeff a = 0) :
    deriv (subst a f) = subst a (deriv f) * deriv a := by
  ext n
  rw [coeff_deriv, coeff_subst_range a f ha0 (n + 1), Finset.mul_sum]
  have h1 :
      ∑ d ∈ Finset.range (n + 2), ((n + 1 : ℕ) : ℤ) * (coeff d f * coeff (n + 1) (a ^ d)) =
      ∑ d ∈ Finset.range (n + 2), coeff d f * coeff n (deriv (a ^ d)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_deriv]; ring
  rw [h1, Finset.sum_range_succ']
  have h0 : deriv (a ^ 0) = 0 := by
    rw [deriv_pow]; simp
  rw [h0, map_zero, mul_zero, add_zero]
  have h2 :
      ∑ d ∈ Finset.range (n + 1), coeff (d + 1) f * coeff n (deriv (a ^ (d + 1))) =
      ∑ d ∈ Finset.range (n + 1), coeff d (deriv f) * coeff n (a ^ d * deriv a) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [deriv_pow a (d + 1), Nat.add_sub_cancel,
      show (((d + 1 : ℕ) : ℤ⟦X⟧) * a ^ d * deriv a) = C ((d + 1 : ℕ) : ℤ) * (a ^ d * deriv a) by
        rw [map_natCast]; ring,
      coeff_C_mul, coeff_deriv]
    ring
  rw [h2]
  rw [coeff_mul]
  have h3 :
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 (subst a (deriv f)) * coeff p.2 (deriv a) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ d ∈ Finset.range (n + 1), coeff d (deriv f) * (coeff p.1 (a ^ d) * coeff p.2 (deriv a)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_subst_range a (deriv f) ha0 p.1, Finset.sum_mul]
    rw [Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun d _ => by ring
    · intro d hd hnot
      rw [Finset.mem_range] at hd hnot
      rw [coeff_pow_eq_zero_of_lt ha0 d p.1 (by omega), mul_zero, zero_mul]
  rw [h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_mul, Finset.mul_sum]

private lemma constantCoeff_subst_zero {R : Type*} [CommRing R] {a f : R⟦X⟧}
    (ha0 : constantCoeff a = 0) (hf0 : constantCoeff f = 0) :
    constantCoeff (subst a f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst_range a f ha0 0, Finset.sum_range_one,
    coeff_zero_eq_constantCoeff, hf0, zero_mul]

/-! ### Part 1: Uniqueness of `defines b a` for `2 ≤ b` -/

private lemma defines_unique (b : ℕ) (hb : 2 ≤ b) (a₁ a₂ : ℚ⟦X⟧)
    (h₁ : defines b a₁) (h₂ : defines b a₂) : a₁ = a₂ := by
  rcases h₁ with ⟨h10, h1eq⟩
  rcases h₂ with ⟨h20, h2eq⟩
  have hB₁0 : constantCoeff (X + subst a₁ a₁) = 0 := by
    rw [map_add, constantCoeff_X, zero_add, constantCoeff_subst_zero h10 h10]
  have hB₂0 : constantCoeff (X + subst a₂ a₂) = 0 := by
    rw [map_add, constantCoeff_X, zero_add, constantCoeff_subst_zero h20 h20]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [coeff_zero_eq_constantCoeff, h10, h20]
    · rw [h1eq, h2eq, coeff_pow_eq_zero_of_lt hB₁0 b 1 (by omega),
        coeff_pow_eq_zero_of_lt hB₂0 b 1 (by omega)]
    · rw [h1eq, h2eq]
      have hB_le : ∀ j ≤ n + 1, coeff j (X + subst a₁ a₁) = coeff j (X + subst a₂ a₂) := by
        intro j hj
        rw [map_add, map_add]
        congr 1
        exact coeff_subst_congr h10 h20 (n + 1) (fun r hr => ih r (by omega))
          (fun r hr => ih r (by omega)) j hj
      exact coeff_pow_congr_of_zero_const hB₁0 hB₂0 (n + 1) hB_le b (by omega) (n + 2) (by omega)

/-! ### Part 2: Explicit integer construction `zSeries b` and support mod `b^2 - 1` -/

private def zCoeff (b : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let zTrunc : ℤ⟦X⟧ := ∑ i : Fin (n + 2), C (zCoeff b i.1) * X ^ i.1
    coeff (n + 2) ((X + subst zTrunc zTrunc) ^ b)

private def zSeries (b : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (zCoeff b)

private lemma zSeries_zero (b : ℕ) : constantCoeff (zSeries b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, zSeries, coeff_mk, zCoeff]

private lemma zSeries_one (b : ℕ) : coeff 1 (zSeries b) = 0 := by
  rw [zSeries, coeff_mk, zCoeff]

private lemma zSeries_eq (b : ℕ) (hb : 2 ≤ b) :
    zSeries b = (X + subst (zSeries b) (zSeries b)) ^ b := by
  have hz0 : constantCoeff (zSeries b) = 0 := zSeries_zero b
  have hB0 : constantCoeff (X + subst (zSeries b) (zSeries b)) = 0 := by
    rw [map_add, constantCoeff_X, zero_add, constantCoeff_subst_zero hz0 hz0]
  ext n
  rcases n with _ | _ | n
  · rw [coeff_zero_eq_constantCoeff, hz0, map_pow, hB0, zero_pow (by omega)]
  · rw [zSeries_one, coeff_pow_eq_zero_of_lt hB0 b 1 (by omega)]
  · rw [zSeries, coeff_mk, zCoeff]
    set zTrunc : ℤ⟦X⟧ := ∑ i : Fin (n + 2), C (zCoeff b i.1) * X ^ i.1
    have hzT_le : ∀ j ≤ n + 1, coeff j zTrunc = coeff j (zSeries b) := by
      intro j hj
      rw [coeff_sum_C_X_pow, if_pos (by omega), zSeries, coeff_mk]
    have hzT0 : constantCoeff zTrunc = 0 := by
      rw [← coeff_zero_eq_constantCoeff, hzT_le 0 (by omega), coeff_zero_eq_constantCoeff, hz0]
    have hBT0 : constantCoeff (X + subst zTrunc zTrunc) = 0 := by
      rw [map_add, constantCoeff_X, zero_add, constantCoeff_subst_zero hzT0 hzT0]
    have hBT_le : ∀ j ≤ n + 1, coeff j (X + subst zTrunc zTrunc) =
        coeff j (X + subst (zSeries b) (zSeries b)) := by
      intro j hj
      rw [map_add, map_add]
      congr 1
      exact coeff_subst_congr hzT0 hz0 (n + 1) hzT_le hzT_le j hj
    exact coeff_pow_congr_of_zero_const hBT0 hB0 (n + 1) hBT_le b (by omega) (n + 2) (by omega)

private lemma map_zSeries_defines (b : ℕ) (hb : 2 ≤ b) :
    defines b (map (Int.castRingHom ℚ) (zSeries b)) := by
  set φ := Int.castRingHom ℚ
  have hz0 : constantCoeff (zSeries b) = 0 := zSeries_zero b
  have hA0 : constantCoeff (map φ (zSeries b)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hz0, map_zero]
  refine ⟨hA0, ?_⟩
  have h := congrArg (map φ) (zSeries_eq b hb)
  have hsubst : map φ (subst (zSeries b) (zSeries b)) =
      subst (map φ (zSeries b)) (map φ (zSeries b)) :=
    PowerSeries.map_subst (HasSubst.of_constantCoeff_zero hz0) (zSeries b)
  rw [map_pow, map_add, PowerSeries.map_X, hsubst] at h
  exact h

private lemma zSeries_support_mod (b : ℕ) (hb : 2 ≤ b) :
    ∀ n : ℕ, n % (b * b - 1) ≠ b % (b * b - 1) → coeff n (zSeries b) = 0 := by
  set M := b * b - 1
  have hM_ge : 3 ≤ M := by
    have hbb : 4 ≤ b * b := Nat.mul_le_mul hb hb
    omega
  have hbb_mod : (b * b) % M = 1 % M := by
    have h1 : b * b = 1 + M := by omega
    rw [h1, Nat.add_mod_right]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | n
    · rw [coeff_zero_eq_constantCoeff]; exact zSeries_zero b
    · exact zSeries_one b
    · rw [zSeries, coeff_mk, zCoeff]
      set zTrunc : ℤ⟦X⟧ := ∑ i : Fin (n + 2), C (zCoeff b i.1) * X ^ i.1
      have hzT_mod : ∀ j : ℕ, j % M ≠ b % M → coeff j zTrunc = 0 := by
        intro j hj
        rw [coeff_sum_C_X_pow]
        split_ifs with hlt
        · simpa [zSeries] using ih j hlt hj
        · rfl
      have hzT0 : constantCoeff zTrunc = 0 := by
        rw [← coeff_zero_eq_constantCoeff]
        apply hzT_mod 0
        have hbM : b < M := by
          have h2b : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb
          omega
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hbM]
        omega
      have hB_mod : ∀ j : ℕ, j % M ≠ 1 % M → coeff j (X + subst zTrunc zTrunc) = 0 := by
        intro j hj
        rw [map_add, coeff_X]
        have hj1 : j ≠ 1 := by intro h; subst h; exact hj rfl
        rw [if_neg hj1, zero_add, coeff_subst_range zTrunc zTrunc hzT0 j]
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd : d % M = b % M
        · have hbd : (b * d) % M = 1 % M := by
            rw [Nat.mul_mod, hd, ← Nat.mul_mod, hbb_mod]
          rw [coeff_pow_mod_zero M b hzT_mod d j (by omega), mul_zero]
        · rw [hzT_mod d hd, zero_mul]
      have h1b : (1 * b) % M = b % M := by simp
      exact coeff_pow_mod_zero M 1 hB_mod b (n + 2) (by rw [h1b]; exact hn)

/-! ### Part 3: Integral primitive `hSeries b` with `deriv (hSeries b) = (b + 1) * zSeries b` -/

private def hCoeff (b : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let z := zSeries b
    let hTrunc : ℤ⟦X⟧ := ∑ i : Fin (n + 1), C (hCoeff b i.1) * X ^ i.1
    coeff (n + 1) (X * z - (b : ℤ⟦X⟧) * z * subst z z + subst z hTrunc)

private def hSeries (b : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (hCoeff b)

private lemma hSeries_zero (b : ℕ) : constantCoeff (hSeries b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, hSeries, coeff_mk, hCoeff]

private lemma hSeries_eq (b : ℕ) :
    let z := zSeries b
    hSeries b = X * z - (b : ℤ⟦X⟧) * z * subst z z + subst z (hSeries b) := by
  dsimp only
  have hz0 : constantCoeff (zSeries b) = 0 := zSeries_zero b
  have hz1 : coeff 1 (zSeries b) = 0 := zSeries_one b
  have hh0 : constantCoeff (hSeries b) = 0 := hSeries_zero b
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff, hh0, map_add, map_sub,
      map_mul, constantCoeff_X, zero_mul, map_mul, map_mul, hz0, mul_zero, zero_mul, sub_zero,
      constantCoeff_subst_zero hz0 hh0, add_zero]
  · rw [hSeries, coeff_mk, hCoeff]
    change coeff (n + 1) (X * zSeries b - (b : ℤ⟦X⟧) * zSeries b * subst (zSeries b) (zSeries b) +
        subst (zSeries b) (∑ i : Fin (n + 1), C (hCoeff b i.1) * X ^ i.1)) =
      coeff (n + 1) (X * zSeries b - (b : ℤ⟦X⟧) * zSeries b * subst (zSeries b) (zSeries b) +
        subst (zSeries b) (hSeries b))
    set hTrunc : ℤ⟦X⟧ := ∑ i : Fin (n + 1), C (hCoeff b i.1) * X ^ i.1
    have hsub_eq : coeff (n + 1) (subst (zSeries b) hTrunc) =
        coeff (n + 1) (subst (zSeries b) (hSeries b)) := by
      rw [coeff_subst_range (zSeries b) hTrunc hz0 (n + 1),
        coeff_subst_range (zSeries b) (hSeries b) hz0 (n + 1)]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      by_cases hdn : d = n + 1
      · subst hdn
        rw [coeff_pow_eq_zero_of_lt_two_mul hz0 hz1 (n + 1) (n + 1) (by omega), mul_zero, mul_zero]
      · rw [coeff_sum_C_X_pow, if_pos (by omega), hSeries, coeff_mk]
    rw [map_add, map_add, hsub_eq]

private lemma deriv_hSeries_eq (b : ℕ) (hb : 2 ≤ b) :
    deriv (hSeries b) = ((b + 1 : ℕ) : ℤ⟦X⟧) * zSeries b := by
  set z := zSeries b
  set h := hSeries b
  set B := X + subst z z
  set D := deriv h - ((b + 1 : ℕ) : ℤ⟦X⟧) * z
  have hz0 : constantCoeff z = 0 := zSeries_zero b
  have hz1 : coeff 1 z = 0 := zSeries_one b
  have hhasz : HasSubst z := HasSubst.of_constantCoeff_zero hz0
  have hz_eq : z = B ^ b := zSeries_eq b hb
  have hh_eq : h = X * z - (b : ℤ⟦X⟧) * z * subst z z + subst z h := hSeries_eq b
  have hB_dz : B * deriv z = (b : ℤ⟦X⟧) * z + (b : ℤ⟦X⟧) * z * subst z (deriv z) * deriv z := by
    have hdz : deriv z = (b : ℤ⟦X⟧) * B ^ (b - 1) * deriv B := by
      conv_lhs => rw [hz_eq]
      exact deriv_pow B b
    have hdB : deriv B = 1 + subst z (deriv z) * deriv z := by
      dsimp [B]
      rw [deriv_add, deriv_X, deriv_subst hz0]
    have hBb : B * B ^ (b - 1) = z := by
      rw [hz_eq, ← pow_succ', show b - 1 + 1 = b by omega]
    calc B * deriv z
        = B * ((b : ℤ⟦X⟧) * B ^ (b - 1) * (1 + subst z (deriv z) * deriv z)) := by
          conv_lhs => rw [hdz, hdB]
      _ = (b : ℤ⟦X⟧) * (B * B ^ (b - 1)) * (1 + subst z (deriv z) * deriv z) := by ring
      _ = (b : ℤ⟦X⟧) * z * (1 + subst z (deriv z) * deriv z) := by rw [hBb]
      _ = (b : ℤ⟦X⟧) * z + (b : ℤ⟦X⟧) * z * subst z (deriv z) * deriv z := by ring
  have hdh : deriv h = z + X * deriv z - (b : ℤ⟦X⟧) * deriv z * subst z z -
      (b : ℤ⟦X⟧) * z * (subst z (deriv z) * deriv z) + subst z (deriv h) * deriv z := by
    conv_lhs => rw [hh_eq]
    rw [deriv_add, deriv_sub, deriv_mul, deriv_X, one_mul,
      show (b : ℤ⟦X⟧) * z * subst z z = C (b : ℤ) * (z * subst z z) by rw [map_natCast]; ring,
      deriv_C_mul, deriv_mul, deriv_subst hz0, deriv_subst hz0]
    rw [show C (b : ℤ) = (b : ℤ⟦X⟧) by rw [map_natCast]]
    ring
  have hdh_D : deriv h = D + ((b + 1 : ℕ) : ℤ⟦X⟧) * z := by
    dsimp [D]; ring
  have hsub_dh : subst z (deriv h) = subst z D + ((b + 1 : ℕ) : ℤ⟦X⟧) * subst z z := by
    rw [hdh_D, subst_add hhasz,
      show ((b + 1 : ℕ) : ℤ⟦X⟧) * z = C ((b + 1 : ℕ) : ℤ) * z by rw [map_natCast],
      subst_mul hhasz, subst_C]
    change subst z D + C ((b + 1 : ℕ) : ℤ) * subst z z =
      subst z D + ((b + 1 : ℕ) : ℤ⟦X⟧) * subst z z
    rw [map_natCast]
  have hD_eq : D = subst z D * deriv z := by
    have hB_def : X + subst z z = B := rfl
    have hstep : D = -((b : ℤ⟦X⟧) * z) + (X + subst z z) * deriv z -
        (b : ℤ⟦X⟧) * z * subst z (deriv z) * deriv z + subst z D * deriv z := by
      conv_lhs => dsimp [D]; rw [hdh, hsub_dh]
      push_cast
      ring
    conv_lhs => rw [hstep, hB_def, hB_dz]
    ring
  have hdz0 : constantCoeff (deriv z) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_deriv, hz1, mul_zero]
  have hD_zero : D = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [hD_eq, coeff_mul, map_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, coeff_zero_eq_constantCoeff, hdz0, mul_zero]
      · have hs : coeff p.1 (subst z D) = 0 := by
          rw [coeff_subst_range z D hz0 p.1]
          refine Finset.sum_eq_zero fun d hd => ?_
          rw [Finset.mem_range] at hd
          rw [ih d (by omega), map_zero, zero_mul]
        rw [hs, zero_mul]
  exact sub_eq_zero.mp hD_zero

/-! ### Part 4: Assemble `general b` and `main` -/

private lemma general_proof (b : ℕ) (hb : 2 ≤ b) : general b := by
  refine ⟨⟨map (Int.castRingHom ℚ) (zSeries b), map_zSeries_defines b hb,
    fun q hq => defines_unique b hb q _ hq (map_zSeries_defines b hb)⟩, ?_⟩
  intro a ha
  have ha_eq : map (Int.castRingHom ℚ) (zSeries b) = a :=
    defines_unique b hb _ a (map_zSeries_defines b hb) ha
  refine ⟨zSeries b, ha_eq, ?_, ?_⟩
  · intro n hn
    apply zSeries_support_mod b hb n
    intro hmod
    apply hn
    rw [natCast_zmod_eq (b * b - 1) n, natCast_zmod_eq (b * b - 1) b, hmod]
  · intro j
    have hEq := congrArg (coeff ((b * b - 1) * j + b)) (deriv_hSeries_eq b hb)
    rw [coeff_deriv, show ((b + 1 : ℕ) : ℤ⟦X⟧) = C ((b + 1 : ℕ) : ℤ) by rw [map_natCast],
      coeff_C_mul] at hEq
    have hfac : (b * b - 1) * j + b + 1 = (b + 1) * ((b - 1) * j + 1) := by
      have hbb_ge : 4 ≤ b * b := Nat.mul_le_mul hb hb
      have hbb : b * b - 1 = (b + 1) * (b - 1) := by
        zify [show 1 ≤ b by omega, show 1 ≤ b * b by omega]
        ring
      rw [hbb]; ring
    rw [hfac, Nat.cast_mul, mul_assoc] at hEq
    have hne : ((b + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hdiv : coeff ((b * b - 1) * j + b) (zSeries b) =
        (((b - 1) * j + 1 : ℕ) : ℤ) * coeff ((b + 1) * ((b - 1) * j + 1)) (hSeries b) :=
      mul_left_cancel₀ hne hEq.symm
    exact ⟨coeff ((b + 1) * ((b - 1) * j + 1)) (hSeries b), hdiv⟩

private theorem solution_proof :
    ((∃! a : ℚ⟦X⟧, defines 3 a) ∧
      ∀ a : ℚ⟦X⟧, defines 3 a → ∀ j : ℕ, ∃ z : ℤ, coeff (8 * j + 3) a = ((2 * j + 1 : ℕ) : ℚ) * z) ∧
    ∀ b : ℕ, 2 ≤ b → general b := by
  have h3 := general_proof 3 (by omega)
  refine ⟨⟨h3.1, ?_⟩, general_proof⟩
  intro a ha j
  obtain ⟨z, hz_map, _, hdiv⟩ := h3.2 a ha
  obtain ⟨q, hq⟩ := hdiv j
  refine ⟨q, ?_⟩
  rw [← hz_map, coeff_map]
  have hq' : coeff (8 * j + 3) z = ((2 * j + 1 : ℕ) : ℤ) * q := by simpa using hq
  rw [hq', map_mul]
  simp

end

end OMA.S_oeis_a212425

theorem OMA.solution : type_of% @OMA.S_oeis_a212425.main :=
  OMA.S_oeis_a212425.solution_proof
