import OMAStatements.S_oeis_a372527

namespace OMA.S_oeis_a372527

open PowerSeries
open scoped PowerSeries

noncomputable section

open Classical

/-! ### Helper lemmas for `PowerSeries` and `compPS` -/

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
      · rw [hp2, coeff_zero_eq_constantCoeff, hf0, hg0, mul_zero, mul_zero]
      · by_cases hp1 : p.1 < d + 1
        · rw [coeff_pow_eq_zero_of_lt hf0 (d + 1) p.1 hp1,
            coeff_pow_eq_zero_of_lt hg0 (d + 1) p.1 hp1, zero_mul, zero_mul]
        · rw [ih (by omega) p.1 (by omega), hfg p.2 (by omega)]

private lemma map_compPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : R⟦X⟧) :
    PowerSeries.map φ (compPS f g) = compPS (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  ext n
  rw [coeff_map, compPS, compPS, coeff_mk, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, coeff_map, ← map_pow, coeff_map]

private lemma compPS_sq_zero_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) :
    coeff 0 (compPS f (f ^ 2)) = 0 ∧ coeff 1 (compPS f (f ^ 2)) = 0 := by
  have hf2_0 : constantCoeff (f ^ 2) = 0 := by simp [hf0]
  have hf2_1 : coeff 1 (f ^ 2) = 0 := coeff_pow_eq_zero_of_lt hf0 2 1 (by omega)
  constructor
  · rw [compPS, coeff_mk, Finset.sum_range_one, coeff_zero_eq_constantCoeff, hf0, zero_mul]
  · rw [compPS, coeff_mk, Finset.sum_range_succ, Finset.sum_range_one,
      coeff_zero_eq_constantCoeff, hf0, zero_mul, zero_add, pow_one, hf2_1, mul_zero]

/-! ### Explicit solution `S` in `(ZMod 4)⟦X⟧` -/

private def S : PowerSeries (ZMod 4) :=
  PowerSeries.mk fun n =>
    if n = 1 then 1
    else if ∃ k : ℕ, n = 2 ^ k + 1 then 2
    else 0

private def T : PowerSeries (ZMod 4) :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 ^ k + 1 then 1 else 0

private lemma S_eq : S = X + 2 * T := by
  ext n
  rw [S, coeff_mk, map_add, coeff_X, show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, coeff_C_mul,
    T, coeff_mk]
  by_cases h1 : n = 1
  · subst h1
    have hno : ¬ ∃ k : ℕ, 1 = 2 ^ k + 1 := by
      rintro ⟨k, hk⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    simp [hno]
  · simp only [h1, ↓reduceIte, zero_add]
    by_cases h : ∃ k : ℕ, n = 2 ^ k + 1
    · simp [h]
    · simp [h]

private lemma S_const : constantCoeff S = 0 := by
  rw [← coeff_zero_eq_constantCoeff, S, coeff_mk]
  have hno : ¬ ∃ k : ℕ, 0 = 2 ^ k + 1 := by rintro ⟨k, hk⟩; exact Nat.zero_ne_add_one _ hk
  simp [hno]

private lemma S_one : coeff 1 S = 1 := by
  rw [S, coeff_mk]
  simp

private lemma four_eq_zero_ps : (4 : PowerSeries (ZMod 4)) = 0 := by
  ext n
  rw [show (4 : PowerSeries (ZMod 4)) = C 4 from rfl, coeff_C, map_zero]
  have h4 : (4 : ZMod 4) = 0 := rfl
  simp [h4]

private lemma S_sq : S ^ 2 = X ^ 2 := by
  rw [S_eq]
  have h : (X + 2 * T : (ZMod 4)⟦X⟧) ^ 2 = X ^ 2 + 4 * (X * T + T ^ 2) := by ring
  rw [h, four_eq_zero_ps, zero_mul, add_zero]

private lemma one_sub_two_S : (1 : (ZMod 4)⟦X⟧) - 2 * S = 1 + 2 * X := by
  rw [S_eq]
  have h : (1 : (ZMod 4)⟦X⟧) - 2 * (X + 2 * T) = 1 + 2 * X - 4 * (X + T) := by ring
  rw [h, four_eq_zero_ps, zero_mul, sub_zero]

private lemma coeff_compPS_X_sq (f : (ZMod 4)⟦X⟧) (n : ℕ) :
    coeff n (compPS f (X ^ 2)) = if n % 2 = 0 then coeff (n / 2) f else 0 := by
  rw [compPS, coeff_mk]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    have hmem : n / 2 ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (n / 2)]
    · rw [← pow_mul, show 2 * (n / 2) = n by omega, coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hne
      rw [← pow_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hpar]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← pow_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private lemma S_satisfies_eq : compPS S (S ^ 2) * (1 - 2 * S) = X * S := by
  rw [S_sq, one_sub_two_S]
  ext n
  rw [mul_add, mul_one, map_add, show compPS S (X ^ 2) * (2 * X) = 2 * (X * compPS S (X ^ 2)) by ring,
    show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_compPS_X_sq, if_pos rfl, Nat.zero_div, coeff_zero_eq_constantCoeff, S_const]
    simp [constantCoeff_X]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_compPS_X_sq, coeff_compPS_X_sq]
    rcases n with _ | _ | _ | m
    · simp [S]
    · simp [S]
    · simp [S]
    · -- n + 1 = m + 4 ≥ 4
      by_cases hpar : (m + 4) % 2 = 0
      · have hodd : (m + 3) % 2 ≠ 0 := by omega
        rw [if_pos hpar, if_neg hodd, mul_zero, add_zero]
        rw [S, coeff_mk, coeff_mk]
        have h1 : (m + 4) / 2 ≠ 1 := by omega
        have h2 : m + 3 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hiff : (∃ k : ℕ, (m + 4) / 2 = 2 ^ k + 1) ↔ (∃ k : ℕ, m + 3 = 2 ^ k + 1) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k + 1, ?_⟩
            rw [pow_succ']
            omega
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k =>
              refine ⟨k, ?_⟩
              rw [pow_succ'] at hk
              omega
        by_cases h : ∃ k : ℕ, (m + 4) / 2 = 2 ^ k + 1
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · have heven : (m + 3) % 2 = 0 := by omega
        rw [if_neg hpar, if_pos heven, zero_add]
        rw [S, coeff_mk, coeff_mk]
        have h1 : (m + 3) / 2 ≠ 1 := by omega
        have h2 : m + 3 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hno : ¬ ∃ k : ℕ, m + 3 = 2 ^ k + 1 := by
          rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            rw [pow_succ'] at hk
            omega
        rw [if_neg hno]
        by_cases h : ∃ k : ℕ, (m + 3) / 2 = 2 ^ k + 1
        · rw [if_pos h]; decide
        · rw [if_neg h]; decide

/-! ### Uniqueness in `(ZMod 4)⟦X⟧` -/

private lemma unique_solution_zmod4 (B : PowerSeries (ZMod 4))
    (hB0 : constantCoeff B = 0)
    (hB1 : coeff 1 B = 1)
    (hBeq : compPS B (B ^ 2) * (1 - 2 * B) = X * B) : B = S := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [coeff_zero_eq_constantCoeff, hB0, S_const]
    · rw [hB1, S_one]
    · set m := n + 2
      have hB_le : ∀ j ≤ m - 1, coeff j B = coeff j S := fun j hj => ih j (by omega)
      have hLHS_B := congrArg (coeff (m + 1)) hBeq
      have hLHS_S := congrArg (coeff (m + 1)) S_satisfies_eq
      rw [coeff_succ_X_mul] at hLHS_B hLHS_S
      have hcomp_lt : ∀ i ≤ m, coeff i (compPS B (B ^ 2)) = coeff i (compPS S (S ^ 2)) := by
        intro i hi
        rw [compPS, compPS, coeff_mk, coeff_mk]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        cases k with
        | zero => rw [coeff_zero_eq_constantCoeff, hB0, S_const, zero_mul, zero_mul]
        | succ k =>
          rw [← pow_mul, ← pow_mul]
          by_cases hbig : i < 2 * (k + 1)
          · rw [coeff_pow_eq_zero_of_lt hB0 (2 * (k + 1)) i hbig,
              coeff_pow_eq_zero_of_lt S_const (2 * (k + 1)) i hbig, mul_zero, mul_zero]
          · rw [hB_le (k + 1) (by omega),
              coeff_pow_congr_of_zero_const hB0 S_const (m - 1) hB_le (2 * (k + 1)) (by omega)
                i (by omega)]
      have hsplit_mul : ∀ F : PowerSeries (ZMod 4), constantCoeff F = 0 →
          coeff (m + 1) (compPS F (F ^ 2) * (1 - 2 * F)) =
          coeff (m + 1) (compPS F (F ^ 2)) +
            ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m + 1, 0),
              coeff p.1 (compPS F (F ^ 2)) * coeff p.2 (1 - 2 * F) := by
        intro F hF0
        rw [coeff_mul]
        have hmem : (m + 1, 0) ∈ Finset.antidiagonal (m + 1) := by
          rw [Finset.mem_antidiagonal]; omega
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        have hc0 : coeff 0 (1 - 2 * F) = 1 := by
          rw [coeff_zero_eq_constantCoeff]; simp [hF0]
        rw [hc0, mul_one]
      rw [hsplit_mul B hB0] at hLHS_B
      rw [hsplit_mul S S_const] at hLHS_S
      have htail_eq :
          ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m + 1, 0),
            coeff p.1 (compPS B (B ^ 2)) * coeff p.2 (1 - 2 * B) =
          ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m + 1, 0),
            coeff p.1 (compPS S (S ^ 2)) * coeff p.2 (1 - 2 * S) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        rcases hp with ⟨hne, hadd⟩
        have hp1_le : p.1 ≤ m := by
          by_contra hgt
          apply hne; ext <;> omega
        by_cases hp1_lt : p.1 < 2
        · rcases (show p.1 = 0 ∨ p.1 = 1 by omega) with h0 | h1
          · rw [h0, (compPS_sq_zero_one hB0).1, (compPS_sq_zero_one S_const).1,
              zero_mul, zero_mul]
          · rw [h1, (compPS_sq_zero_one hB0).2, (compPS_sq_zero_one S_const).2,
              zero_mul, zero_mul]
        · rw [hcomp_lt p.1 hp1_le]
          congr 1
          rw [map_sub, map_sub, show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_C_mul,
            hB_le p.2 (by omega)]
      have hsplit_comp : ∀ F : PowerSeries (ZMod 4), constantCoeff F = 0 → coeff 1 F = 1 →
          coeff (m + 1) (compPS F (F ^ 2)) =
          2 * coeff m F +
            (∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (1, m)).erase (m, 1),
              coeff p.1 F * coeff p.2 F) +
            ∑ k ∈ Finset.Ico 2 (m + 2), coeff k F * coeff (m + 1) ((F ^ 2) ^ k) := by
        intro F hF0 hF1
        rw [compPS, coeff_mk]
        have hrange : Finset.range (m + 2) = {0, 1} ∪ Finset.Ico 2 (m + 2) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ico]
          omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (m + 2)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
          omega
        rw [hrange, Finset.sum_union hdisj, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
        rw [coeff_zero_eq_constantCoeff, hF0, zero_mul, zero_add, hF1, one_mul, pow_one,
          sq, coeff_mul]
        have hmem1 : (1, m) ∈ Finset.antidiagonal (m + 1) := by
          rw [Finset.mem_antidiagonal]; omega
        have hmem2 : (m, 1) ∈ (Finset.antidiagonal (m + 1)).erase (1, m) := by
          rw [Finset.mem_erase, Finset.mem_antidiagonal]
          refine ⟨?_, by omega⟩
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
        rw [hF1, one_mul, mul_one]
        ring
      rw [hsplit_comp B hB0 hB1] at hLHS_B
      rw [hsplit_comp S S_const S_one] at hLHS_S
      have hsq_rest :
          ∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (1, m)).erase (m, 1),
            coeff p.1 B * coeff p.2 B =
          ∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (1, m)).erase (m, 1),
            coeff p.1 S * coeff p.2 S := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hp
        rcases hp with ⟨hne2, hne1, hadd⟩
        by_cases hp1 : p.1 = 0
        · rw [hp1, coeff_zero_eq_constantCoeff, hB0, S_const, zero_mul, zero_mul]
        · by_cases hp2 : p.2 = 0
          · rw [hp2, coeff_zero_eq_constantCoeff, hB0, S_const, mul_zero, mul_zero]
          · have hp1_ne1 : p.1 ≠ 1 := by
              intro h; apply hne1; ext <;> omega
            have hp2_ne1 : p.2 ≠ 1 := by
              intro h; apply hne2; ext <;> omega
            rw [hB_le p.1 (by omega), hB_le p.2 (by omega)]
      have hico_eq :
          ∑ k ∈ Finset.Ico 2 (m + 2), coeff k B * coeff (m + 1) ((B ^ 2) ^ k) =
          ∑ k ∈ Finset.Ico 2 (m + 2), coeff k S * coeff (m + 1) ((S ^ 2) ^ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [← pow_mul, ← pow_mul]
        by_cases hbig : m + 1 < 2 * k
        · rw [coeff_pow_eq_zero_of_lt hB0 (2 * k) (m + 1) hbig,
            coeff_pow_eq_zero_of_lt S_const (2 * k) (m + 1) hbig, mul_zero, mul_zero]
        · rw [hB_le k (by omega),
            coeff_pow_congr_of_zero_const hB0 S_const (m - 1) hB_le (2 * k) (by omega)
              (m + 1) (by omega)]
      rw [htail_eq, hsq_rest, hico_eq] at hLHS_B
      have hsub := congrArg₂ (· - ·) hLHS_B hLHS_S
      have hLHS_simp :
          ((2 * coeff m B +
              ∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (1, m)).erase (m, 1),
                coeff p.1 S * coeff p.2 S +
              ∑ k ∈ Finset.Ico 2 (m + 2), coeff k S * coeff (m + 1) ((S ^ 2) ^ k)) +
            ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m + 1, 0),
              coeff p.1 (compPS S (S ^ 2)) * coeff p.2 (1 - 2 * S)) -
          ((2 * coeff m S +
              ∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (1, m)).erase (m, 1),
                coeff p.1 S * coeff p.2 S +
              ∑ k ∈ Finset.Ico 2 (m + 2), coeff k S * coeff (m + 1) ((S ^ 2) ^ k)) +
            ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (m + 1, 0),
              coeff p.1 (compPS S (S ^ 2)) * coeff p.2 (1 - 2 * S)) =
          2 * (coeff m B - coeff m S) := by ring
      rw [hLHS_simp] at hsub
      have hzero : coeff m B - coeff m S = 0 := by
        have h2 : 2 * (coeff m B - coeff m S) - (coeff m B - coeff m S) = coeff m B - coeff m S := by ring
        rw [← h2, hsub, sub_self]
      exact sub_eq_zero.mp hzero

private theorem solution_proof :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 0 →
      PowerSeries.coeff 1 A = 1 →
      compPS A (A ^ 2) * (1 - 2 * A) = PowerSeries.X * A →
      ∀ n : ℕ, 2 ≤ n →
        ((PowerSeries.coeff n A : ℤ) : ZMod 4) =
          if ∃ k : ℕ, n = 2 ^ k + 1 then 2 else 0 := by
  intro A hA0 hA1 hAeq n hn
  set φ := Int.castRingHom (ZMod 4)
  set B : PowerSeries (ZMod 4) := PowerSeries.map φ A
  have hB0 : constantCoeff B = 0 := by
    rw [show B = PowerSeries.map φ A from rfl, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hA0, map_zero]
  have hB1 : coeff 1 B = 1 := by
    rw [show B = PowerSeries.map φ A from rfl, coeff_map, hA1, map_one]
  have hBeq : compPS B (B ^ 2) * (1 - 2 * B) = X * B := by
    have h := congrArg (PowerSeries.map φ) hAeq
    simp only [map_mul, map_sub, map_one, map_ofNat, map_compPS, map_pow, PowerSeries.map_X] at h
    exact h
  have hBS : B = S := unique_solution_zmod4 B hB0 hB1 hBeq
  have hcn := congrArg (coeff n) hBS
  rw [show B = PowerSeries.map φ A from rfl, coeff_map, S, coeff_mk] at hcn
  have hne1 : n ≠ 1 := by omega
  simp only [hne1, ↓reduceIte] at hcn
  exact hcn

end

end OMA.S_oeis_a372527

theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main :=
  OMA.S_oeis_a372527.solution_proof
