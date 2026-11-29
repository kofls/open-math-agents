import OMAStatements.S_oeis_a389476
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_oeis_a389476

open PowerSeries
open scoped PowerSeries

/-!
Proof of Paul D. Hanna's conjecture for OEIS A389476:
If `A ∈ ℤ⟦X⟧` satisfies `A(0) = 0`, `[x]A = 1`, and `A(x - A(x)^2 / (1 - A(x))^2) = x`,
then `a(n)` is odd iff `n = 3 * 2^m - 2` or `n = 4 * 2^m - 2` for some `m ≥ 0`.

Proof over `(ZMod 2)⟦X⟧`:
1. Let `S ∈ (ZMod 2)⟦X⟧` be the characteristic series of `{3*2^m - 2, 4*2^m - 2 : m ≥ 0}`.
   Since `3*2^(m+1) - 2 = 2*(3*2^m - 2) + 2` and `4*2^(m+1) - 2 = 2*(4*2^m - 2) + 2`,
   and in characteristic 2 `S^2 = subst (X^2) S`, we have the exact identity
     `S = X + X^2 * (1 + S^2)`.
2. Squaring gives `S^2 = X^2 + X^4 * (1 + S^4)`.
3. Setting `Y = X + S^2 * (1 + S^2)⁻¹`, a 3-line algebraic calculation in characteristic 2
   shows `Y + Y^2 * (1 + X^2) = X`.
4. Substituting `Y` into `S = X + X^2 * (1 + S^2)` gives `U = Y + Y^2 * (1 + U^2)`
   for `U = subst Y S`. Comparing with `X = Y + Y^2 * (1 + X^2)` yields
   `U + X = Y^2 * (U + X)^2`, which forces `U = X` since `Y(0) = 0`.
   Thus `subst (X - S^2 * Ring.inverse ((1 - S)^2)) S = X` in `(ZMod 2)⟦X⟧`.
5. Reducing the defining equation of `A` mod 2 gives the exact same equation for `Ā`.
   Since solutions to `subst (X - F^2 * Ring.inverse ((1 - F)^2)) F = X` with `F(0) = 0`
   and `[x]F = 1` are unique over any commutative ring (by strong induction on the
   coefficient index), `Ā = S`, proving the parity characterization.
-/

private def isA027383 (n : ℕ) : Prop :=
  ∃ m : ℕ, n = 3 * 2 ^ m - 2 ∨ n = 4 * 2 ^ m - 2

private lemma isA027383_zero : ¬ isA027383 0 := by
  rintro ⟨m, h | h⟩ <;>
  · have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

private lemma isA027383_one : isA027383 1 :=
  ⟨0, Or.inl (by norm_num)⟩

private lemma isA027383_two : isA027383 2 :=
  ⟨0, Or.inr (by norm_num)⟩

private lemma isA027383_odd_gt_one {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) : ¬ isA027383 n := by
  rintro ⟨m, h | h⟩
  · cases m with
    | zero => omega
    | succ m =>
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
  · cases m with
    | zero => omega
    | succ m =>
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega

private lemma isA027383_even_ge_four (k : ℕ) (hk : 1 ≤ k) :
    isA027383 (2 * k + 2) ↔ isA027383 k := by
  constructor
  · rintro ⟨m, h | h⟩
    · cases m with
      | zero => omega
      | succ m =>
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        exact ⟨m, Or.inl (by omega)⟩
    · cases m with
      | zero => omega
      | succ m =>
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        exact ⟨m, Or.inr (by omega)⟩
  · rintro ⟨m, h | h⟩
    · refine ⟨m + 1, Or.inl ?_⟩
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
    · refine ⟨m + 1, Or.inr ?_⟩
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega

private noncomputable def S : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => by
    classical exact if isA027383 n then 1 else 0

private lemma coeff_S (n : ℕ) :
    PowerSeries.coeff n S = by classical exact if isA027383 n then 1 else 0 := by
  simp [S]

private lemma S_const : PowerSeries.constantCoeff S = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_S]
  simp [isA027383_zero]

private lemma S_coeff_one : PowerSeries.coeff 1 S = 1 := by
  rw [coeff_S]
  simp [isA027383_one]

private lemma char2_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  ext n
  rw [map_add, map_zero]
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this _

private lemma char2_sub_eq_add (f g : PowerSeries (ZMod 2)) : f - g = f + g := by
  rw [sub_eq_add_neg]
  have hneg : -g = g := by
    have := char2_add_self g
    exact eq_neg_of_add_eq_zero_left this |>.symm
  rw [hneg]

private lemma coeff_sq_char2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    set k := n / 2
    have hnk : n = k + k := by omega
    -- Pair (a, b) with (b, a) for a ≠ b; only (k, k) survives in ZMod 2!
    have hpair :
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
        PowerSeries.coeff k f * PowerSeries.coeff k f := by
      have hmem : (k, k) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]; omega
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest :
          ∑ p ∈ (Finset.antidiagonal n).erase (k, k),
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
        set t := (Finset.antidiagonal n).erase (k, k)
        set t1 := t.filter (fun p : ℕ × ℕ => p.1 < p.2)
        set t2 := t.filter (fun p : ℕ × ℕ => p.2 < p.1)
        have hunion : t = t1 ∪ t2 := by
          ext ⟨a, b⟩
          simp only [t, t1, t2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_antidiagonal, Prod.mk.injEq]
          constructor
          · rintro ⟨hne, hab⟩
            by_cases hlt : a < b
            · exact Or.inl ⟨⟨hne, hab⟩, hlt⟩
            · exact Or.inr ⟨⟨hne, hab⟩, by by_contra hle; exact hne (Prod.ext (by omega) (by omega))⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint t1 t2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [t1, t2, Finset.mem_filter] at hp1 hp2
          omega
        have hswap : ∑ p ∈ t2, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
            ∑ p ∈ t1, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [t1, t2, t, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hab ⊢
            exact ⟨⟨fun h => hab.1.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), by omega⟩, hab.2⟩
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.2 heq.1
          · intro ⟨a, b⟩ hab
            refine ⟨(b, a), ?_, rfl⟩
            simp only [t1, t2, t, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hab ⊢
            exact ⟨⟨fun h => hab.1.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), by omega⟩, hab.2⟩
          · intro ⟨a, b⟩ _
            exact mul_comm _ _
        rw [hunion, Finset.sum_union hdisj, hswap]
        have : ∀ x : ZMod 2, x + x = 0 := by decide
        exact this _
      rw [hrest, add_zero]
    rw [hpair, hsq]
  · rw [if_neg hn]
    set t := Finset.antidiagonal n
    set t1 := t.filter (fun p : ℕ × ℕ => p.1 < p.2)
    set t2 := t.filter (fun p : ℕ × ℕ => p.2 < p.1)
    have hunion : t = t1 ∪ t2 := by
      ext ⟨a, b⟩
      simp only [t, t1, t2, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
      constructor
      · intro hab
        by_cases hlt : a < b
        · exact Or.inl ⟨hab, hlt⟩
        · exact Or.inr ⟨hab, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint t1 t2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [t1, t2, Finset.mem_filter] at hp1 hp2
      omega
    have hswap : ∑ p ∈ t2, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
        ∑ p ∈ t1, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [t1, t2, t, Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
        exact ⟨by omega, hab.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro ⟨a, b⟩ hab
        refine ⟨(b, a), ?_, rfl⟩
        simp only [t1, t2, t, Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
        exact ⟨by omega, hab.2⟩
      · intro ⟨a, b⟩ _
        exact mul_comm _ _
    rw [hunion, Finset.sum_union hdisj, hswap]
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this _

private lemma S_functional_eq : S = X + X ^ 2 * (1 + S ^ 2) := by
  ext n
  rw [map_add, mul_add, mul_one, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hX2S2 : PowerSeries.coeff n (X ^ 2 * S ^ 2) =
      if 2 ≤ n then PowerSeries.coeff (n - 2) (S ^ 2) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
  rw [hX2S2, coeff_S]
  rcases n with _ | _ | _ | n
  · simp [isA027383_zero]
  · simp [isA027383_one]
  · simp [isA027383_two, coeff_sq_char2, S_const]
  · have hge3 : 3 ≤ n + 3 := by omega
    have hge2 : 2 ≤ n + 3 := by omega
    have hne1 : n + 3 ≠ 1 := by omega
    have hne2 : n + 3 ≠ 2 := by omega
    simp only [hne1, hne2, hge2, ↓reduceIte, zero_add]
    rw [show n + 1 + 1 + 1 - 2 = n + 1 by omega, coeff_sq_char2, coeff_S]
    by_cases hpar : (n + 1) % 2 = 0
    · rw [if_pos hpar]
      set k := (n + 1) / 2
      have hk1 : 1 ≤ k := by omega
      have hn_eq : n + 1 + 1 + 1 = 2 * k + 2 := by omega
      rw [hn_eq]
      by_cases hkA : isA027383 k
      · rw [if_pos ((isA027383_even_ge_four k hk1).mpr hkA), if_pos hkA]
      · rw [if_neg (fun h => hkA ((isA027383_even_ge_four k hk1).mp h)), if_neg hkA]
    · rw [if_neg hpar]
      have hodd : (n + 1 + 1 + 1) % 2 = 1 := by omega
      rw [if_neg (isA027383_odd_gt_one (by omega) hodd)]

private lemma one_add_sq_isUnit (f : PowerSeries (ZMod 2)) (hf : PowerSeries.constantCoeff f = 0) :
    IsUnit (1 + f ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [hf]

private lemma char2_alg_identity {R : Type*} [CommRing R]
    (hchar : ∀ a : R, a + a = 0)
    (x s inv : R)
    (hmul : (1 + s ^ 2) * inv = 1)
    (hS2 : s ^ 2 = x ^ 2 + x ^ 4 * (1 + s ^ 4)) :
    (1 + s ^ 4) * ((x + s ^ 2 * inv) + (x + s ^ 2 * inv) ^ 2 * (1 + x ^ 2) + x) = 0 := by
  have hsq : ∀ a b : R, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    have : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    rw [this, hchar, add_zero]
  have h14 : 1 + s ^ 4 = (1 + s ^ 2) * (1 + s ^ 2) := by
    rw [← sq, hsq]; ring
  have hinv2 : (1 + s ^ 4) * inv ^ 2 = 1 := by
    rw [h14, ← sq, ← mul_pow, hmul, one_pow]
  have hS2_inv : (1 + s ^ 4) * (s ^ 2 * inv) = s ^ 2 * (1 + s ^ 2) := by
    calc (1 + s ^ 4) * (s ^ 2 * inv)
        = s ^ 2 * (1 + s ^ 2) * ((1 + s ^ 2) * inv) := by rw [h14]; ring
      _ = s ^ 2 * (1 + s ^ 2) := by rw [hmul, mul_one]
  have hS4_inv : (1 + s ^ 4) * (s ^ 4 * inv ^ 2) = s ^ 4 := by
    calc (1 + s ^ 4) * (s ^ 4 * inv ^ 2)
        = s ^ 4 * ((1 + s ^ 4) * inv ^ 2) := by ring
      _ = s ^ 4 := by rw [hinv2, mul_one]
  have hyx : (x + s ^ 2 * inv) + x = s ^ 2 * inv := by
    calc x + s ^ 2 * inv + x = (x + x) + s ^ 2 * inv := by ring
      _ = s ^ 2 * inv := by rw [hchar, zero_add]
  have hy2 : (x + s ^ 2 * inv) ^ 2 = x ^ 2 + s ^ 4 * inv ^ 2 := by
    rw [hsq, mul_pow]; ring
  calc (1 + s ^ 4) * ((x + s ^ 2 * inv) + (x + s ^ 2 * inv) ^ 2 * (1 + x ^ 2) + x)
      = (1 + s ^ 4) * ((x + s ^ 2 * inv) + x) + (1 + s ^ 4) * ((x + s ^ 2 * inv) ^ 2 * (1 + x ^ 2)) := by ring
    _ = (1 + s ^ 4) * (s ^ 2 * inv) +
        (1 + s ^ 4) * (x ^ 2 * (1 + x ^ 2)) +
        ((1 + s ^ 4) * (s ^ 4 * inv ^ 2)) * (1 + x ^ 2) := by rw [hyx, hy2]; ring
    _ = s ^ 2 * (1 + s ^ 2) + (1 + s ^ 4) * (x ^ 2 * (1 + x ^ 2)) + s ^ 4 * (1 + x ^ 2) := by
        rw [hS2_inv, hS4_inv]
    _ = (s ^ 2 + (x ^ 2 + x ^ 4 * (1 + s ^ 4))) + (s ^ 4 + s ^ 4) + (x ^ 2 * s ^ 4 + x ^ 2 * s ^ 4) := by ring
    _ = (s ^ 2 + s ^ 2) + 0 + 0 := by rw [← hS2, hchar (s ^ 4), hchar (x ^ 2 * s ^ 4)]
    _ = 0 := by rw [hchar, add_zero, add_zero]

private lemma S_satisfies_inv_eq :
    PowerSeries.subst (X - S ^ 2 * Ring.inverse ((1 - S) ^ 2)) S = X := by
  have h1sub : (1 - S) ^ 2 = 1 + S ^ 2 := by
    rw [char2_sub_eq_add]
    have hsq : (1 + S) ^ 2 = 1 + (S + S) + S ^ 2 := by ring
    rw [hsq, char2_add_self, add_zero]
  set inv := Ring.inverse (1 + S ^ 2)
  have hunit : IsUnit (1 + S ^ 2) := one_add_sq_isUnit S S_const
  have hmul_inv : (1 + S ^ 2) * inv = 1 := Ring.mul_inverse_cancel _ hunit
  set Y : PowerSeries (ZMod 2) := X + S ^ 2 * inv
  have hY_eq : X - S ^ 2 * Ring.inverse ((1 - S) ^ 2) = Y := by
    rw [char2_sub_eq_add, h1sub]
  rw [hY_eq]
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, S_const]
  have hsq_add : ∀ a b : PowerSeries (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    have : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    rw [this, char2_add_self, add_zero]
  have hS_sq : S ^ 2 = X ^ 2 + X ^ 4 * (1 + S ^ 4) := by
    have h := congrArg (fun p : PowerSeries (ZMod 2) => p ^ 2) S_functional_eq
    rw [hsq_add, mul_pow, hsq_add] at h
    have hX4 : (X ^ 2 : PowerSeries (ZMod 2)) ^ 2 = X ^ 4 := by ring
    have hS4 : (S ^ 2 : PowerSeries (ZMod 2)) ^ 2 = S ^ 4 := by ring
    rw [hX4, hS4, one_pow] at h
    exact h
  have hYX : Y + Y ^ 2 * (1 + X ^ 2) = X := by
    have hmul_eq : (1 + S ^ 4) * (Y + Y ^ 2 * (1 + X ^ 2) + X) = 0 :=
      char2_alg_identity char2_add_self X S inv hmul_inv hS_sq
    have h14_unit : IsUnit (1 + S ^ 4) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [S_const]
    have hzero : Y + Y ^ 2 * (1 + X ^ 2) + X = 0 :=
      (h14_unit.mul_right_eq_zero).mp hmul_eq
    calc Y + Y ^ 2 * (1 + X ^ 2)
        = (Y + Y ^ 2 * (1 + X ^ 2) + X) + X := by
            conv_rhs => rw [add_assoc, char2_add_self, add_zero]
      _ = X := by rw [hzero, zero_add]
  -- Now let U = subst Y S; both U and X satisfy F = Y + Y^2 * (1 + F^2)
  set U := PowerSeries.subst Y S
  have hY_dom : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hY0
  have hU_eq : U = Y + Y ^ 2 * (1 + U ^ 2) := by
    have h := congrArg (PowerSeries.subst Y) S_functional_eq
    have h1 : PowerSeries.subst Y (1 : PowerSeries (ZMod 2)) = 1 := by
      simpa using PowerSeries.subst_C (a := Y) (1 : ZMod 2)
    simpa [U, PowerSeries.subst_add hY_dom, PowerSeries.subst_mul hY_dom,
      PowerSeries.subst_pow hY_dom, PowerSeries.subst_X hY_dom, h1] using h
  have hdiff : U + X = Y ^ 2 * (U + X) ^ 2 := by
    calc U + X
        = (Y + Y ^ 2 * (1 + U ^ 2)) + (Y + Y ^ 2 * (1 + X ^ 2)) := by
            conv_lhs => rw [hU_eq, ← hYX]
      _ = (Y + Y) + (Y ^ 2 + Y ^ 2) + Y ^ 2 * (U ^ 2 + X ^ 2) := by ring
      _ = Y ^ 2 * (U + X) ^ 2 := by
            rw [char2_add_self Y, char2_add_self (Y ^ 2), hsq_add U X, zero_add, zero_add]
  -- Since Y(0) = 0, Y^2 has coeff 0 = coeff 1 = 0, so D = Y^2 * D^2 forces D = 0
  have hzero : U + X = 0 := by
    set D := U + X
    have hD_coeff : ∀ n : ℕ, PowerSeries.coeff n D = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rw [hdiff, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : a = 0
        · subst ha
          have : PowerSeries.coeff 0 (Y ^ 2) = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hY0]; simp
          rw [this, zero_mul]
        · have hb_lt : b < n := by omega
          have hDb : PowerSeries.coeff b (D ^ 2) = 0 := by
            rw [coeff_sq_char2]
            split_ifs with hpar
            · exact ih (b / 2) (by omega)
            · rfl
          rw [hDb, mul_zero]
    ext n
    exact hD_coeff n
  calc U = (U + X) + X := by conv_rhs => rw [add_assoc, char2_add_self, add_zero]
    _ = X := by rw [hzero, zero_add]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] (G : PowerSeries R)
    (hG0 : PowerSeries.constantCoeff G = 0) :
    ∀ m a, a < m → PowerSeries.coeff a (G ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro a ha; omega
  | succ m ihm =>
    intro a ha
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : v = 0
    · subst hv
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero]
    · rw [ihm u (by omega), zero_mul]

private lemma coeff_subst_range {R : Type*} [CommRing R] (G F : PowerSeries R)
    (hG0 : PowerSeries.constantCoeff G = 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst G F) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d F * PowerSeries.coeff n (G ^ d) := by
  have hdom : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  rw [PowerSeries.coeff_subst' hdom F n, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt G hG0 d n (by omega), mul_zero])

/-- Coefficient extraction for `subst G F` when `G(0) = 0`, `[x]G = 1`, `F(0) = 0`:
    if `F₁, F₂` agree below `n` and `G₁, G₂` agree on `≤ n`, then `[x^n] subst G F` splits cleanly. -/
private lemma coeff_subst_eq_of_lt {R : Type*} [CommRing R]
    (F₁ F₂ G₁ G₂ : PowerSeries R)
    (hG₁0 : PowerSeries.constantCoeff G₁ = 0) (hG₂0 : PowerSeries.constantCoeff G₂ = 0)
    (hG₁1 : PowerSeries.coeff 1 G₁ = 1) (hG₂1 : PowerSeries.coeff 1 G₂ = 1)
    (n : ℕ) (hn : 1 ≤ n)
    (hF : ∀ k < n, PowerSeries.coeff k F₁ = PowerSeries.coeff k F₂)
    (hG : ∀ k ≤ n, PowerSeries.coeff k G₁ = PowerSeries.coeff k G₂) :
    PowerSeries.coeff n (PowerSeries.subst G₁ F₁) - PowerSeries.coeff n F₁ =
    PowerSeries.coeff n (PowerSeries.subst G₂ F₂) - PowerSeries.coeff n F₂ := by
  rw [coeff_subst_range G₁ F₁ hG₁0 n, coeff_subst_range G₂ F₂ hG₂0 n]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hpow_n : ∀ G : PowerSeries R, PowerSeries.constantCoeff G = 0 →
      PowerSeries.coeff 1 G = 1 → PowerSeries.coeff n (G ^ n) = 1 := by
    intro G hG0 hG1
    clear * - hG0 hG1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      have hmem : (k, 1) ∈ Finset.antidiagonal (k + 1) := by
        rw [Finset.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ p ∈ (Finset.antidiagonal (k + 1)).erase (k, 1),
          PowerSeries.coeff p.1 (G ^ k) * PowerSeries.coeff p.2 G = 0 := by
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
        simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hab
        by_cases hb0 : b = 0
        · subst hb0
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero]
        · have ha_lt : a < k := by
            by_contra hge
            exact hab.1 (Prod.ext (by omega) (by omega))
          rw [coeff_pow_eq_zero_of_lt G hG0 k a ha_lt, zero_mul]
      rw [hrest, add_zero, ih, hG1, mul_one]
  rw [hpow_n G₁ hG₁0 hG₁1, hpow_n G₂ hG₂0 hG₂1, mul_one, mul_one,
    add_sub_cancel_right, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hF k hk]
  congr 1
  have hpow_eq : ∀ m j, j ≤ n → PowerSeries.coeff j (G₁ ^ m) = PowerSeries.coeff j (G₂ ^ m) := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ihm =>
      intro j hj
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [ihm a (by omega), hG b (by omega)]
  exact hpow_eq k n le_rfl

private lemma coeff_inverse_eq_of_le {R : Type*} [CommRing R]
    (U₁ U₂ : PowerSeries R) (hU₁ : IsUnit U₁) (hU₂ : IsUnit U₂) (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k U₁ = PowerSeries.coeff k U₂) :
    ∀ k ≤ n, PowerSeries.coeff k (Ring.inverse U₁) = PowerSeries.coeff k (Ring.inverse U₂) := by
  have hinv1 := Ring.mul_inverse_cancel U₁ hU₁
  have hinv2 := Ring.mul_inverse_cancel U₂ hU₂
  have hc1 : IsUnit (PowerSeries.constantCoeff U₁) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hU₁
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hmul := congrArg (PowerSeries.coeff k) (hinv1.trans hinv2.symm)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hmem : (0, k) ∈ Finset.antidiagonal k := by rw [Finset.mem_antidiagonal]; simp
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hmul
    have hrest :
        ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff p.1 U₁ * PowerSeries.coeff p.2 (Ring.inverse U₁) =
        ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff p.1 U₂ * PowerSeries.coeff p.2 (Ring.inverse U₂) := by
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hab
      have hb_lt : b < k := by
        by_contra hge
        exact hab.1 (Prod.ext (by omega) (by omega))
      rw [h a (by omega), ih b hb_lt (by omega)]
    rw [hrest] at hmul
    have hlead := add_right_cancel hmul
    rw [← h 0 (by omega)] at hlead
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hlead
    exact hc1.mul_left_cancel hlead

private lemma unique_solution_char2 (F : PowerSeries (ZMod 2))
    (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : PowerSeries.coeff 1 F = 1)
    (hFeq : PowerSeries.subst (X - F ^ 2 * Ring.inverse ((1 - F) ^ 2)) F = X) :
    F = S := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n F = PowerSeries.coeff n S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, S_const]
      · rw [hF1, S_coeff_one]
      · set m := n + 2
        set G₁ := X - F ^ 2 * Ring.inverse ((1 - F) ^ 2)
        set G₂ := X - S ^ 2 * Ring.inverse ((1 - S) ^ 2)
        have hU₁ : IsUnit ((1 - F) ^ 2) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hF0]
        have hU₂ : IsUnit ((1 - S) ^ 2) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]; simp [S_const]
        have hG₁0 : PowerSeries.constantCoeff G₁ = 0 := by simp [G₁, hF0]
        have hG₂0 : PowerSeries.constantCoeff G₂ = 0 := by simp [G₂, S_const]
        have hF2_lt : ∀ k ≤ m, PowerSeries.coeff k (F ^ 2) = PowerSeries.coeff k (S ^ 2) := by
          intro k hk
          rw [coeff_sq_char2, coeff_sq_char2]
          split_ifs with hpar
          · exact ih (k / 2) (by omega)
          · rfl
        have hU_lt : ∀ k ≤ m, PowerSeries.coeff k ((1 - F) ^ 2) = PowerSeries.coeff k ((1 - S) ^ 2) := by
          intro k hk
          have h1 : (1 - F) ^ 2 = 1 + F ^ 2 := by
            rw [char2_sub_eq_add]
            have : (1 + F) ^ 2 = 1 + (F + F) + F ^ 2 := by ring
            rw [this, char2_add_self, add_zero]
          have h2 : (1 - S) ^ 2 = 1 + S ^ 2 := by
            rw [char2_sub_eq_add]
            have : (1 + S) ^ 2 = 1 + (S + S) + S ^ 2 := by ring
            rw [this, char2_add_self, add_zero]
          rw [h1, h2, map_add, map_add, hF2_lt k hk]
        have hinv_lt := coeff_inverse_eq_of_le _ _ hU₁ hU₂ m hU_lt
        have hG_eq : ∀ k ≤ m, PowerSeries.coeff k G₁ = PowerSeries.coeff k G₂ := by
          intro k hk
          dsimp [G₁, G₂]
          rw [map_sub, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          congr 1
          refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
          rw [Finset.mem_antidiagonal] at hab
          rw [hF2_lt a (by omega), hinv_lt b (by omega)]
        have hG₁1 : PowerSeries.coeff 1 G₁ = 1 := by
          dsimp [G₁]
          rw [map_sub, PowerSeries.coeff_X, if_pos rfl, PowerSeries.coeff_mul]
          have h0 : ∑ p ∈ Finset.antidiagonal 1,
              PowerSeries.coeff p.1 (F ^ 2) * PowerSeries.coeff p.2 (Ring.inverse ((1 - F) ^ 2)) = 0 := by
            refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
            rw [Finset.mem_antidiagonal] at hab
            have hF2a : PowerSeries.coeff a (F ^ 2) = 0 := by
              rw [coeff_sq_char2]
              split_ifs with hpar
              · have ha0 : a = 0 := by omega
                subst ha0
                simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hF0
              · rfl
            rw [hF2a, zero_mul]
          rw [h0, sub_zero]
        have hG₂1 : PowerSeries.coeff 1 G₂ = 1 := by
          rw [← hG_eq 1 (by omega), hG₁1]
        have hdiff := coeff_subst_eq_of_lt F S G₁ G₂ hG₁0 hG₂0 hG₁1 hG₂1 m (by omega) ih hG_eq
        rw [hFeq, S_satisfies_inv_eq] at hdiff
        exact sub_right_inj.mp hdiff
  ext n
  exact hcoeff n

private theorem solution_proof :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 0 →
      PowerSeries.coeff 1 A = 1 →
      PowerSeries.subst (PowerSeries.X - A ^ 2 * Ring.inverse ((1 - A) ^ 2)) A = PowerSeries.X →
      ∀ n : ℕ, 1 ≤ n →
        (Odd (PowerSeries.coeff n A) ↔ ∃ m : ℕ, n = 3 * 2 ^ m - 2 ∨ n = 4 * 2 ^ m - 2) := by
  intro A hA0 hA1 hAeq n _
  set φ := Int.castRingHom (ZMod 2)
  set F : PowerSeries (ZMod 2) := PowerSeries.map φ A
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    rw [show F = PowerSeries.map φ A from rfl, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0, map_zero]
  have hF1 : PowerSeries.coeff 1 F = 1 := by
    simp [F, hA1]
  have hU_A : IsUnit ((1 - A) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hA0]
  have hinv_map : PowerSeries.map φ (Ring.inverse ((1 - A) ^ 2)) = Ring.inverse ((1 - F) ^ 2) := by
    have hmul : PowerSeries.map φ ((1 - A) ^ 2) * PowerSeries.map φ (Ring.inverse ((1 - A) ^ 2)) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hU_A, map_one]
    have hmap_eq : PowerSeries.map φ ((1 - A) ^ 2) = (1 - F) ^ 2 := by
      simp [F]
    rw [hmap_eq] at hmul
    have hU_F : IsUnit ((1 - F) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hF0]
    exact hU_F.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ hU_F).symm)
  set G_A := PowerSeries.X - A ^ 2 * Ring.inverse ((1 - A) ^ 2)
  have hGA0 : PowerSeries.constantCoeff G_A = 0 := by
    simp [G_A, hA0]
  have hG_map : PowerSeries.map φ G_A = PowerSeries.X - F ^ 2 * Ring.inverse ((1 - F) ^ 2) := by
    simp [G_A, F, hinv_map]
  have hFeq : PowerSeries.subst (PowerSeries.X - F ^ 2 * Ring.inverse ((1 - F) ^ 2)) F = PowerSeries.X := by
    have h := congrArg (PowerSeries.map φ) hAeq
    have hcomm : PowerSeries.map φ (PowerSeries.subst G_A A) =
        PowerSeries.subst (PowerSeries.map φ G_A) (PowerSeries.map φ A) := by
      ext k
      have hGA0' : PowerSeries.constantCoeff (PowerSeries.map φ G_A) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hGA0, map_zero]
      rw [PowerSeries.coeff_map, coeff_subst_range G_A A hGA0 k,
        coeff_subst_range (PowerSeries.map φ G_A) (PowerSeries.map φ A) hGA0' k]
      simp only [map_sum, map_mul, PowerSeries.coeff_map, ← map_pow]
    rw [hcomm, hG_map] at h
    simpa [F] using h
  have hFS : F = S := unique_solution_char2 F hF0 hF1 hFeq
  have hcn : φ (PowerSeries.coeff n A) = PowerSeries.coeff n S := by
    have := congrArg (PowerSeries.coeff n) hFS
    simpa [F] using this
  rw [coeff_S] at hcn
  change Odd (PowerSeries.coeff n A) ↔ isA027383 n
  have hodd_iff : Odd (PowerSeries.coeff n A) ↔ φ (PowerSeries.coeff n A) = 1 := by
    constructor
    · rintro ⟨t, ht⟩
      rw [ht]
      simp only [φ, Int.coe_castRingHom]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_mul, zero_add]
    · intro h1
      rcases Int.even_or_odd (PowerSeries.coeff n A) with ⟨t, ht⟩ | hodd
      · exfalso
        rw [ht] at h1
        simp only [φ, Int.coe_castRingHom] at h1
        push_cast at h1
        have : ∀ x : ZMod 2, x + x = 0 := by decide
        rw [this] at h1
        exact absurd h1 (by decide)
      · exact hodd
  rw [hodd_iff, hcn]
  by_cases hA : isA027383 n
  · simp [hA]
  · simp [hA]

end OMA.S_oeis_a389476

theorem OMA.solution : type_of% @OMA.S_oeis_a389476.main :=
  OMA.S_oeis_a389476.solution_proof
