import OMAStatements.S_oeis_a363308

namespace OMA.S_oeis_a363308

open PowerSeries
open scoped PowerSeries

noncomputable section

open Classical

/-! ### Self-contained GF(2) ring so no extra imports are needed -/

private inductive F2 : Type
  | zero : F2
  | one : F2
  deriving DecidableEq

private def F2.add : F2 → F2 → F2
  | .zero, y => y
  | .one, .zero => .one
  | .one, .one => .zero

private def F2.mul : F2 → F2 → F2
  | .one, y => y
  | .zero, _ => .zero

private instance : Zero F2 := ⟨.zero⟩
private instance : One F2 := ⟨.one⟩
private instance : Add F2 := ⟨F2.add⟩
private instance : Mul F2 := ⟨F2.mul⟩
private instance : Neg F2 := ⟨id⟩
private instance : Sub F2 := ⟨F2.add⟩

private instance : CommRing F2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl

private lemma F2.add_self (x : F2) : x + x = 0 := by
  cases x <;> rfl

private lemma F2.mul_self (x : F2) : x * x = x := by
  cases x <;> rfl

private lemma F2.two_eq_zero : (2 : F2) = 0 := rfl

private lemma F2.one_ne_zero : (1 : F2) ≠ 0 := by
  intro h; cases h

private def intToF2 : ℤ →+* F2 where
  toFun z := if z % 2 = 0 then 0 else 1
  map_one' := by decide
  map_zero' := by decide
  map_mul' := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rw [Int.mul_emod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  map_add' := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rw [Int.add_emod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, F2.add_self]

private lemma odd_iff_intToF2_eq_one (z : ℤ) : Odd z ↔ intToF2 z = 1 := by
  change Odd z ↔ (if z % 2 = 0 then (0 : F2) else 1) = 1
  constructor
  · rintro ⟨k, rfl⟩
    have h : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [h]
  · intro h
    by_cases h0 : z % 2 = 0
    · simp [h0, F2.one_ne_zero.symm] at h
    · exact ⟨z / 2, by omega⟩

/-! ### Characteristic 2 PowerSeries lemmas -/

private lemma ps_add_self (f : F2⟦X⟧) : f + f = 0 := by
  ext n; rw [map_add, map_zero]; exact F2.add_self _

private lemma ps_sq_add (f g : F2⟦X⟧) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, ps_add_self, add_zero]

private lemma coeff_sq_F2 (f : F2⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) = if n % 2 = 0 then coeff (n / 2) f else 0 := by
  rw [sq, coeff_mul]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    set m := n / 2
    have hmem : (m, m) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem, F2.mul_self]
    set s := (Finset.antidiagonal n).erase (m, m)
    set s1 := s.filter (fun p => p.1 < p.2)
    set s2 := s.filter (fun p => p.2 < p.1)
    have hunion : s = s1 ∪ s2 := by
      ext ⟨a, b⟩
      simp only [s, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq]
      omega
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [s1, s2, Finset.mem_filter] at hp1 hp2
      omega
    have hpair : ∑ p ∈ s2, coeff p.1 f * coeff p.2 f = ∑ p ∈ s1, coeff p.1 f * coeff p.2 f := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s, s1, s2, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal,
          ne_eq, Prod.mk.injEq] at hp ⊢
        omega
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
        simp only [s, s1, s2, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal,
          ne_eq, Prod.mk.injEq] at hq ⊢
        omega
      · intro p _; exact mul_comm _ _
    rw [hunion, Finset.sum_union hdisj, hpair, F2.add_self, add_zero]
  · rw [if_neg hpar]
    set s := Finset.antidiagonal n
    set s1 := s.filter (fun p => p.1 < p.2)
    set s2 := s.filter (fun p => p.2 < p.1)
    have hunion : s = s1 ∪ s2 := by
      ext ⟨a, b⟩
      simp only [s, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [s1, s2, Finset.mem_filter] at hp1 hp2
      omega
    have hpair : ∑ p ∈ s2, coeff p.1 f * coeff p.2 f = ∑ p ∈ s1, coeff p.1 f * coeff p.2 f := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s, s1, s2, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
        omega
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
        simp only [s, s1, s2, Finset.mem_filter, Finset.mem_antidiagonal] at hq ⊢
        omega
      · intro p _; exact mul_comm _ _
    rw [hunion, Finset.sum_union hdisj, hpair, F2.add_self]

/-! ### Uniqueness of `H = 1 + Y * H ^ 2` for `constantCoeff Y = 0` -/

private lemma unique_catalan_eq {R : Type*} [CommRing R] {Y H₁ H₂ : R⟦X⟧}
    (hY0 : constantCoeff Y = 0)
    (h₁ : H₁ = 1 + Y * H₁ ^ 2)
    (h₂ : H₂ = 1 + Y * H₂ ^ 2) : H₁ = H₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h₁, h₂, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, hY0, zero_mul, zero_mul]
    · congr 1
      rw [sq, sq, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_antidiagonal] at hq
      rw [ih q.1 (by omega), ih q.2 (by omega)]

/-! ### Explicit Catalan series mod 2 and the 4-line algebraic identity -/

private def isPow2Sub1 (n : ℕ) : Prop := ∃ k : ℕ, n + 1 = 2 ^ k

private def catF2 : F2⟦X⟧ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

private lemma catF2_eq : catF2 = 1 + X * catF2 ^ 2 := by
  ext n
  rw [map_add]
  rcases n with _ | n
  · rw [catF2, coeff_mk, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff,
      map_mul, constantCoeff_X, zero_mul, add_zero]
    rw [if_pos ⟨0, rfl⟩]
  · rw [coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul, coeff_sq_F2,
      catF2, coeff_mk]
    by_cases hpar : n % 2 = 0
    · rw [if_pos hpar, coeff_mk]
      have hiff : (∃ k : ℕ, n + 1 + 1 = 2 ^ k) ↔ (∃ k : ℕ, n / 2 + 1 = 2 ^ k) := by
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            refine ⟨k, ?_⟩
            rw [pow_succ'] at hk
            omega
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [pow_succ']
          omega
      by_cases h : ∃ k : ℕ, n / 2 + 1 = 2 ^ k
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    · rw [if_neg hpar]
      rw [if_neg]
      rintro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k =>
        rw [pow_succ'] at hk
        omega

private lemma catF2_comp_identity (c : F2⟦X⟧) (hc : c = 1 + X * c ^ 2) :
    subst (X * c ^ 3) c = 1 + X * c := by
  set Y : F2⟦X⟧ := X * c ^ 3
  have hY0 : constantCoeff Y = 0 := by simp [Y]
  have hhasY : HasSubst Y := HasSubst.of_constantCoeff_zero hY0
  have hG : subst Y c = 1 + Y * (subst Y c) ^ 2 := by
    have h := congrArg (subst Y) hc
    rw [subst_add hhasY, subst_mul hhasY, subst_X hhasY, subst_pow hhasY] at h
    have h1 : subst Y (1 : F2⟦X⟧) = 1 := by
      rw [show (1 : F2⟦X⟧) = C 1 from rfl, subst_C]; rfl
    rw [h1] at h
    exact h
  have hxc2 : X * c ^ 2 = c + 1 := by
    calc X * c ^ 2 = (1 + 1) + X * c ^ 2 := by rw [show (1 : F2⟦X⟧) + 1 = 0 from ps_add_self 1, zero_add]
      _ = (1 + X * c ^ 2) + 1 := by ring
      _ = c + 1 := by rw [← hc]
  have hF : (1 + X * c : F2⟦X⟧) = 1 + Y * (1 + X * c) ^ 2 := by
    have hsq : (1 + X * c : F2⟦X⟧) ^ 2 = 1 + X ^ 2 * c ^ 2 := by
      rw [ps_sq_add, one_pow, mul_pow]
    have hYc : Y * (1 + X * c) ^ 2 = X * c := by
      calc Y * (1 + X * c) ^ 2
          = (X * c ^ 3) * (1 + X ^ 2 * c ^ 2) := by rw [hsq]
        _ = (X * c ^ 2) * c + (X * c ^ 2) ^ 2 * (X * c) := by ring
        _ = (c + 1) * c + (c + 1) ^ 2 * (X * c) := by rw [hxc2]
        _ = (c ^ 2 + c) + (c ^ 2 + 1) * (X * c) := by rw [ps_sq_add, one_pow]; ring
        _ = (c ^ 2 + c) + c * (X * c ^ 2) + X * c := by ring
        _ = (c ^ 2 + c) + c * (c + 1) + X * c := by rw [hxc2]
        _ = ((c ^ 2 + c) + (c ^ 2 + c)) + X * c := by ring
        _ = X * c := by rw [ps_add_self, zero_add]
    rw [hYc]
  exact unique_catalan_eq hY0 hG hF

private theorem solution_proof :
    ∀ C : PowerSeries ℤ, C = 1 + PowerSeries.X * C ^ 2 →
      ∀ n : ℕ, (Odd (PowerSeries.coeff n (PowerSeries.subst (PowerSeries.X * C ^ 3) C)) ↔
        n = 0 ∨ ∃ k : ℕ, n = 2 ^ k) := by
  intro C hC n
  set c : F2⟦X⟧ := PowerSeries.map intToF2 C
  have hc : c = 1 + X * c ^ 2 := by
    have h := congrArg (PowerSeries.map intToF2) hC
    rw [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at h
    exact h
  have hc_eq : c = catF2 :=
    unique_catalan_eq (constantCoeff_X (R := F2)) hc catF2_eq
  have hY0 : constantCoeff (X * C ^ 3) = 0 := by simp
  have hmap_subst : PowerSeries.map intToF2 (subst (X * C ^ 3) C) = subst (X * c ^ 3) c := by
    have h1 : PowerSeries.map intToF2 (subst (X * C ^ 3) C) =
        subst (PowerSeries.map intToF2 (X * C ^ 3)) (PowerSeries.map intToF2 C) :=
      PowerSeries.map_subst (HasSubst.of_constantCoeff_zero hY0) C
    have h2 : PowerSeries.map intToF2 (X * C ^ 3) = X * c ^ 3 := by
      rw [map_mul, PowerSeries.map_X, map_pow]
    rw [h1, h2]
  rw [odd_iff_intToF2_eq_one, ← coeff_map, hmap_subst, catF2_comp_identity c hc, hc_eq]
  rcases n with _ | n
  · rw [map_add, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul, add_zero]
    simp
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul,
      catF2, coeff_mk]
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hne, false_or]
    by_cases h : ∃ k : ℕ, n + 1 = 2 ^ k
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp [h, F2.one_ne_zero.symm]

end

end OMA.S_oeis_a363308

theorem OMA.solution : type_of% @OMA.S_oeis_a363308.main :=
  OMA.S_oeis_a363308.solution_proof
