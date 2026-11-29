import OMAStatements.S_oeis_a397594

namespace OMA.P_oeis_a397594

open PowerSeries
open OMA.S_oeis_a397594
noncomputable section

/-! ### Self-contained GF(2) ring -/

private inductive F2 : Type
  | zero : F2
  | one : F2
  deriving DecidableEq

private def F2.add : F2 → F2 → F2
  | .zero, y => y
  | .one, .zero => .one
  | .one, .one => .zero

private def F2.mul : F2 → F2 → F2
  | .zero, _ => .zero
  | .one, y => y

private instance : Zero F2 := ⟨.zero⟩
private instance : One F2 := ⟨.one⟩
private instance : Add F2 := ⟨F2.add⟩
private instance : Mul F2 := ⟨F2.mul⟩
private instance : Neg F2 := ⟨id⟩
private instance : Sub F2 := ⟨F2.add⟩

private instance : CommRing F2 where
  add := F2.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := F2.mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  neg := id
  sub := F2.add
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl

private lemma F2.add_self (a : F2) : a + a = 0 := by cases a <;> rfl
private lemma F2.mul_self (a : F2) : a * a = a := by cases a <;> rfl
private lemma F2.neg_eq (a : F2) : -a = a := by cases a <;> rfl
private lemma F2.two_eq_zero : (2 : F2) = 0 := rfl

private def toF2Fn (z : ℤ) : F2 :=
  if z % 2 = 0 then 0 else 1

private def toF2 : ℤ →+* F2 where
  toFun := toF2Fn
  map_one' := rfl
  map_mul' a b := by
    simp only [toF2Fn]
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · have : (a * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; norm_num
      simp [ha, hb, this]
    · have : (a * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; norm_num
      simp [ha, hb, this]
    · have : (a * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; norm_num
      simp [ha, hb, this]
    · have : (a * b) % 2 = 1 := by rw [Int.mul_emod, ha, hb]; norm_num
      simp [ha, hb, this]
  map_zero' := rfl
  map_add' a b := by
    simp only [toF2Fn]
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this, F2.add_self]

private lemma toF2_eq_zero_iff (z : ℤ) : toF2 z = 0 ↔ (2 : ℤ) ∣ z := by
  show toF2Fn z = 0 ↔ (2 : ℤ) ∣ z
  simp only [toF2Fn]
  split_ifs with h
  · exact ⟨fun _ => Int.dvd_of_emod_eq_zero h, fun _ => rfl⟩
  · constructor
    · intro h1; exact absurd h1 (by decide)
    · intro hd; exact absurd (Int.emod_eq_zero_of_dvd hd) h

private lemma toF2_eq_one_iff (z : ℤ) : toF2 z = 1 ↔ Odd z := by
  show toF2Fn z = 1 ↔ Odd z
  simp only [toF2Fn, Int.odd_iff]
  split_ifs with h
  · constructor
    · intro h0; exact absurd h0 (by decide)
    · intro h1; omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-! ### Power series over F2: Frobenius squaring -/

private lemma F2_ps_add_self (f : PowerSeries F2) : f + f = 0 := by
  ext n; rw [map_add, map_zero, F2.add_self]

private lemma F2_ps_add_sq (f g : PowerSeries F2) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, F2_ps_add_self, add_zero]

private lemma F2_ps_coeff_sq_even (f : PowerSeries F2) (m : ℕ) :
    coeff (2 * m) (f ^ 2) = coeff m f := by
  rw [pow_two, coeff_mul]
  have hmem : (m, m) ∈ Finset.antidiagonal (2 * m) := by
    simp [Finset.mem_antidiagonal]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  set S := (Finset.antidiagonal (2 * m)).erase (m, m)
  set S1 := S.filter (fun x => x.1 < x.2)
  set S2 := S.filter (fun x => x.2 < x.1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hunion : S1 ∪ S2 = S := by
    ext x
    simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_antidiagonal]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨hne, hadd⟩
      by_cases hlt : x.1 < x.2
      · exact Or.inl ⟨⟨hne, hadd⟩, hlt⟩
      · refine Or.inr ⟨⟨hne, hadd⟩, ?_⟩
        rcases x with ⟨a, b⟩
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
  have hbij : ∑ x ∈ S2, coeff x.1 f * coeff x.2 f = ∑ x ∈ S1, coeff x.1 f * coeff x.2 f := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hx ⊢
      refine ⟨⟨?_, by omega⟩, hx.2⟩
      intro h; apply hx.1.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x _ y _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x hx
      refine ⟨(x.2, x.1), ?_, rfl⟩
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hx ⊢
      refine ⟨⟨?_, by omega⟩, hx.2⟩
      intro h; apply hx.1.1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x _; ring
  rw [← hunion, Finset.sum_union hdisj, hbij, F2.add_self, add_zero, F2.mul_self]

private lemma F2_ps_coeff_sq_odd (f : PowerSeries F2) (m : ℕ) :
    coeff (2 * m + 1) (f ^ 2) = 0 := by
  rw [pow_two, coeff_mul]
  set S := Finset.antidiagonal (2 * m + 1)
  set S1 := S.filter (fun x => x.1 < x.2)
  set S2 := S.filter (fun x => x.2 < x.1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hunion : S1 ∪ S2 = S := by
    ext x
    simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadd
      by_cases hlt : x.1 < x.2
      · exact Or.inl ⟨hadd, hlt⟩
      · exact Or.inr ⟨hadd, by omega⟩
  have hbij : ∑ x ∈ S2, coeff x.1 f * coeff x.2 f = ∑ x ∈ S1, coeff x.1 f * coeff x.2 f := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · intro x _ y _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x hx
      refine ⟨(x.2, x.1), ?_, rfl⟩
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · intro x _; ring
  rw [← hunion, Finset.sum_union hdisj, hbij, F2.add_self]

/-! ### Catalan series over ℤ and F2 -/

private def catSeq : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catSeq i.1 * catSeq (n - i.1)

private def catZ : PowerSeries ℤ := PowerSeries.mk catSeq

private lemma catZ_eq : catZ = 1 + X * catZ ^ 2 := by
  ext n
  cases n with
  | zero =>
    rw [catZ, coeff_mk, map_add, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_X, zero_mul, add_zero]
    simp [catSeq]
  | succ n =>
    rw [catZ, coeff_mk, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      coeff_succ_X_mul, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [catSeq, catZ, coeff_mk]
    rw [Fin.sum_univ_eq_sum_range (fun i => catSeq i * catSeq (n - i)) (n + 1)]

private lemma constantCoeff_catZ : constantCoeff catZ = 1 := by
  rw [← coeff_zero_eq_constantCoeff, catZ, coeff_mk]; simp [catSeq]

private def cF2 : PowerSeries F2 := PowerSeries.map toF2 catZ

private lemma cF2_eq : cF2 = 1 + X * cF2 ^ 2 := by
  have h := congrArg (PowerSeries.map toF2) catZ_eq
  simpa only [cF2, map_add, map_one, map_mul, map_pow, map_X] using h

private lemma coeff_cF2_zero : coeff 0 cF2 = 1 := by
  rw [cF2, coeff_map, catZ, coeff_mk]; simp [catSeq]

private lemma coeff_cF2_even_pos (m : ℕ) (hm : 1 ≤ m) : coeff (2 * m) cF2 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  rw [h2, cF2_eq, map_add, coeff_one, if_neg (Nat.succ_ne_zero _), zero_add, coeff_succ_X_mul]
  exact F2_ps_coeff_sq_odd cF2 j

private lemma coeff_cF2_eq_one_iff (k : ℕ) : coeff k cF2 = 1 ↔ ∃ j : ℕ, k + 1 = 2 ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [coeff_cF2_zero]
      exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => rfl⟩
    | succ k' =>
      rw [cF2_eq, map_add, coeff_one, if_neg (Nat.succ_ne_zero k'), zero_add, coeff_succ_X_mul]
      rcases Nat.even_or_odd' k' with ⟨m, rfl | rfl⟩
      · rw [F2_ps_coeff_sq_even, ih m (by omega)]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => rw [pow_succ] at hj; exact ⟨j, by omega⟩
      · rw [F2_ps_coeff_sq_odd]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => rw [pow_succ] at hj; omega

private lemma coeff_cF2_mul_sq_even (g : PowerSeries F2) (m : ℕ) :
    coeff (2 * m) (cF2 * g ^ 2) = coeff m g := by
  rw [coeff_mul]
  have hmem : (0, 2 * m) ∈ Finset.antidiagonal (2 * m) := by simp
  rw [← Finset.add_sum_erase _ _ hmem, coeff_cF2_zero, one_mul, F2_ps_coeff_sq_even]
  have hrest : ∑ x ∈ (Finset.antidiagonal (2 * m)).erase (0, 2 * m),
      coeff x.1 cF2 * coeff x.2 (g ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne := (Finset.mem_erase.mp hx).1
    have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    rcases Nat.even_or_odd' x.2 with ⟨j, hj | hj⟩
    · have hx1 : x.1 = 2 * (m - j) := by omega
      have hpos : 1 ≤ m - j := by
        by_contra h0
        have hm1 : x.1 = 0 := by omega
        have hm2 : x.2 = 2 * m := by omega
        exact hne (Prod.ext hm1 hm2)
      rw [hx1, coeff_cF2_even_pos (m - j) hpos, zero_mul]
    · rw [hj, F2_ps_coeff_sq_odd, mul_zero]
  rw [hrest, add_zero]

private lemma coeff_odd_key (r : ℕ) (hr : 1 ≤ r) :
    coeff r ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ (r - 1)) = 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
    · have hs1 : 1 ≤ s := by omega
      have hfactor : (1 + (X : PowerSeries F2) ^ 2) ^ (2 * s) * cF2 ^ (2 * s - 1) =
          cF2 * ((1 + (X : PowerSeries F2) ^ 2) ^ s * cF2 ^ (s - 1)) ^ 2 := by
        have h1 : (1 + (X : PowerSeries F2) ^ 2) ^ (2 * s) =
            ((1 + (X : PowerSeries F2) ^ 2) ^ s) ^ 2 := by
          rw [← pow_mul, mul_comm]
        have h2 : cF2 ^ (2 * s - 1) = cF2 * (cF2 ^ (s - 1)) ^ 2 := by
          rw [← pow_mul, ← pow_succ']
          congr 1; omega
        rw [h1, h2]; ring
      rw [hfactor, coeff_cF2_mul_sq_even]
      exact ih s (by omega) hs1
    · have hfactor : (1 + (X : PowerSeries F2) ^ 2) ^ (2 * s + 1) * cF2 ^ (2 * s + 1 - 1) =
          ((1 + (X : PowerSeries F2)) ^ (2 * s + 1) * cF2 ^ s) ^ 2 := by
        have h1 : (1 + (X : PowerSeries F2) ^ 2) = (1 + (X : PowerSeries F2)) ^ 2 := by
          rw [F2_ps_add_sq, one_pow]
        have h2 : 2 * s + 1 - 1 = s * 2 := by omega
        rw [h1, h2, ← pow_mul, mul_comm 2 (2 * s + 1), pow_mul, pow_mul, ← mul_pow]
      rw [hfactor]
      exact F2_ps_coeff_sq_odd _ s

private lemma odd_sum_F2 (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ∑ j ∈ Finset.range m, coeff j (((1 + (X : PowerSeries F2) ^ 2) * cF2) ^ m) = 0 := by
  set r := m / 2
  have hr1 : 1 ≤ r := by omega
  have hmr : m = 2 * r + 1 := by omega
  set F : PowerSeries F2 := ((1 + (X : PowerSeries F2) ^ 2) * cF2) ^ m
  set ones : PowerSeries F2 := PowerSeries.mk fun _ => (1 : F2)
  have hsum_eq : ∑ j ∈ Finset.range m, coeff j F = coeff (m - 1) (ones * F) := by
    rw [mul_comm ones F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hm1 : (m - 1).succ = m := by omega
    rw [hm1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ones, coeff_mk, mul_one]
  have h1x_ones : (1 + (X : PowerSeries F2)) * ones = 1 := by
    ext k
    cases k with
    | zero =>
      rw [add_mul, one_mul, map_add, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff, map_mul,
        constantCoeff_X, zero_mul, add_zero, ← coeff_zero_eq_constantCoeff]
      dsimp only [ones]
      rw [coeff_mk]
    | succ k =>
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul]
      dsimp only [ones]
      rw [coeff_mk, coeff_mk, F2.add_self, coeff_one, if_neg (Nat.succ_ne_zero k)]
  have hF_split : ones * F =
      ((1 + (X : PowerSeries F2)) * cF2) * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2 := by
    have hsq1 : (1 + (X : PowerSeries F2) ^ 2) = (1 + (X : PowerSeries F2)) ^ 2 := by
      rw [F2_ps_add_sq, one_pow]
    have hF_eq : F = (1 + (X : PowerSeries F2)) *
        ((1 + (X : PowerSeries F2)) * cF2 * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2) := by
      dsimp only [F]
      rw [hmr, mul_pow, pow_succ (1 + (X : PowerSeries F2) ^ 2) (2 * r), pow_succ cF2 (2 * r), hsq1]
      have ha : ((1 + (X : PowerSeries F2)) ^ 2) ^ (2 * r) =
          (((1 + (X : PowerSeries F2)) ^ 2) ^ r) ^ 2 := by rw [mul_comm 2 r, pow_mul]
      have hb : cF2 ^ (2 * r) = (cF2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [ha, hb]
      ring
    calc
      ones * F = (ones * (1 + (X : PowerSeries F2))) *
          ((1 + (X : PowerSeries F2)) * cF2 * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2) := by
        rw [hF_eq]; ring
      _ = ((1 + (X : PowerSeries F2)) * cF2) * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2 := by
        rw [mul_comm ones _, h1x_ones, one_mul]
  have h1xc : (1 + (X : PowerSeries F2)) * cF2 =
      (1 + X * cF2) ^ 2 + X * (1 + cF2) ^ 2 := by
    rw [F2_ps_add_sq, F2_ps_add_sq, one_pow, mul_pow]
    have h1 : (1 + X ^ 2 * cF2 ^ 2) + X * (1 + cF2 ^ 2) =
        (1 + X * cF2 ^ 2) + X * (1 + X * cF2 ^ 2) := by ring
    rw [h1, ← cF2_eq]
    ring
  rw [hsum_eq, hF_split, show m - 1 = 2 * r by omega, h1xc, add_mul, map_add]
  have hterm1 : ((1 + X * cF2) ^ 2) * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2 =
      ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ (r - 1)) ^ 2 := by
    rw [← mul_pow]
    congr 1
    have hc_inv : (1 + X * cF2) * cF2 = 1 := by
      calc
        (1 + X * cF2) * cF2 = cF2 + X * cF2 ^ 2 := by ring
        _ = (1 + X * cF2 ^ 2) + X * cF2 ^ 2 := by conv_lhs => arg 1; rw [cF2_eq]
        _ = 1 + (X * cF2 ^ 2 + X * cF2 ^ 2) := by ring
        _ = 1 := by rw [F2_ps_add_self, add_zero]
    have hcr : cF2 ^ r = cF2 * cF2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    calc
      (1 + X * cF2) * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r)
          = (1 + (X : PowerSeries F2) ^ 2) ^ r * (((1 + X * cF2) * cF2) * cF2 ^ (r - 1)) := by
            rw [hcr]; ring
      _ = (1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ (r - 1) := by rw [hc_inv, one_mul]
  have hterm2 : coeff (2 * r) (X * (1 + cF2) ^ 2 *
      ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2) = 0 := by
    have he : X * (1 + cF2) ^ 2 * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r) ^ 2 =
        X * ((1 + cF2) * ((1 + (X : PowerSeries F2) ^ 2) ^ r * cF2 ^ r)) ^ 2 := by
      rw [mul_assoc, ← mul_pow]
    rw [he, show 2 * r = (2 * (r - 1) + 1) + 1 by omega, coeff_succ_X_mul]
    exact F2_ps_coeff_sq_odd _ (r - 1)
  rw [hterm1, hterm2, add_zero, F2_ps_coeff_sq_even]
  exact coeff_odd_key r hr1

/-! ### Formal derivative over ℤ and even-m congruence -/

private def fderiv (A : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => ((k + 1 : ℕ) : ℤ) * coeff (k + 1) A

private lemma fderiv_add (A B : PowerSeries ℤ) : fderiv (A + B) = fderiv A + fderiv B := by
  ext k; simp only [fderiv, coeff_mk, map_add]; ring

private lemma fderiv_one : fderiv 1 = 0 := by
  ext k; simp [fderiv, coeff_one]

private lemma fderiv_X : fderiv X = 1 := by
  ext k
  cases k with
  | zero => simp [fderiv, coeff_X]
  | succ k => simp [fderiv, coeff_X, coeff_one]

private lemma fderiv_mul (A B : PowerSeries ℤ) :
    fderiv (A * B) = fderiv A * B + A * fderiv B := by
  ext k
  simp only [fderiv, coeff_mk, map_add, coeff_mul]
  rw [Finset.mul_sum]
  have hsplit : ∑ x ∈ Finset.antidiagonal (k + 1),
      ((k + 1 : ℕ) : ℤ) * (coeff x.1 A * coeff x.2 B) =
      (∑ x ∈ Finset.antidiagonal (k + 1), (x.1 : ℤ) * coeff x.1 A * coeff x.2 B) +
      (∑ x ∈ Finset.antidiagonal (k + 1), coeff x.1 A * ((x.2 : ℤ) * coeff x.2 B)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = k + 1 := Finset.mem_antidiagonal.mp hx
    have haddZ : ((k + 1 : ℕ) : ℤ) = (x.1 : ℤ) + (x.2 : ℤ) := by exact_mod_cast hadd.symm
    rw [haddZ]; ring
  rw [hsplit]
  have h1 : ∑ x ∈ Finset.antidiagonal (k + 1), (x.1 : ℤ) * coeff x.1 A * coeff x.2 B =
      ∑ x ∈ Finset.antidiagonal k, (((x.1 + 1 : ℕ) : ℤ) * coeff (x.1 + 1) A) * coeff x.2 B := by
    have hmem : (0, k + 1) ∈ Finset.antidiagonal (k + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun x _ => (x.1 - 1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Finset.mem_antidiagonal]
      rcases x with ⟨a, b⟩
      have ha : 1 ≤ a := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      omega
    · intro x hx y hy heq
      have hne1 := (Finset.mem_erase.mp hx).1
      have hadd1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hne2 := (Finset.mem_erase.mp hy).1
      have hadd2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hy).2
      rcases x with ⟨a1, b1⟩
      rcases y with ⟨a2, b2⟩
      have ha1 : 1 ≤ a1 := by
        by_contra h0; exact hne1 (Prod.ext (by omega) (by omega))
      have ha2 : 1 ≤ a2 := by
        by_contra h0; exact hne2 (Prod.ext (by omega) (by omega))
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp only at hf hs
      exact Prod.ext (by omega) hs
    · intro y hy
      have hadd := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1 + 1, y.2), ?_, by simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      exact ⟨fun h => by injection h with h1; omega, by omega⟩
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases x with ⟨a, b⟩
      have ha : 1 ≤ a := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      have heq : a - 1 + 1 = a := by omega
      simp only [heq]
  have h2 : ∑ x ∈ Finset.antidiagonal (k + 1), coeff x.1 A * ((x.2 : ℤ) * coeff x.2 B) =
      ∑ x ∈ Finset.antidiagonal k, coeff x.1 A * (((x.2 + 1 : ℕ) : ℤ) * coeff (x.2 + 1) B) := by
    have hmem : (k + 1, 0) ∈ Finset.antidiagonal (k + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_bij (fun x _ => (x.1, x.2 - 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rw [Finset.mem_antidiagonal]
      rcases x with ⟨a, b⟩
      have hb : 1 ≤ b := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      omega
    · intro x hx y hy heq
      have hne1 := (Finset.mem_erase.mp hx).1
      have hadd1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hne2 := (Finset.mem_erase.mp hy).1
      have hadd2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hy).2
      rcases x with ⟨a1, b1⟩
      rcases y with ⟨a2, b2⟩
      have hb1 : 1 ≤ b1 := by
        by_contra h0; exact hne1 (Prod.ext (by omega) (by omega))
      have hb2 : 1 ≤ b2 := by
        by_contra h0; exact hne2 (Prod.ext (by omega) (by omega))
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      dsimp only at hf hs
      exact Prod.ext hf (by omega)
    · intro y hy
      have hadd := Finset.mem_antidiagonal.mp hy
      refine ⟨(y.1, y.2 + 1), ?_, by simp⟩
      rw [Finset.mem_erase, Finset.mem_antidiagonal]
      exact ⟨fun h => by injection h with _ h2; omega, by omega⟩
    · intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases x with ⟨a, b⟩
      have hb : 1 ≤ b := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      have heq : b - 1 + 1 = b := by omega
      simp only [heq]
  rw [h1, h2]

private lemma fderiv_pow (A : PowerSeries ℤ) (s : ℕ) :
    fderiv (A ^ (s + 1)) = PowerSeries.C ((s + 1 : ℕ) : ℤ) * A ^ s * fderiv A := by
  induction s with
  | zero => simp [pow_one, map_one, one_mul]
  | succ s ih =>
    rw [pow_succ, fderiv_mul, ih]
    have hC : PowerSeries.C ((s + 2 : ℕ) : ℤ) = PowerSeries.C ((s + 1 : ℕ) : ℤ) + 1 := by
      rw [show ((s + 2 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) + 1 by push_cast; ring, map_add, map_one]
    rw [hC]; ring

private def BZ : PowerSeries ℤ := (1 + X ^ 2) * catZ

private lemma constantCoeff_BZ : constantCoeff BZ = 1 := by
  simp [BZ, constantCoeff_catZ]

private lemma map_fderiv_BZ :
    PowerSeries.map toF2 (fderiv BZ) = (1 + (X : PowerSeries F2) ^ 2) * cF2 ^ 2 := by
  have hcat_d : fderiv catZ = catZ ^ 2 + X * (PowerSeries.C (2 : ℤ) * catZ * fderiv catZ) := by
    conv_lhs => rw [catZ_eq]
    rw [fderiv_add, fderiv_one, zero_add, fderiv_mul, fderiv_X, one_mul, fderiv_pow catZ 1]
    simp only [pow_one]
    norm_num
  have hmap_cat_d : PowerSeries.map toF2 (fderiv catZ) = cF2 ^ 2 := by
    rw [hcat_d, map_add, map_pow, map_mul, map_mul, map_mul, map_C]
    have h2 : toF2 2 = 0 := rfl
    rw [h2, map_zero, zero_mul, zero_mul, mul_zero, add_zero]
    rfl
  have hBZ_d : fderiv BZ = PowerSeries.C (2 : ℤ) * X * catZ + (1 + X ^ 2) * fderiv catZ := by
    rw [BZ, fderiv_mul, fderiv_add, fderiv_one, zero_add, fderiv_pow X 1, fderiv_X]
    simp only [pow_one, mul_one]
    norm_num
  rw [hBZ_d, map_add, map_mul, map_mul, map_C, map_mul, map_add, map_one, map_pow, map_X,
    hmap_cat_d]
  have h2 : toF2 2 = 0 := rfl
  rw [h2, map_zero, zero_mul, zero_mul, zero_add]

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ e m : ℕ, n = 2 ^ e * m ∧ m % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨e, m, heq, hodd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨e + 1, m, ?_, hodd⟩
      rw [pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc]
      omega
    · exact ⟨0, n, by simp, h1⟩

private lemma two_pow_dvd_of_mul_odd {r : ℕ} {a b : ℤ} (hodd : a % 2 = 1 ∨ a % 2 = -1)
    (hdvd : (2 ^ r : ℤ) ∣ a * b) : (2 ^ r : ℤ) ∣ b := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    have h2 : (2 : ℤ) ∣ a * b := dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 _) hdvd
    have hb2 : (2 : ℤ) ∣ b := by
      rcases h2 with ⟨k, hk⟩
      have h0 : (a * b) % 2 = 0 := by rw [hk]; omega
      rw [Int.mul_emod] at h0
      have : b % 2 = 0 := by
        rcases hodd with ha | ha <;> rw [ha] at h0 <;> omega
      exact Int.dvd_of_emod_eq_zero this
    rcases hb2 with ⟨b', rfl⟩
    have hdvd' : (2 ^ r : ℤ) ∣ a * b' := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [pow_succ] at hq
      linarith
    rcases ih hdvd' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pow_succ]
    linarith

private lemma BZ_sum_congr (m e u : ℕ) (hm : 2 ≤ m)
    (hfac : m = 2 ^ e * u) (huodd : u % 2 = 1) :
    (2 ^ (e + 1) : ℤ) ∣
      (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) -
        (4 * (m : ℤ)) ^ (m - 1) := by
  have hrhs_dvd : (2 ^ (e + 1) : ℤ) ∣ (4 * (m : ℤ)) ^ (m - 1) := by
    have h4m : (2 ^ (e + 1) : ℤ) ∣ 4 * (m : ℤ) := by
      have hmZ : (m : ℤ) = (2 ^ e : ℤ) * (u : ℤ) := by exact_mod_cast hfac
      refine ⟨2 * (u : ℤ), ?_⟩
      rw [hmZ, pow_succ]; ring
    have hpow : (4 * (m : ℤ)) ^ (m - 1) = (4 * (m : ℤ)) * (4 * (m : ℤ)) ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    rw [hpow]
    exact dvd_mul_of_dvd_left h4m _
  apply dvd_sub _ hrhs_dvd
  cases e with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    have hmodd : m % 2 = 1 := by simp at hfac; omega
    have hm3 : 3 ≤ m := by omega
    rw [← toF2_eq_zero_iff, map_sum]
    have hsum_map : ∑ j ∈ Finset.range m, toF2 ((m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) =
        ∑ j ∈ Finset.range m, coeff j (((1 + (X : PowerSeries F2) ^ 2) * cF2) ^ m) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      have hm1 : toF2 (m : ℤ) = 1 := by
        rw [toF2_eq_one_iff]; exact ⟨m / 2, by omega⟩
      rw [hm1, one_pow, one_mul, ← coeff_map, map_pow]
      have hBZmap : PowerSeries.map toF2 BZ = (1 + (X : PowerSeries F2) ^ 2) * cF2 := by
        simp only [BZ, cF2, map_mul, map_add, map_one, map_pow, map_X]
      rw [hBZmap]
    rw [hsum_map]
    exact odd_sum_F2 m hm3 hmodd
  | succ e' =>
    have hmeven : m % 2 = 0 := by
      rw [hfac, pow_succ, mul_comm (2 ^ e') 2, mul_assoc]; omega
    have hsplit : ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m) =
        (∑ j ∈ Finset.range (m - 2), (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) +
        ((m : ℤ) * coeff (m - 2) (BZ ^ m) + coeff (m - 1) (BZ ^ m)) := by
      have hrange : Finset.range m = Finset.range ((m - 2) + 1 + 1) := by congr 1; omega
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : m - 1 - (m - 2) = 1 := by omega
      have h2 : m - 1 - (m - 2 + 1) = 0 := by omega
      have h3 : m - 2 + 1 = m - 1 := by omega
      rw [h1, h2, h3, pow_one, pow_zero, one_mul]
      ring
    rw [hsplit]
    apply dvd_add
    · apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : 2 ≤ m - 1 - j := by omega
      have hm2_dvd : (2 ^ (e' + 2) : ℤ) ∣ (m : ℤ) ^ 2 := by
        have hmZ : (m : ℤ) = (2 ^ (e' + 1) : ℤ) * (u : ℤ) := by exact_mod_cast hfac
        have hle : e' + 2 ≤ 2 * (e' + 1) := by omega
        refine ⟨(2 ^ (2 * (e' + 1) - (e' + 2)) : ℤ) * (u : ℤ) ^ 2, ?_⟩
        rw [hmZ, mul_pow, ← pow_mul, mul_comm (e' + 1) 2]
        have hadd : (e' + 2) + (2 * (e' + 1) - (e' + 2)) = 2 * (e' + 1) := by omega
        calc
          (2 : ℤ) ^ (2 * (e' + 1)) * (u : ℤ) ^ 2
              = (2 : ℤ) ^ ((e' + 2) + (2 * (e' + 1) - (e' + 2))) * (u : ℤ) ^ 2 := by rw [hadd]
          _ = (2 : ℤ) ^ (e' + 2) * ((2 : ℤ) ^ (2 * (e' + 1) - (e' + 2)) * (u : ℤ) ^ 2) := by
              rw [pow_add]; ring
      have hmpow : (m : ℤ) ^ 2 ∣ (m : ℤ) ^ (m - 1 - j) := pow_dvd_pow (m : ℤ) hexp
      exact dvd_mul_of_dvd_left (dvd_trans hm2_dvd hmpow) _
    · have hodd_mm1 : (((m - 1 : ℕ) : ℤ) % 2 = 1) ∨ (((m - 1 : ℕ) : ℤ) % 2 = -1) := by
        left; omega
      apply two_pow_dvd_of_mul_odd hodd_mm1
      have hfd := congrArg (coeff (m - 2)) (fderiv_pow BZ (m - 1))
      have hm1 : m - 1 + 1 = m := by omega
      have hm2 : m - 2 + 1 = m - 1 := by omega
      rw [hm1, fderiv, coeff_mk, hm2, mul_assoc, coeff_C_mul] at hfd
      have hrel : ((m - 1 : ℕ) : ℤ) * ((m : ℤ) * coeff (m - 2) (BZ ^ m) + coeff (m - 1) (BZ ^ m)) =
          (m : ℤ) * coeff (m - 2) (BZ ^ (m - 1) * (fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ)) := by
        have hadd : BZ ^ (m - 1) * (fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ) =
            BZ ^ (m - 1) * fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ ^ m := by
          have : BZ ^ (m - 1) * BZ = BZ ^ m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          calc
            BZ ^ (m - 1) * (fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ)
                = BZ ^ (m - 1) * fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * (BZ ^ (m - 1) * BZ) := by ring
            _ = BZ ^ (m - 1) * fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ ^ m := by rw [this]
        rw [hadd, map_add, coeff_C_mul]
        calc
          ((m - 1 : ℕ) : ℤ) * ((m : ℤ) * coeff (m - 2) (BZ ^ m) + coeff (m - 1) (BZ ^ m))
              = ((m - 1 : ℕ) : ℤ) * coeff (m - 1) (BZ ^ m) +
                (m : ℤ) * (((m - 1 : ℕ) : ℤ) * coeff (m - 2) (BZ ^ m)) := by ring
          _ = (m : ℤ) * coeff (m - 2) (BZ ^ (m - 1) * fderiv BZ) +
                (m : ℤ) * (((m - 1 : ℕ) : ℤ) * coeff (m - 2) (BZ ^ m)) := by rw [hfd]
          _ = (m : ℤ) * (coeff (m - 2) (BZ ^ (m - 1) * fderiv BZ) +
                ((m - 1 : ℕ) : ℤ) * coeff (m - 2) (BZ ^ m)) := by ring
      rw [hrel]
      have h2_coeff : (2 : ℤ) ∣
          coeff (m - 2) (BZ ^ (m - 1) * (fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ)) := by
        have hmap_inner : PowerSeries.map toF2
            (BZ ^ (m - 1) * (fderiv BZ + PowerSeries.C ((m - 1 : ℕ) : ℤ) * BZ)) =
            (PowerSeries.map toF2 BZ) ^ (m - 1) *
              ((1 + (X : PowerSeries F2) ^ 2) * cF2 ^ 2 +
                PowerSeries.C (toF2 ((m - 1 : ℕ) : ℤ)) * PowerSeries.map toF2 BZ) := by
          rw [map_mul, map_pow, map_add, map_mul, map_C, map_fderiv_BZ]
        rw [← toF2_eq_zero_iff, ← coeff_map, hmap_inner]
        have hmm1_one : toF2 ((m - 1 : ℕ) : ℤ) = 1 := by
          rw [toF2_eq_one_iff]; exact ⟨(m - 1) / 2, by omega⟩
        have hBZmap : PowerSeries.map toF2 BZ = (1 + (X : PowerSeries F2) ^ 2) * cF2 := by
          simp only [BZ, cF2, map_mul, map_add, map_one, map_pow, map_X]
        rw [hmm1_one, map_one, one_mul, hBZmap]
        have hfactor : ((1 + (X : PowerSeries F2) ^ 2) * cF2) ^ (m - 1) *
            ((1 + (X : PowerSeries F2) ^ 2) * cF2 ^ 2 + (1 + (X : PowerSeries F2) ^ 2) * cF2) =
            X * ((1 + (X : PowerSeries F2)) ^ m * cF2 ^ (m / 2 + 1)) ^ 2 := by
          have hc_plus1 : cF2 + 1 = X * cF2 ^ 2 := by
            calc
              cF2 + 1 = (1 + X * cF2 ^ 2) + 1 := by conv_lhs => rw [cF2_eq]
              _ = (1 + 1) + X * cF2 ^ 2 := by ring
              _ = X * cF2 ^ 2 := by
                have : (1 : PowerSeries F2) + 1 = 0 := F2_ps_add_self 1
                rw [this, zero_add]
          have hsq1 : (1 + (X : PowerSeries F2) ^ 2) = (1 + (X : PowerSeries F2)) ^ 2 := by
            rw [F2_ps_add_sq, one_pow]
          have hm_pow : (1 + (X : PowerSeries F2) ^ 2) ^ (m - 1) * (1 + (X : PowerSeries F2) ^ 2) =
              ((1 + (X : PowerSeries F2)) ^ m) ^ 2 := by
            rw [← pow_succ, show m - 1 + 1 = m by omega, hsq1, ← pow_mul, mul_comm 2 m, pow_mul]
          have hc_pow : cF2 ^ (m - 1) * cF2 * cF2 ^ 2 = (cF2 ^ (m / 2 + 1)) ^ 2 := by
            rw [← pow_succ, show m - 1 + 1 = m by omega, ← pow_add, ← pow_mul]
            congr 1; omega
          calc
            ((1 + (X : PowerSeries F2) ^ 2) * cF2) ^ (m - 1) *
                ((1 + (X : PowerSeries F2) ^ 2) * cF2 ^ 2 + (1 + (X : PowerSeries F2) ^ 2) * cF2)
                = ((1 + (X : PowerSeries F2) ^ 2) ^ (m - 1) * (1 + (X : PowerSeries F2) ^ 2)) *
                  (cF2 ^ (m - 1) * cF2) * (cF2 + 1) := by rw [mul_pow]; ring
            _ = ((1 + (X : PowerSeries F2)) ^ m) ^ 2 * (cF2 ^ (m - 1) * cF2) * (X * cF2 ^ 2) := by
                  rw [hm_pow, hc_plus1]
            _ = X * (((1 + (X : PowerSeries F2)) ^ m) ^ 2 * (cF2 ^ (m - 1) * cF2 * cF2 ^ 2)) := by ring
            _ = X * (((1 + (X : PowerSeries F2)) ^ m) ^ 2 * (cF2 ^ (m / 2 + 1)) ^ 2) := by rw [hc_pow]
            _ = X * ((1 + (X : PowerSeries F2)) ^ m * cF2 ^ (m / 2 + 1)) ^ 2 := by rw [← mul_pow]
        rw [hfactor]
        by_cases hm2eq : m = 2
        · subst hm2eq
          simp only [Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
        · have hidx : m - 2 = (2 * (m / 2 - 2) + 1) + 1 := by omega
          rw [hidx, coeff_succ_X_mul]
          exact F2_ps_coeff_sq_odd _ (m / 2 - 2)
      have hm_dvd : (2 ^ (e' + 1) : ℤ) ∣ (m : ℤ) := by
        have hmZ : (m : ℤ) = (2 ^ (e' + 1) : ℤ) * (u : ℤ) := by exact_mod_cast hfac
        exact ⟨(u : ℤ), hmZ⟩
      rw [show (2 : ℤ) ^ (e' + 1 + 1) = (2 : ℤ) ^ (e' + 1) * 2 by rw [pow_succ]]
      exact mul_dvd_mul hm_dvd h2_coeff

/-! ### 2-adic lifting and perturbation -/

private lemma dvd_coeff_mul_of_dvd {M : ℤ} {N : ℕ} {P Q : PowerSeries ℤ}
    (hP : ∀ j < N, M ∣ coeff j P) :
    ∀ j < N, M ∣ coeff j (P * Q) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hfst : x.1 ≤ j := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  exact dvd_mul_of_dvd_left (hP x.1 (by omega)) _

private lemma two_pow_lift {N : ℕ} {A B : PowerSeries ℤ}
    (h : ∀ j < N, (2 : ℤ) ∣ coeff j (A - B)) (r : ℕ) :
    ∀ j < N, (2 ^ (r + 1) : ℤ) ∣ coeff j (A ^ (2 ^ r) - B ^ (2 ^ r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    intro j hj
    set P := A ^ (2 ^ r)
    set Q := B ^ (2 ^ r)
    have hdiff : A ^ (2 ^ (r + 1)) - B ^ (2 ^ (r + 1)) =
        (P - Q) * (2 • Q + (P - Q)) := by
      have hp : A ^ (2 ^ (r + 1)) = P ^ 2 := by rw [pow_succ, pow_mul]
      have hq : B ^ (2 ^ (r + 1)) = Q ^ 2 := by rw [pow_succ, pow_mul]
      rw [hp, hq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hdiff, coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    have h1 : x.1 < N := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    have h2 : x.2 < N := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    have hd1 : (2 ^ (r + 1) : ℤ) ∣ coeff x.1 (P - Q) := ih x.1 h1
    have hd2 : (2 : ℤ) ∣ coeff x.2 (2 • Q + (P - Q)) := by
      rw [map_add, map_nsmul, nsmul_eq_mul]
      apply dvd_add
      · exact dvd_mul_right 2 _
      · exact dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 _) (ih x.2 h2)
    have hpow : (2 ^ (r + 2) : ℤ) = (2 ^ (r + 1) : ℤ) * 2 := by rw [pow_succ]
    rw [hpow]
    exact mul_dvd_mul hd1 hd2

private lemma dvd_coeff_pow_sub {M : ℤ} {N : ℕ} {U V : PowerSeries ℤ}
    (h : ∀ j < N, M ∣ coeff j (U - V)) (t : ℕ) :
    ∀ j < N, M ∣ coeff j (U ^ t - V ^ t) := by
  induction t with
  | zero => intro j _; simp
  | succ t ih =>
    intro j hj
    have heq : U ^ (t + 1) - V ^ (t + 1) = (U - V) * U ^ t + (U ^ t - V ^ t) * V := by ring
    rw [heq, map_add]
    exact dvd_add (dvd_coeff_mul_of_dvd h j hj) (dvd_coeff_mul_of_dvd ih j hj)

private lemma coeff_pert_pow {B : PowerSeries ℤ} (hB0 : constantCoeff B = 1)
    (d : ℤ) (m : ℕ) (hm : 1 ≤ m) (s : ℕ) :
    (∀ j < m, coeff j ((B + PowerSeries.C d * X ^ m) ^ s) = coeff j (B ^ s)) ∧
    coeff m ((B + PowerSeries.C d * X ^ m) ^ s) = coeff m (B ^ s) + (s : ℤ) * d := by
  induction s with
  | zero => refine ⟨fun j _ => rfl, by simp⟩
  | succ s ih =>
    rcases ih with ⟨ihlt, iheq⟩
    set B' := B + PowerSeries.C d * X ^ m
    have hsplit : B' ^ (s + 1) = B' ^ s * B + B' ^ s * (PowerSeries.C d * X ^ m) := by
      rw [pow_succ, mul_add]
    have h0 : coeff 0 (B' ^ s) = 1 := by
      rw [ihlt 0 (by omega), coeff_zero_eq_constantCoeff, map_pow, hB0, one_pow]
    have hlt : ∀ j < m, coeff j (B' ^ (s + 1)) = coeff j (B ^ (s + 1)) := by
      intro j hj
      rw [hsplit, map_add]
      have hterm2 : coeff j (B' ^ s * (PowerSeries.C d * X ^ m)) = 0 := by
        rw [← mul_assoc, mul_comm (B' ^ s) (PowerSeries.C d), mul_assoc, coeff_C_mul]
        rw [mul_comm (B' ^ s) (X ^ m), coeff_X_pow_mul']
        simp [show ¬ m ≤ j by omega]
      rw [hterm2, add_zero, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hx1 : x.1 < m := by
        have := Finset.mem_antidiagonal.mp hx
        omega
      rw [ihlt x.1 hx1]
    have heq : coeff m (B' ^ (s + 1)) = coeff m (B ^ (s + 1)) + ((s + 1 : ℕ) : ℤ) * d := by
      rw [hsplit, map_add]
      have hterm2 : coeff m (B' ^ s * (PowerSeries.C d * X ^ m)) = d := by
        rw [← mul_assoc, mul_comm (B' ^ s) (PowerSeries.C d), mul_assoc, coeff_C_mul]
        rw [mul_comm (B' ^ s) (X ^ m), coeff_X_pow_mul']
        simp [h0]
      rw [hterm2, pow_succ, coeff_mul, coeff_mul]
      have hmem : (m, 0) ∈ Finset.antidiagonal m := by simp
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hsum : ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), coeff x.1 (B' ^ s) * coeff x.2 B =
          ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), coeff x.1 (B ^ s) * coeff x.2 B := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        have hadd := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx1 : x.1 < m := by
          rcases x with ⟨a, b⟩
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [ihlt x.1 hx1]
      rw [hsum, iheq]
      have hB0' : coeff 0 B = 1 := by rw [coeff_zero_eq_constantCoeff]; exact hB0
      rw [hB0']
      push_cast; ring
    exact ⟨hlt, heq⟩

/-! ### Converting the rational scaled-series hypothesis to ℤ -/

private lemma coeff_scaledSeries_pow (a : ℕ → ℤ) (m : ℕ) (hm : 0 < m) (s : ℕ) :
    ∀ j : ℕ, coeff j (scaledSeries a m ^ s) =
      ((coeff j ((PowerSeries.mk a : PowerSeries ℤ) ^ s) : ℤ) : ℚ) / (m : ℚ) ^ j := by
  induction s with
  | zero =>
    intro j
    cases j with
    | zero => simp [coeff_one]
    | succ j => simp [coeff_one]
  | succ s ih =>
    intro j
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
    rw [ih x.1, scaledSeries, coeff_mk, coeff_mk, Int.cast_mul, ← hadd, pow_add, ← div_eq_mul_inv,
      div_mul_div_comm]

private lemma int_sum_from_hyp (a : ℕ → ℤ)
    (h : ∀ m : ℕ, 0 < m →
      (∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m)) = (4 : ℚ) ^ (m - 1))
    (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j ((PowerSeries.mk a) ^ m) =
      (4 * (m : ℤ)) ^ (m - 1) := by
  have hQ := h m hm
  have hmul := congrArg (fun x : ℚ => x * (m : ℚ) ^ (m - 1)) hQ
  rw [Finset.sum_mul] at hmul
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hLHS : ∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m) * (m : ℚ) ^ (m - 1) =
      ((∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j ((PowerSeries.mk a) ^ m) : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_scaledSeries_pow a m hm m j, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hsplit : (m : ℚ) ^ (m - 1) = (m : ℚ) ^ (m - 1 - j) * (m : ℚ) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero j hm0),
      mul_comm]
  have hRHS : (4 : ℚ) ^ (m - 1) * (m : ℚ) ^ (m - 1) = (((4 * (m : ℤ)) ^ (m - 1) : ℤ) : ℚ) := by
    rw [← mul_pow]; push_cast; rfl
  rw [hLHS, hRHS] at hmul
  exact Int.cast_injective hmul

private lemma odd_coeff_BZ_iff (n : ℕ) (hn : 3 < n) :
    Odd (coeff n BZ) ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  rw [← toF2_eq_one_iff, ← coeff_map]
  have hBZmap : PowerSeries.map toF2 BZ = (1 + (X : PowerSeries F2) ^ 2) * cF2 := by
    simp only [BZ, cF2, map_mul, map_add, map_one, map_pow, map_X]
  rw [hBZmap, add_mul, one_mul, map_add, coeff_X_pow_mul', if_pos (by omega : 2 ≤ n)]
  have h1 := coeff_cF2_eq_one_iff n
  have h2 := coeff_cF2_eq_one_iff (n - 2)
  have hnotboth : ¬ ((∃ j : ℕ, n + 1 = 2 ^ j) ∧ (∃ i : ℕ, n - 2 + 1 = 2 ^ i)) := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    have hdiff : 2 ^ j = 2 ^ i + 2 := by omega
    cases i with
    | zero => omega
    | succ i' =>
      cases i' with
      | zero =>
        have : 2 ^ 1 = 2 := by norm_num
        omega
      | succ i'' =>
        have hge : 4 ∣ 2 ^ (i'' + 2) := by
          rw [pow_succ, pow_succ]; exact ⟨2 ^ i'', by ring⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> norm_num at hdiff <;> omega
        have h4j : 4 ∣ 2 ^ j := by
          have : j = (j - 2) + 2 := by omega
          rw [this, pow_succ, pow_succ]; exact ⟨2 ^ (j - 2), by ring⟩
        omega
  have hF2_cases : ∀ x y : F2, x + y = 1 ↔ (x = 1 ∧ y ≠ 1) ∨ (x ≠ 1 ∧ y = 1) := by
    intro x y; cases x <;> cases y <;> decide
  rw [hF2_cases, ne_eq, ne_eq, h1, h2]
  constructor
  · rintro (⟨⟨j, hj⟩, _⟩ | ⟨_, ⟨i, hi⟩⟩)
    · refine ⟨j, ?_, Or.inl (by omega)⟩
      by_contra hj1
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at hj <;> omega
    · refine ⟨i, ?_, Or.inr (by omega)⟩
      by_contra hi1
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at hi <;> omega
  · rintro ⟨k, hk, hkn | hkn⟩
    · have hex : ∃ j, n + 1 = 2 ^ j := ⟨k, by
        have : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega⟩
      exact Or.inl ⟨hex, fun h2' => hnotboth ⟨hex, h2'⟩⟩
    · have hex : ∃ i, n - 2 + 1 = 2 ^ i := ⟨k, by omega⟩
      exact Or.inr ⟨fun h1' => hnotboth ⟨h1', hex⟩, hex⟩

private lemma main_proof :
    ∀ (a : ℕ → ℤ),
      (∀ m : ℕ, 0 < m →
        (∑ j ∈ Finset.range m, PowerSeries.coeff j (scaledSeries a m ^ m)) =
          (4 : ℚ) ^ (m - 1)) →
      ∀ n : ℕ, 3 < n → (Odd (a n) ↔
        ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1)) := by
  intro a h
  set A : PowerSeries ℤ := PowerSeries.mk a
  have hA0 : coeff 0 A = 1 := by
    have h1 := int_sum_from_hyp a h 1 (by norm_num)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, pow_one] at h1
    exact h1
  have hcongr : ∀ n : ℕ, (2 : ℤ) ∣ (coeff n A - coeff n BZ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        rw [hA0, coeff_zero_eq_constantCoeff, constantCoeff_BZ, sub_self]
        exact dvd_zero 2
      | succ n' =>
        set m := n' + 2
        have hm2 : 2 ≤ m := by omega
        obtain ⟨e, u, hfac, huodd⟩ := exists_two_pow_mul_odd m (by omega)
        set d : ℤ := coeff (m - 1) A - coeff (m - 1) BZ
        set B' : PowerSeries ℤ := BZ + PowerSeries.C d * X ^ (m - 1)
        have hAB' : ∀ j < m, (2 : ℤ) ∣ coeff j (A - B') := by
          intro j hj
          rw [map_sub]
          by_cases hlt : j < m - 1
          · have hB'j : coeff j B' = coeff j BZ := by
              simp only [B', map_add, coeff_C_mul, coeff_X_pow]
              rw [if_neg (by omega), mul_zero, add_zero]
            rw [hB'j]
            exact ih j (by omega)
          · have hjeq : j = m - 1 := by omega
            subst hjeq
            have hB'j : coeff (m - 1) B' = coeff (m - 1) A := by
              dsimp only [B', d]
              rw [map_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
              ring
            rw [hB'j, sub_self]
            exact dvd_zero 2
        have hlift1 := two_pow_lift hAB' e
        have hlift2 := dvd_coeff_pow_sub hlift1 u
        have hpow_eq : ∀ H : PowerSeries ℤ, (H ^ (2 ^ e)) ^ u = H ^ m := by
          intro H; rw [← pow_mul, ← hfac]
        have hdiff_j : ∀ j < m, (2 ^ (e + 1) : ℤ) ∣ coeff j (A ^ m) - coeff j (B' ^ m) := by
          intro j hj
          have := hlift2 j hj
          rw [hpow_eq, hpow_eq, map_sub] at this
          exact this
        have hsum_diff : (2 ^ (e + 1) : ℤ) ∣
            (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (A ^ m)) -
            (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B' ^ m)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.dvd_sum
          intro j hj
          rw [Finset.mem_range] at hj
          rw [← mul_sub]
          exact dvd_mul_of_dvd_right (hdiff_j j hj) _
        have hpert := coeff_pert_pow constantCoeff_BZ d (m - 1) (by omega) m
        have hsum_B' : ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B' ^ m) =
            (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) + (m : ℤ) * d := by
          have hrange : Finset.range m = Finset.range ((m - 1) + 1) := by congr 1
          rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
          have hpre : ∑ j ∈ Finset.range (m - 1), (m : ℤ) ^ (m - 1 - j) * coeff j (B' ^ m) =
              ∑ j ∈ Finset.range (m - 1), (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [hpert.1 j hj]
          rw [hpre, Nat.sub_self, pow_zero, one_mul, one_mul, hpert.2]
          ring
        have hA_eq := int_sum_from_hyp a h m (by omega)
        have hBZ_congr := BZ_sum_congr m e u hm2 hfac huodd
        rw [hA_eq, hsum_B'] at hsum_diff
        have hmd : (2 ^ (e + 1) : ℤ) ∣ (m : ℤ) * d := by
          have heq : (m : ℤ) * d =
              -((4 * (m : ℤ)) ^ (m - 1) -
                ((∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) + (m : ℤ) * d)) -
              ((∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (BZ ^ m)) -
                (4 * (m : ℤ)) ^ (m - 1)) := by ring
          rw [heq]
          exact dvd_sub (dvd_neg.mpr hsum_diff) hBZ_congr
        have hmZ : (m : ℤ) = (2 ^ e : ℤ) * (u : ℤ) := by exact_mod_cast hfac
        rw [hmZ] at hmd
        have h2ud : (2 : ℤ) ∣ (u : ℤ) * d := by
          rcases hmd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpos : (2 ^ e : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpos
          rw [pow_succ] at hq
          calc
            (2 ^ e : ℤ) * ((u : ℤ) * d) = (2 ^ e : ℤ) * (u : ℤ) * d := by ring
            _ = (2 ^ e : ℤ) * 2 * q := hq
            _ = (2 ^ e : ℤ) * (2 * q) := by ring
        have huoddZ : (u : ℤ) % 2 = 1 ∨ (u : ℤ) % 2 = -1 := by left; omega
        have hd2 : (2 : ℤ) ∣ d := by
          simpa using two_pow_dvd_of_mul_odd (r := 1) huoddZ (by simpa using h2ud)
        simpa [d, m] using hd2
  intro n hn
  have han : a n = coeff n A := by simp [A, coeff_mk]
  have hodd_iff : Odd (a n) ↔ Odd (coeff n BZ) := by
    rw [han]
    rcases hcongr n with ⟨q, hq⟩
    simp only [Int.odd_iff]
    omega
  rw [hodd_iff]
  exact odd_coeff_BZ_iff n hn

end
end OMA.P_oeis_a397594

theorem OMA.solution : type_of% @OMA.S_oeis_a397594.main :=
  OMA.P_oeis_a397594.main_proof
