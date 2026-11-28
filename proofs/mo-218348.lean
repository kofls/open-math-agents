import OMAStatements.S_mo_218348

open Finset Polynomial
open scoped BigOperators

namespace OMA.S_mo_218348.Disproof

private def L0 : List (ZMod 67) :=
  [4, 10, 16, 17, 19, 21, 23, 26, 33, 35, 36, 39, 47, 49, 54, 55, 56, 60, 65]

private def A0 : Finset (ZMod 67) :=
  insert (6 : ZMod 67) L0.toFinset

private lemma L0_nodup : L0.Nodup := by decide

private lemma six_not_mem_L0 : (6 : ZMod 67) ∉ L0 := by decide

private lemma A0_erase_eq : A0.erase (6 : ZMod 67) = L0.toFinset := by
  dsimp only [A0]
  rw [Finset.erase_insert]
  simpa using six_not_mem_L0

private lemma A0_card : A0.card = (33 : ℕ).totient := by decide

private lemma orderOf_eq_33_iff (x : ZMod 67) :
    orderOf x = 33 ↔ x ^ 33 = 1 ∧ x ^ 11 ≠ 1 ∧ x ^ 3 ≠ 1 := by
  constructor
  · intro h
    refine ⟨by rw [← h]; exact pow_orderOf_eq_one x, ?_, ?_⟩
    · intro h11
      have hdvd := orderOf_dvd_of_pow_eq_one h11
      rw [h] at hdvd
      norm_num at hdvd
    · intro h3
      have hdvd := orderOf_dvd_of_pow_eq_one h3
      rw [h] at hdvd
      norm_num at hdvd
  · rintro ⟨h33, h11, h3⟩
    have hdvd : orderOf x ∣ 33 := orderOf_dvd_of_pow_eq_one h33
    have hpos : 0 < orderOf x :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨33, by decide, h33⟩)
    have hle : orderOf x ≤ 33 := Nat.le_of_dvd (by decide) hdvd
    have hcases : orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 11 ∨ orderOf x = 33 := by
      rcases hdvd with ⟨k, hk⟩
      interval_cases h : orderOf x <;> omega
    rcases hcases with h1 | h1 | h1 | h1
    · exfalso; apply h3
      have hx1 : x = 1 := by simpa [h1] using pow_orderOf_eq_one x
      rw [hx1, one_pow]
    · exfalso; apply h3
      simpa [h1] using pow_orderOf_eq_one x
    · exfalso; apply h11
      simpa [h1] using pow_orderOf_eq_one x
    · exact h1

private lemma mem_A0_iff_pow :
    ∀ x : ZMod 67, x ∈ A0 ↔ x ^ 33 = 1 ∧ x ^ 11 ≠ 1 ∧ x ^ 3 ≠ 1 := by
  decide +kernel

private lemma mem_A0_iff_orderOf (x : ZMod 67) :
    x ∈ A0 ↔ orderOf x = 33 := by
  rw [mem_A0_iff_pow x, orderOf_eq_33_iff]

private def mulLinear (b : ZMod 67) (cs : List (ZMod 67)) : List (ZMod 67) :=
  let n := cs.length
  List.ofFn (fun i : Fin (n + 1) =>
    (if i.val = 0 then (0 : ZMod 67) else cs.getD (i.val - 1) 0) -
    b * cs.getD i.val 0)

private def polyCoeffs : List (ZMod 67) → List (ZMod 67)
  | [] => [1]
  | b :: bs => mulLinear b (polyCoeffs bs)

private lemma getD_mulLinear (b : ZMod 67) (cs : List (ZMod 67)) (i : ℕ) :
    (mulLinear b cs).getD i 0 =
      (if i = 0 then (0 : ZMod 67) else cs.getD (i - 1) 0) - b * cs.getD i 0 := by
  dsimp only [mulLinear]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hi : i < cs.length + 1
  · rw [dif_pos hi]; rfl
  · rw [dif_neg hi]
    have hge : cs.length + 1 ≤ i := not_lt.mp hi
    have hne0 : i ≠ 0 := by omega
    have h1 : cs.length ≤ i - 1 := by omega
    have h2 : cs.length ≤ i := by omega
    simp [hne0, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private lemma coeff_prod_eq_polyCoeffs (L : List (ZMod 67)) :
    ∀ i : ℕ, ((L.map (fun b => (X - C b : Polynomial (ZMod 67)))).prod).coeff i =
      (polyCoeffs L).getD i 0 := by
  induction L with
  | nil =>
    intro i
    cases i with
    | zero => simp [polyCoeffs]
    | succ k => simp [polyCoeffs, Polynomial.coeff_one]
  | cons b bs ih =>
    intro i
    simp only [List.map_cons, List.prod_cons, polyCoeffs]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, getD_mulLinear]
    cases i with
    | zero =>
      simp only [↓reduceIte, zero_sub, Polynomial.coeff_X_mul_zero, ih 0]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul, ih k,
        ih (k + 1)]

private lemma coeff13_zero : (polyCoeffs L0).getD 13 0 = 0 := by decide +kernel

private lemma not_main :
    ¬ (∀ p m : ℕ, p.Prime → 0 < m → p ≡ 1 [MOD m] →
      ∀ A : Finset (ZMod p), (∀ a : ZMod p, a ∈ A ↔ orderOf a = m) →
        A.card = m.totient →
        ∀ a ∈ A, ∀ i < m.totient, (partialOrderFactor A a).coeff i ≠ 0) := by
  intro h
  have hspec := h 67 33 (by decide) (by decide) (by decide) A0 mem_A0_iff_orderOf A0_card
    (6 : ZMod 67) (by simp [A0]) 13 (by decide)
  apply hspec
  unfold partialOrderFactor
  rw [A0_erase_eq, List.prod_toFinset _ L0_nodup]
  have hmap : (L0.map (fun b => (X - C b : Polynomial (ZMod 67)))).prod =
      (L0.map (fun b => (X - C b : Polynomial (ZMod 67)))).prod := rfl
  rw [← Multiset.prod_coe, ← Multiset.map_coe]
  rw [show (Multiset.ofList L0).map (fun b => (X - C b : Polynomial (ZMod 67))) =
      Multiset.ofList (L0.map (fun b => (X - C b : Polynomial (ZMod 67)))) from rfl]
  rw [Multiset.prod_coe, coeff_prod_eq_polyCoeffs, coeff13_zero]

end OMA.S_mo_218348.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218348.main) :=
  OMA.S_mo_218348.Disproof.not_main
