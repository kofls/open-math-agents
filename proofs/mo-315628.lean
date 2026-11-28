import OMAStatements.S_mo_315628

/-!
Disproof of MathOverflow 315628 (`mo-315628`):
Take `n = 3`, `m = 2`, and the permutation-invariant probability distribution `w` on `Fin 3 → Bool`
putting mass `1/2` on `000` (0 successes) and mass `1/6` on each of the three weight-2 strings
`110, 101, 011` (2 successes ≤ m).
Then `meanBit w 0 = meanBit w 1 = 1/3`, while `meanProduct w 0 1 = 1/6 > 1/9 = (1/3) * (1/3)`.
-/

namespace MO315628

open Finset

private noncomputable def w0 (x : Fin 3 → Bool) : ℝ :=
  if OMA.S_mo_315628.successes x = 0 then 1 / 2
  else if OMA.S_mo_315628.successes x = 2 then 1 / 6
  else 0

private lemma successes_comp_perm (x : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
    OMA.S_mo_315628.successes (x ∘ σ) = OMA.S_mo_315628.successes x :=
  Fintype.sum_equiv σ _ _ (fun _ => rfl)

private lemma w0_nonneg (x : Fin 3 → Bool) : 0 ≤ w0 x := by
  dsimp only [w0]
  split_ifs <;> norm_num

private lemma w0_symm (x : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) : w0 (x ∘ σ) = w0 x := by
  simp only [w0, successes_comp_perm]

private lemma w0_supp (x : Fin 3 → Bool) (hx : 0 < w0 x) : OMA.S_mo_315628.successes x ≤ 2 := by
  dsimp only [w0] at hx
  split_ifs at hx with h0 h2
  · omega
  · omega
  · linarith

private def bit3 (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ x : Fin 3 → Bool, f x) =
      f (bit3 false false false) + f (bit3 false false true) +
      f (bit3 false true false) + f (bit3 false true true) +
      f (bit3 true false false) + f (bit3 true false true) +
      f (bit3 true true false) + f (bit3 true true true) := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) := {
    toFun := fun p => bit3 p.1 p.2.1 p.2.2
    invFun := fun x => (x 0, x 1, x 2)
    left_inv := fun ⟨a, b, c⟩ => rfl
    right_inv := fun x => by
      funext i; fin_cases i <;> rfl
  }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private lemma w0_sum : (∑ x : Fin 3 → Bool, w0 x) = 1 := by
  rw [sum_fin3_bool]
  have h000 : OMA.S_mo_315628.successes (bit3 false false false) = 0 := by decide
  have h001 : OMA.S_mo_315628.successes (bit3 false false true) = 1 := by decide
  have h010 : OMA.S_mo_315628.successes (bit3 false true false) = 1 := by decide
  have h011 : OMA.S_mo_315628.successes (bit3 false true true) = 2 := by decide
  have h100 : OMA.S_mo_315628.successes (bit3 true false false) = 1 := by decide
  have h101 : OMA.S_mo_315628.successes (bit3 true false true) = 2 := by decide
  have h110 : OMA.S_mo_315628.successes (bit3 true true false) = 2 := by decide
  have h111 : OMA.S_mo_315628.successes (bit3 true true true) = 3 := by decide
  simp only [w0, h000, h001, h010, h011, h100, h101, h110, h111]
  norm_num

private lemma meanBit_0 : OMA.S_mo_315628.meanBit w0 0 = 1 / 3 := by
  dsimp only [OMA.S_mo_315628.meanBit]
  rw [sum_fin3_bool]
  have h000 : OMA.S_mo_315628.successes (bit3 false false false) = 0 := by decide
  have h001 : OMA.S_mo_315628.successes (bit3 false false true) = 1 := by decide
  have h010 : OMA.S_mo_315628.successes (bit3 false true false) = 1 := by decide
  have h011 : OMA.S_mo_315628.successes (bit3 false true true) = 2 := by decide
  have h100 : OMA.S_mo_315628.successes (bit3 true false false) = 1 := by decide
  have h101 : OMA.S_mo_315628.successes (bit3 true false true) = 2 := by decide
  have h110 : OMA.S_mo_315628.successes (bit3 true true false) = 2 := by decide
  have h111 : OMA.S_mo_315628.successes (bit3 true true true) = 3 := by decide
  simp only [w0, bit3, h000, h001, h010, h011, h100, h101, h110, h111]
  norm_num

private lemma meanBit_1 : OMA.S_mo_315628.meanBit w0 1 = 1 / 3 := by
  dsimp only [OMA.S_mo_315628.meanBit]
  rw [sum_fin3_bool]
  have h000 : OMA.S_mo_315628.successes (bit3 false false false) = 0 := by decide
  have h001 : OMA.S_mo_315628.successes (bit3 false false true) = 1 := by decide
  have h010 : OMA.S_mo_315628.successes (bit3 false true false) = 1 := by decide
  have h011 : OMA.S_mo_315628.successes (bit3 false true true) = 2 := by decide
  have h100 : OMA.S_mo_315628.successes (bit3 true false false) = 1 := by decide
  have h101 : OMA.S_mo_315628.successes (bit3 true false true) = 2 := by decide
  have h110 : OMA.S_mo_315628.successes (bit3 true true false) = 2 := by decide
  have h111 : OMA.S_mo_315628.successes (bit3 true true true) = 3 := by decide
  simp only [w0, bit3, h000, h001, h010, h011, h100, h101, h110, h111]
  norm_num

private lemma meanProduct_01 : OMA.S_mo_315628.meanProduct w0 0 1 = 1 / 6 := by
  dsimp only [OMA.S_mo_315628.meanProduct]
  rw [sum_fin3_bool]
  have h000 : OMA.S_mo_315628.successes (bit3 false false false) = 0 := by decide
  have h001 : OMA.S_mo_315628.successes (bit3 false false true) = 1 := by decide
  have h010 : OMA.S_mo_315628.successes (bit3 false true false) = 1 := by decide
  have h011 : OMA.S_mo_315628.successes (bit3 false true true) = 2 := by decide
  have h100 : OMA.S_mo_315628.successes (bit3 true false false) = 1 := by decide
  have h101 : OMA.S_mo_315628.successes (bit3 true false true) = 2 := by decide
  have h110 : OMA.S_mo_315628.successes (bit3 true true false) = 2 := by decide
  have h111 : OMA.S_mo_315628.successes (bit3 true true true) = 3 := by decide
  simp only [w0, bit3, h000, h001, h010, h011, h100, h101, h110, h111]
  norm_num

lemma disproof : ¬ (∀ (n m : ℕ), m < n →
    ∀ w : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
    (∀ (x : Fin n → Bool) (σ : Equiv.Perm (Fin n)), w (x ∘ σ) = w x) →
    (∀ x, 0 < w x → OMA.S_mo_315628.successes x ≤ m) →
    ∀ i j : Fin n, i ≠ j →
      OMA.S_mo_315628.meanProduct w i j ≤
        OMA.S_mo_315628.meanBit w i * OMA.S_mo_315628.meanBit w j) := by
  intro H
  have h := H 3 2 (by decide) w0 w0_nonneg w0_sum w0_symm w0_supp 0 1 (by decide)
  rw [meanProduct_01, meanBit_0, meanBit_1] at h
  norm_num at h

end MO315628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315628.main) := MO315628.disproof
