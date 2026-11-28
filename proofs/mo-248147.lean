import OMAStatements.S_mo_248147

namespace OMA.Proof_mo_248147

open Finset OMA.S_mo_248147

private lemma sum_column_eq_atom {k : ℕ} (a b : Mask k) :
    (∑ j : Fin k, if b j then column a j else (0 : Overlaps k)) = atom a b := by
  ext i l
  simp only [Finset.sum_apply, atom]
  rw [Finset.sum_eq_single l]
  · cases b l <;> simp [column]
  · intro j _ hjl
    cases b j <;> simp [column, Ne.symm hjl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

private lemma factor_eq_sum {k : ℕ} (a : Mask k) :
    factor a = ∑ b : Mask k, AddMonoidAlgebra.single (atom a b) (1 : ℕ) := by
  unfold factor
  have hterm : ∀ j : Fin k,
      (1 : Count k) + AddMonoidAlgebra.single (column a j) 1 =
        ∑ bj : Bool, AddMonoidAlgebra.single (if bj then column a j else (0 : Overlaps k)) (1 : ℕ) := by
    intro j
    rw [Fintype.sum_bool]
    simp [AddMonoidAlgebra.one_def, add_comm]
  simp_rw [hterm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, sum_column_eq_atom]

private lemma prod_factor_eq_sum {d k : ℕ} (a : Fin d → Mask k) :
    (∏ t : Fin d, factor (a t)) =
      ∑ b : Fin d → Mask k, AddMonoidAlgebra.single (overlaps a b) (1 : ℕ) := by
  simp_rw [factor_eq_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rfl

private lemma sum_factor_pow_eq_sum (d k : ℕ) :
    (∑ a : Mask k, factor a) ^ d =
      ∑ z : Fin d → Mask k × Mask k,
        AddMonoidAlgebra.single (overlaps (fun t => (z t).1) (fun t => (z t).2)) (1 : ℕ) := by
  have hsingle : (∑ a : Mask k, factor a) =
      ∑ p : Mask k × Mask k, AddMonoidAlgebra.single (atom p.1 p.2) (1 : ℕ) := by
    simp_rw [factor_eq_sum]
    rw [Fintype.sum_prod_type]
  rw [hsingle, show (∑ p : Mask k × Mask k, AddMonoidAlgebra.single (atom p.1 p.2) (1 : ℕ)) ^ d =
      ∏ _t : Fin d, ∑ p : Mask k × Mask k, AddMonoidAlgebra.single (atom p.1 p.2) (1 : ℕ) by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  have hprod : (∏ _t : Fin d, ∑ p : Mask k × Mask k, AddMonoidAlgebra.single (atom p.1 p.2) (1 : ℕ)) =
      ∑ z : Fin d → Mask k × Mask k,
        ∏ t : Fin d, AddMonoidAlgebra.single (atom (z t).1 (z t).2) (1 : ℕ) :=
    Fintype.prod_sum (fun (_ : Fin d) (p : Mask k × Mask k) =>
      AddMonoidAlgebra.single (atom p.1 p.2) (1 : ℕ))
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rfl

private lemma mapDomain_finset_sum {ι G₁ G₂ R : Type*} [Semiring R]
    (s : Finset ι) (h : G₁ → G₂) (c : ι → AddMonoidAlgebra R G₁) :
    AddMonoidAlgebra.mapDomain h (∑ i ∈ s, c i) = ∑ i ∈ s, AddMonoidAlgebra.mapDomain h (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.mapDomain_add, ih, Finset.sum_insert ha]

private lemma coeff_finset_sum {ι G R : Type*} [Semiring R]
    (s : Finset ι) (c : ι → AddMonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, c i).coeff g = ∑ i ∈ s, (c i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma push_sum_single {T : Type*} [Fintype T] {k : ℕ}
    (f : ℕ → ℝ) (h : T → Overlaps k) (s : ℝ) :
    push f (∑ t : T, AddMonoidAlgebra.single (h t) (1 : ℕ)) s =
      countAt (fun t => score f (h t)) s := by
  classical
  unfold push countAt
  rw [mapDomain_finset_sum]
  simp_rw [AddMonoidAlgebra.mapDomain_single]
  rw [coeff_finset_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hst : score f (h t) = s
  · rw [if_pos hst, hst]
    simp only [AddMonoidAlgebra.coeff, AddMonoidAlgebra.single, Finsupp.single_eq_same]
  · rw [if_neg hst]
    simp only [AddMonoidAlgebra.coeff, AddMonoidAlgebra.single, Finsupp.single_eq_of_ne (Ne.symm hst)]

theorem solved : ∀ (d k : ℕ) (f : ℕ → ℝ) (s : ℝ),
    (∀ a : Fin d → Mask k,
      countAt (fun b => score f (overlaps a b)) s =
        push f (∏ t, factor (a t)) s) ∧
    countAt (fun z : Fin d → Mask k × Mask k =>
      score f (overlaps (fun t => (z t).1) (fun t => (z t).2))) s =
      push f ((∑ a : Mask k, factor a) ^ d) s := by
  intro d k f s
  constructor
  · intro a
    rw [prod_factor_eq_sum, push_sum_single]
  · rw [sum_factor_pow_eq_sum, push_sum_single]

end OMA.Proof_mo_248147

theorem OMA.solution : type_of% @OMA.S_mo_248147.main :=
  OMA.Proof_mo_248147.solved
