import OMAStatements.S_mo_459055

namespace OMA.S_mo_459055.Proof

open Polynomial Finset

private lemma factor_eq (k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (r o : Fin k) :
    (∑ b : Fin k, C (edit μ o b) * X ^ (if r ≠ b then 1 else 0)) =
      if r = o then C (1 - μ) + C μ * X
      else C (μ / (k - 1 : ℝ)) + C (1 - μ / (k - 1 : ℝ)) * X := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  split_ifs with hro
  · subst hro
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hself : C (edit μ r r) * X ^ (if r ≠ r then 1 else 0) = C (1 - μ) := by
      simp [edit]
    rw [hself]
    congr 1
    have hrest : ∀ b ∈ (Finset.univ : Finset (Fin k)).erase r,
        C (edit μ r b) * X ^ (if r ≠ b then 1 else 0) = C (μ / (k - 1 : ℝ)) * X := by
      intro b hb
      have hne : r ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
      simp [edit, hne]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const]
    have hcard : ((Finset.univ : Finset (Fin k)).erase r).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    rw [hcard, nsmul_eq_mul, ← mul_assoc, ← C_eq_natCast, ← map_mul]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk1]
  · have hpair : ({r, o} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hpair, Finset.sum_pair hro]
    have h_r : C (edit μ o r) * X ^ (if r ≠ r then 1 else 0) = C (μ / (k - 1 : ℝ)) := by
      simp [edit, Ne.symm hro]
    have h_o : C (edit μ o o) * X ^ (if r ≠ o then 1 else 0) = C (1 - μ) * X := by
      simp [edit, hro]
    have hrest : ∀ b ∈ (Finset.univ : Finset (Fin k)) \ {r, o},
        C (edit μ o b) * X ^ (if r ≠ b then 1 else 0) = C (μ / (k - 1 : ℝ)) * X := by
      intro b hb
      have hnot := (Finset.mem_sdiff.mp hb).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hrb : r ≠ b := Ne.symm hnot.1
      have hob : o ≠ b := Ne.symm hnot.2
      simp [edit, hrb, hob]
    rw [h_r, h_o, Finset.sum_congr rfl hrest, Finset.sum_const]
    have hcard : ((Finset.univ : Finset (Fin k)) \ {r, o}).card = k - 2 := by
      rw [Finset.card_sdiff_of_subset hpair, Finset.card_fin, Finset.card_pair hro]
    rw [hcard, nsmul_eq_mul, ← mul_assoc, ← C_eq_natCast, ← map_mul]
    have hcomb : C (((k - 2 : ℕ) : ℝ) * (μ / ((k : ℝ) - 1))) * X + (C (μ / ((k : ℝ) - 1)) + C (1 - μ) * X) =
        C (μ / ((k : ℝ) - 1)) + C (1 - μ / ((k : ℝ) - 1)) * X := by
      have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk]; norm_num
      have hcoef : ((k - 2 : ℕ) : ℝ) * (μ / ((k : ℝ) - 1)) + (1 - μ) = 1 - μ / ((k : ℝ) - 1) := by
        rw [hcast]
        field_simp [hk1]
        ring
      rw [← hcoef, map_add]
      ring
    exact hcomb

private lemma gen_poly_eq (L k : ℕ) (hk : 2 ≤ k) (μ : ℝ) (ref old : Fin L → Fin k) :
    (∑ y : Fin L → Fin k, C (editMass μ old y) * X ^ (hammingDist ref y)) =
      distanceLaw L k (hammingDist ref old) μ := by
  have hprod_sum :
      (∏ i : Fin L, ∑ b : Fin k, C (edit μ (old i) b) * X ^ (if ref i ≠ b then 1 else 0)) =
        ∑ y : Fin L → Fin k, C (editMass μ old y) * X ^ (hammingDist ref y) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · unfold editMass
      exact (map_prod C (fun i => edit μ (old i) (y i)) Finset.univ).symm
    · congr 1
      rw [hammingDist, Finset.card_filter]
  rw [← hprod_sum]
  simp_rw [factor_eq k hk μ]
  set S_eq := (Finset.univ : Finset (Fin L)).filter (fun i => ref i = old i)
  set S_ne := (Finset.univ : Finset (Fin L)).filter (fun i => ref i ≠ old i)
  have hsplit : (∏ i : Fin L, if ref i = old i then C (1 - μ) + C μ * X
      else C (μ / (k - 1 : ℝ)) + C (1 - μ / (k - 1 : ℝ)) * X) =
      (∏ _i ∈ S_eq, (C (1 - μ) + C μ * X)) *
      (∏ _i ∈ S_ne, (C (μ / (k - 1 : ℝ)) + C (1 - μ / (k - 1 : ℝ)) * X)) := by
    rw [Finset.prod_ite]
  rw [hsplit, Finset.prod_const, Finset.prod_const]
  have hcard_ne : S_ne.card = hammingDist ref old := by
    simp [S_ne, hammingDist]
  have hcard_eq : S_eq.card = L - hammingDist ref old := by
    have hdisj : Disjoint S_eq S_ne := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S_eq ∪ S_ne = Finset.univ := by
      ext i
      simp only [S_eq, S_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em (ref i = old i)
    have hsum : S_eq.card + S_ne.card = L := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  rw [hcard_eq, hcard_ne]
  rfl

private lemma main_proof : ∀ L k : ℕ, 2≤k → ∀ μ : ℝ, 0≤μ → μ≤1 →
    ∀ ref old : Fin L → Fin k, ∀ z : ℤ,
    (∑ y : Fin L → Fin k, if (hammingDist ref old : ℤ) - hammingDist ref y = z
      then editMass μ old y else 0) =
    if z ≤ (hammingDist ref old : ℤ) then
      (distanceLaw L k (hammingDist ref old) μ).coeff (((hammingDist ref old : ℤ)-z).toNat)
    else 0 := by
  intro L k hk μ _ _ ref old z
  split_ifs with hz
  · rw [← gen_poly_eq L k hk μ ref old, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hiff : ((hammingDist ref old : ℤ) - z).toNat = hammingDist ref y ↔
        (hammingDist ref old : ℤ) - hammingDist ref y = z := by
      omega
    by_cases h : (hammingDist ref old : ℤ) - hammingDist ref y = z
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  · apply Finset.sum_eq_zero
    intro y _
    have hne : (hammingDist ref old : ℤ) - hammingDist ref y ≠ z := by omega
    rw [if_neg hne]

end OMA.S_mo_459055.Proof

theorem OMA.solution : type_of% @OMA.S_mo_459055.main :=
  OMA.S_mo_459055.Proof.main_proof
