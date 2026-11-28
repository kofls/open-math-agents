import OMAStatements.S_mo_168514

/-!
Proof of MathOverflow 168514 (`mo-168514`):
For relatively prime integer polynomials `p, q : ℤ[X]`, Gauss's lemma implies their
images in `ℚ[X]` are coprime; clearing denominators in a Bézout identity yields a
nonzero integer `D` with `a * p + b * q = C D`, so `Int.gcd (p.eval n) (q.eval n) ∣ D`
and hence is bounded by `D` for all `n : ℤ`.
-/

namespace MO168514
open Polynomial

private lemma rat_poly_clear_denom (u : ℚ[X]) :
    ∃ (D : ℕ) (a : ℤ[X]), 0 < D ∧ a.map (Int.castRingHom ℚ) = C (D : ℚ) * u := by
  classical
  let D : ℕ := ∏ i ∈ u.support, (u.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (u.coeff i).pos
  have hdvd : ∀ i, (u.coeff i).den ∣ D := fun i => by
    by_cases hi : i ∈ u.support
    · exact Finset.dvd_prod_of_mem _ hi
    · rw [notMem_support_iff.mp hi]; simp
  let a : ℤ[X] := ∑ i ∈ u.support, monomial i ((u.coeff i).num * ((D / (u.coeff i).den : ℕ) : ℤ))
  refine ⟨D, a, hD_pos, ?_⟩
  ext i
  rw [coeff_map, coeff_C_mul]
  simp only [a, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ u.support
  · rw [if_pos hi]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hmul : ((u.coeff i).den : ℚ) * ((D / (u.coeff i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    have hden_ne : ((u.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u.coeff i).pos.ne'
    have hq : u.coeff i = ((u.coeff i).num : ℚ) / ((u.coeff i).den : ℚ) := (Rat.num_div_den (u.coeff i)).symm
    conv_rhs => rw [hq]
    field_simp [hden_ne]
    rw [← hmul]; ring
  · rw [if_neg hi, notMem_support_iff.mp hi]
    simp

private lemma relPrime_rat_of_int {p q : ℤ[X]} (hpq : IsRelPrime p q) :
    IsRelPrime (p.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ)) := by
  intro dQ hdp hdq
  by_cases hd0 : dQ = 0
  · subst hd0
    have hp0 : p.map (Int.castRingHom ℚ) = 0 := zero_dvd_iff.mp hdp
    have hq0 : q.map (Int.castRingHom ℚ) = 0 := zero_dvd_iff.mp hdq
    have hpZ : p = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa using hp0)
    have hqZ : q = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa using hq0)
    subst hpZ; subst hqZ
    have hu : IsUnit (0 : ℤ[X]) := hpq (dvd_refl 0) (dvd_refl 0)
    exact (not_isUnit_zero hu).elim
  · obtain ⟨D, dZ, hD_pos, hdZ_eq⟩ := rat_poly_clear_denom dQ
    have hdZ_ne : dZ ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hdZ_eq
      have hC_ne : (C (D : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne')
      exact (mul_ne_zero hC_ne hd0) hdZ_eq.symm
    have hprim : dZ.primPart.IsPrimitive := isPrimitive_primPart dZ
    have hcont_ne : dZ.content ≠ 0 := content_eq_zero_iff.not.mpr hdZ_ne
    have hdZ_fac : dZ = C dZ.content * dZ.primPart := eq_C_content_mul_primPart dZ
    have hprim_dvd_dQ : dZ.primPart.map (Int.castRingHom ℚ) ∣ dQ := by
      refine ⟨C ((dZ.content : ℚ) / (D : ℚ)), ?_⟩
      have h1 : dZ.map (Int.castRingHom ℚ) =
          C (dZ.content : ℚ) * dZ.primPart.map (Int.castRingHom ℚ) := by
        conv_lhs => rw [hdZ_fac]
        simp
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have h2 : C (D : ℚ) * dQ = C (dZ.content : ℚ) * dZ.primPart.map (Int.castRingHom ℚ) :=
        hdZ_eq.symm.trans h1
      calc dQ = C (D : ℚ)⁻¹ * (C (D : ℚ) * dQ) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hD_ne, C_1, one_mul]
        _ = C (D : ℚ)⁻¹ * (C (dZ.content : ℚ) * dZ.primPart.map (Int.castRingHom ℚ)) := by rw [h2]
        _ = dZ.primPart.map (Int.castRingHom ℚ) * C ((dZ.content : ℚ) / (D : ℚ)) := by
            rw [div_eq_mul_inv, C_mul]; ring
    have hprim_dvd_pQ : dZ.primPart.map (Int.castRingHom ℚ) ∣ p.map (Int.castRingHom ℚ) :=
      dvd_trans hprim_dvd_dQ hdp
    have hprim_dvd_qQ : dZ.primPart.map (Int.castRingHom ℚ) ∣ q.map (Int.castRingHom ℚ) :=
      dvd_trans hprim_dvd_dQ hdq
    have hprim_dvd_p : dZ.primPart ∣ p :=
      (hprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ) (q := p)).mpr hprim_dvd_pQ
    have hprim_dvd_q : dZ.primPart ∣ q :=
      (hprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ) (q := q)).mpr hprim_dvd_qQ
    have hunit_prim : IsUnit dZ.primPart := hpq hprim_dvd_p hprim_dvd_q
    have hunit_primQ : IsUnit (dZ.primPart.map (Int.castRingHom ℚ)) :=
      hunit_prim.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hunit_dZ : IsUnit (dZ.map (Int.castRingHom ℚ)) := by
      rw [hdZ_fac, Polynomial.map_mul, Polynomial.map_C]
      exact (isUnit_C.mpr (by simpa using hcont_ne)).mul hunit_primQ
    rw [hdZ_eq] at hunit_dZ
    exact isUnit_of_mul_isUnit_right hunit_dZ

lemma main_proof : ∀ p q : ℤ[X], Squarefree p → Squarefree q →
    IsRelPrime p q →
    ∃ B : ℕ, ∀ n : ℤ, Int.gcd (p.eval n) (q.eval n) ≤ B := by
  intro p q _ _ hpq
  have hrelQ : IsRelPrime (p.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ)) :=
    relPrime_rat_of_int hpq
  have hcopQ : IsCoprime (p.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ)) :=
    EuclideanDomain.isCoprime_of_dvd (fun h0 => by
      have hpZ : p = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa using h0.1)
      have hqZ : q = 0 := Polynomial.map_injective _ Int.cast_injective (by simpa using h0.2)
      subst hpZ; subst hqZ; exact not_isUnit_zero (hpq (dvd_refl 0) (dvd_refl 0)))
      (fun r hr _ hrp hrq => hr (hrelQ hrp hrq))
  obtain ⟨u, v, huv⟩ := hcopQ
  obtain ⟨D1, a, hD1, ha⟩ := rat_poly_clear_denom u
  obtain ⟨D2, b, hD2, hb⟩ := rat_poly_clear_denom v
  let D : ℕ := D1 * D2
  have hD_pos : 0 < D := Nat.mul_pos hD1 hD2
  have hbez : C (D2 : ℤ) * a * p + C (D1 : ℤ) * b * q = C (D : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, ha, hb, D]
    calc C (D2 : ℚ) * (C (D1 : ℚ) * u) * p.map (Int.castRingHom ℚ) +
          C (D1 : ℚ) * (C (D2 : ℚ) * v) * q.map (Int.castRingHom ℚ)
        = C ((D1 * D2 : ℕ) : ℚ) * (u * p.map (Int.castRingHom ℚ) + v * q.map (Int.castRingHom ℚ)) := by
          push_cast; rw [C_mul]; ring
      _ = C ((D1 * D2 : ℕ) : ℚ) * 1 := by rw [huv]
      _ = C ((D1 * D2 : ℕ) : ℚ) := mul_one _
  refine ⟨D, fun n => ?_⟩
  have hev : (C (D2 : ℤ) * a * p + C (D1 : ℤ) * b * q).eval n = (D : ℤ) := by
    rw [hbez, eval_C]
  simp only [eval_add, eval_mul, eval_C] at hev
  have hdvdZ : (Int.gcd (p.eval n) (q.eval n) : ℤ) ∣ (D : ℤ) := by
    rw [← hev]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hdvdN : Int.gcd (p.eval n) (q.eval n) ∣ D := Int.ofNat_dvd.mp hdvdZ
  exact Nat.le_of_dvd hD_pos hdvdN

end MO168514

theorem OMA.solution : type_of% @OMA.S_mo_168514.main := MO168514.main_proof
