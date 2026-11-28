import OMAStatements.S_mo_179231

open Polynomial
open scoped Polynomial

namespace OMA.S_mo_179231.Proof

private lemma not_irreducible_of_pow {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : 2 ≤ m)
    {g b : ℂ[X]} (hb : b ^ p = g) : ¬ Irreducible (X ^ m - C g) := by
  intro hirr
  rcases hpm with ⟨k, rfl⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hm
  set P : ℂ[X][X] := X ^ k - C b
  set Q : ℂ[X][X] := ∑ i ∈ Finset.range p, (X ^ k : ℂ[X][X]) ^ i * (C b) ^ (p - 1 - i)
  have hfac : P * Q = X ^ (p * k) - C g := by
    have hgeom := geom_sum₂_mul (X ^ k : ℂ[X][X]) (C b) p
    have hcomm : P * Q = Q * P := mul_comm P Q
    rw [hcomm]
    change (∑ i ∈ Finset.range p, (X ^ k : ℂ[X][X]) ^ i * (C b) ^ (p - 1 - i)) * (X ^ k - C b) = _
    rw [hgeom, ← pow_mul, mul_comm k p, ← map_pow, hb]
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C b hk_pos.ne'
  have hP_deg : P.natDegree = k := Polynomial.natDegree_X_pow_sub_C
  have hPQ_monic : (X ^ (p * k) - C g : ℂ[X][X]).Monic :=
    Polynomial.monic_X_pow_sub_C g (by nlinarith [hp.two_le])
  have hPQ_deg : (X ^ (p * k) - C g : ℂ[X][X]).natDegree = p * k :=
    Polynomial.natDegree_X_pow_sub_C
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hPQ_monic.ne_zero hfac.symm
  have hQ_deg : Q.natDegree = (p - 1) * k := by
    have hdeg := Polynomial.natDegree_mul hP_ne hQ_ne
    rw [hfac, hPQ_deg, hP_deg] at hdeg
    have hp1 : 1 ≤ p := hp.one_lt.le
    have : k + (p - 1) * k = p * k := by
      calc k + (p - 1) * k = 1 * k + (p - 1) * k := by ring
        _ = (1 + (p - 1)) * k := by rw [add_mul]
        _ = p * k := by rw [Nat.add_sub_cancel' hp1]
    omega
  have hnot_uP : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hnot_uQ : ¬ IsUnit Q := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hp2 : 2 ≤ p := hp.two_le
    have : 1 ≤ (p - 1) * k := Nat.mul_pos (by omega) hk_pos
    omega
  rcases hirr.isUnit_or_isUnit hfac.symm with huP | huQ
  · exact hnot_uP huP
  · exact hnot_uQ huQ

private lemma exists_pow_eq_complex (c : ℂ) {p : ℕ} (hp : 0 < p) : ∃ r : ℂ, r ^ p = c := by
  have hdeg : (X ^ p - C c : ℂ[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp c]
    exact_mod_cast hp.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ p - C c : ℂ[X]) hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma rootMultiplicity_pow_eq (f : ℂ[X]) (hf : f ≠ 0) (k : ℕ) (z : ℂ) :
    (f ^ k).rootMultiplicity z = k * f.rootMultiplicity z := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hroot
    simp [Polynomial.IsRoot] at hroot
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hf) hf), ih,
      add_mul, one_mul]

private lemma exists_pow_eq_poly_of_dvd_mult (g : ℂ[X]) (hg : g ≠ 0) {p : ℕ} (hp : 0 < p)
    (hdvd : ∀ z : ℂ, p ∣ g.rootMultiplicity z) : ∃ b : ℂ[X], b ^ p = g := by
  obtain ⟨r, hr⟩ := exists_pow_eq_complex g.leadingCoeff hp
  let b : ℂ[X] := C r * ∏ z ∈ g.roots.toFinset, (X - C z) ^ (g.roots.count z / p)
  refine ⟨b, ?_⟩
  have hsplit : g = C g.leadingCoeff * (g.roots.map (fun z => X - C z)).prod :=
    (IsAlgClosed.splits g).eq_prod_roots
  have hprod_finset : (g.roots.map (fun z => X - C z)).prod =
      ∏ z ∈ g.roots.toFinset, (X - C z) ^ (g.roots.count z) := by
    rw [Finset.prod_multiset_map_count]
  have hbp : b ^ p = C (r ^ p) * ∏ z ∈ g.roots.toFinset, (X - C z) ^ (g.roots.count z / p * p) := by
    dsimp only [b]
    rw [mul_pow, ← map_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl (fun z _ => ?_)
    rw [← pow_mul]
  conv_rhs => rw [hsplit, hprod_finset]
  rw [hbp, hr]
  congr 1
  refine Finset.prod_congr rfl (fun z _ => ?_)
  have hc : p ∣ g.roots.count z := by
    rw [Polynomial.count_roots]
    exact hdvd z
  rw [Nat.div_mul_cancel hc]

private lemma irreducible_of_no_pow {m : ℕ} (hm : 2 ≤ m) {g : ℂ[X]}
    (hno : ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : ℂ[X], b ^ p ≠ g) :
    Irreducible (X ^ m - C g) := by
  have hm_pos : 0 < m := by omega
  have hg_ne : g ≠ 0 := by
    intro hg0
    subst hg0
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    exact hno m.minFac hp hpm 0 (zero_pow hp.ne_zero)
  have hmonic : (X ^ m - C g : ℂ[X][X]).Monic := Polynomial.monic_X_pow_sub_C g hm_pos.ne'
  have hnot_unit : ¬ IsUnit (X ^ m - C g : ℂ[X][X]) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_pow_sub_C] at h0
    omega
  refine ⟨hnot_unit, ?_⟩
  intro P Q hPQ
  by_contra hneither
  push_neg at hneither
  obtain ⟨hP_nu, hQ_nu⟩ := hneither
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hPQ; exact hmonic.ne_zero hPQ
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ; exact hmonic.ne_zero hPQ
  have hlc_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hPQ
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hP_lc_unit : IsUnit P.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨Q.leadingCoeff, hlc_mul⟩
  have hQ_lc_unit : IsUnit Q.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨P.leadingCoeff, by rw [mul_comm]; exact hlc_mul⟩
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hPe : P = C P.leadingCoeff := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have h2 : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
      rw [h2]; exact h1
    exact hP_nu (hPe ▸ hP_lc_unit.map C)
  have hQ_deg_pos : 0 < Q.natDegree := by
    by_contra h0
    have hd0 : Q.natDegree = 0 := by omega
    have hQe : Q = C Q.leadingCoeff := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have h2 : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
      rw [h2]; exact h1
    exact hQ_nu (hQe ▸ hQ_lc_unit.map C)
  have hdeg_sum : P.natDegree + Q.natDegree = m := by
    have := congrArg Polynomial.natDegree hPQ
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul hP_ne hQ_ne] at this
    exact this.symm
  obtain ⟨u, hu⟩ := hP_lc_unit
  let P₁ : ℂ[X][X] := C ((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * P
  let Q₁ : ℂ[X][X] := C ((u : (ℂ[X])ˣ) : ℂ[X]) * Q
  have hPQ₁ : X ^ m - C g = P₁ * Q₁ := by
    dsimp only [P₁, Q₁]
    have hu_mul : C ((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * C ((u : (ℂ[X])ˣ) : ℂ[X]) = (1 : ℂ[X][X]) := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc X ^ m - C g = P * Q := hPQ
      _ = (C ((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * C ((u : (ℂ[X])ˣ) : ℂ[X])) * (P * Q) := by rw [hu_mul, one_mul]
      _ = (C ((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * P) * (C ((u : (ℂ[X])ˣ) : ℂ[X]) * Q) := by ring
  have hP₁_monic : P₁.Monic := by
    dsimp only [P₁]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact Units.inv_mul u
  have hP₁_deg : P₁.natDegree = P.natDegree := by
    dsimp only [P₁]
    exact Polynomial.natDegree_C_mul_of_mul_ne_zero (by rw [← hu, Units.inv_mul]; exact one_ne_zero)
  set d := P₁.natDegree
  have hd_pos : 0 < d := by omega
  have hd_lt : d < m := by omega
  let K := AlgebraicClosure (FractionRing ℂ[X])
  let φ : ℂ[X] →+* K := (algebraMap (FractionRing ℂ[X]) K).comp (algebraMap ℂ[X] (FractionRing ℂ[X]))
  have hφ_inj : Function.Injective φ :=
    (RingHom.injective (algebraMap (FractionRing ℂ[X]) K)).comp
      (IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]))
  let PK : K[X] := P₁.map φ
  let QK : K[X] := Q₁.map φ
  have hPK_monic : PK.Monic := hP₁_monic.map φ
  have hPK_deg : PK.natDegree = d := hP₁_monic.natDegree_map φ
  have hfacK : (X ^ m - C (φ g) : K[X]) = PK * QK := by
    have := congrArg (Polynomial.map φ) hPQ₁
    simpa [PK, QK, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_mul] using this
  have hPK_split : PK = (PK.roots.map (fun r => X - C r)).prod :=
    (IsAlgClosed.splits PK).eq_prod_roots_of_monic hPK_monic
  have hroots_card : PK.roots.card = d := by
    rw [← hPK_deg]
    exact (IsAlgClosed.splits PK).natDegree_eq_card_roots.symm
  have hroot_pow : ∀ r ∈ PK.roots, r ^ m = φ g := by
    intro r hr
    have hPr : PK.eval r = 0 := (Polynomial.mem_roots hPK_monic.ne_zero).mp hr
    have hXr : (X ^ m - C (φ g) : K[X]).eval r = 0 := by
      rw [hfacK, Polynomial.eval_mul, hPr, zero_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hXr
    exact hXr
  have heval0 : PK.eval 0 = (PK.roots.map (fun r => -r)).prod := by
    conv_lhs => rw [hPK_split]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun r _ => by simp)
  have hpow_K : (PK.eval 0) ^ m = ((-1 : K) ^ (m * d)) * (φ g) ^ d := by
    rw [heval0, ← Multiset.prod_map_pow]
    have hmap : PK.roots.map (fun r => (-r) ^ m) =
        PK.roots.map (fun _ => (-1 : K) ^ m * φ g) := by
      refine Multiset.map_congr rfl (fun r hr => ?_)
      rw [neg_eq_neg_one_mul, mul_pow, hroot_pow r hr]
    rw [hmap, Multiset.map_const', Multiset.prod_replicate, hroots_card, mul_pow, ← pow_mul]
  have hcoeff0_K : PK.eval 0 = φ (P₁.coeff 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  set c : ℂ[X] := P₁.coeff 0
  have hrel : c ^ m = (-1 : ℂ[X]) ^ (m * d) * g ^ d := by
    apply hφ_inj
    rw [map_pow, map_mul, map_pow, map_neg, map_one, map_pow, ← hcoeff0_K]
    exact hpow_K
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hm_pos.ne'] at hrel
    have hneg_ne : ((-1 : ℂ[X]) ^ (m * d)) ≠ 0 := pow_ne_zero _ (by simp)
    exact mul_ne_zero hneg_ne (pow_ne_zero d hg_ne) hrel.symm
  set g0 := Nat.gcd m d
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left d hm_pos
  have hg0_dvd_m : g0 ∣ m := Nat.gcd_dvd_left m d
  have hg0_dvd_d : g0 ∣ d := Nat.gcd_dvd_right m d
  have hg0_le_d : g0 ≤ d := Nat.le_of_dvd hd_pos hg0_dvd_d
  have hq_ge : 2 ≤ m / g0 := by
    have hm_eq : g0 * (m / g0) = m := Nat.mul_div_cancel' hg0_dvd_m
    have : 1 < m / g0 := by nlinarith
    omega
  set p := (m / g0).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_q : p ∣ m / g0 := Nat.minFac_dvd (m / g0)
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hg0_dvd_m)
  have hcop : Nat.Coprime (m / g0) (d / g0) := Nat.coprime_div_gcd_div_gcd hg0_pos
  have hdvd_mult : ∀ z : ℂ, p ∣ g.rootMultiplicity z := by
    intro z
    have hmult_lhs : (c ^ m).rootMultiplicity z = m * c.rootMultiplicity z :=
      rootMultiplicity_pow_eq c hc_ne m z
    have hmult_neg : ((-1 : ℂ[X]) ^ (m * d)).rootMultiplicity z = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      have h0 : ((-1 : ℂ[X]) ^ (m * d)).eval z = 0 := hroot
      simp only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h0
      exact pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0) h0
    have hmult_rhs : (((-1 : ℂ[X]) ^ (m * d)) * g ^ d).rootMultiplicity z =
        d * g.rootMultiplicity z := by
      have hne : ((-1 : ℂ[X]) ^ (m * d)) * g ^ d ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hg_ne)
      rw [Polynomial.rootMultiplicity_mul hne, hmult_neg, zero_add,
        rootMultiplicity_pow_eq g hg_ne d z]
    have hmult_eq : m * c.rootMultiplicity z = d * g.rootMultiplicity z := by
      rw [← hmult_lhs, ← hmult_rhs, hrel]
    have hdiv_eq : (m / g0) * c.rootMultiplicity z = (d / g0) * g.rootMultiplicity z := by
      have h1 : g0 * ((m / g0) * c.rootMultiplicity z) = g0 * ((d / g0) * g.rootMultiplicity z) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hg0_dvd_m, ← mul_assoc, Nat.mul_div_cancel' hg0_dvd_d]
        exact hmult_eq
      exact Nat.eq_of_mul_eq_mul_left hg0_pos h1
    have hq_dvd : (m / g0) ∣ g.rootMultiplicity z :=
      hcop.dvd_of_dvd_mul_left ⟨c.rootMultiplicity z, hdiv_eq.symm⟩
    exact dvd_trans hp_dvd_q hq_dvd
  obtain ⟨b, hb⟩ := exists_pow_eq_poly_of_dvd_mult g hg_ne hp_prime.pos hdvd_mult
  exact hno p hp_prime hp_dvd_m b hb

private lemma main_proof : ∀ (m : ℕ), 2 ≤ m → ∀ g : ℂ[X],
    Irreducible (X ^ m - C g) ↔
      ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : ℂ[X], b ^ p ≠ g := by
  intro m hm g
  constructor
  · intro hirr p hp hpm b hb
    exact not_irreducible_of_pow hp hpm hm hb hirr
  · exact irreducible_of_no_pow hm

end OMA.S_mo_179231.Proof

theorem OMA.solution : type_of% @OMA.S_mo_179231.main :=
  OMA.S_mo_179231.Proof.main_proof
