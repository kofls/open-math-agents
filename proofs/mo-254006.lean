import OMAStatements.S_mo_254006

open Finset Filter Topology OMA.S_mo_254006

namespace OMA.S_mo_254006.Proof

private lemma lp_nonneg {d : ℕ} (p : ℝ) (u : V d) : 0 ≤ lp p u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma lp_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (u : V d) :
    (lp p u) ^ p = ∑ i : Fin d, |u i| ^ p := by
  unfold lp
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma lp_one {d : ℕ} (u : V d) : lp 1 u = ∑ i : Fin d, |u i| := by
  simp [lp]

private lemma lp_two_sq {d : ℕ} (u : V d) : (lp 2 u) ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
  have h := lp_rpow (by norm_num : (0 : ℝ) < 2) u
  have h2 : (lp 2 u) ^ (2 : ℝ) = (lp 2 u) ^ (2 : ℕ) := Real.rpow_two _
  rw [h2] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, sq_abs]

private lemma lp_two_eq_sqrt {d : ℕ} (u : V d) : lp 2 u = Real.sqrt (∑ i : Fin d, (u i) ^ 2) := by
  rw [← lp_two_sq u, Real.sqrt_sq (lp_nonneg 2 u)]

private lemma lp_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (u : V d) :
    lp p (fun i => c * u i) = |c| * lp p u := by
  unfold lp
  have hsum : ∑ i : Fin d, |c * u i| ^ p = |c| ^ p * ∑ i : Fin d, |u i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (u i))]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma lp_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : V d) :
    lp p (u + v) ≤ lp p u + lp p v := by
  unfold lp
  have hp0 : 0 < p := by linarith
  have h1 : (∑ i : Fin d, |(u + v) i| ^ p) ^ (1 / p) ≤
      (∑ i : Fin d, (|u i| + |v i|) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
      (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (u i) (v i)) hp0.le
  exact h1.trans (Real.Lp_add_le_of_nonneg (s := Finset.univ) hp
    (fun i _ => abs_nonneg (u i)) (fun i _ => abs_nonneg (v i)))

private lemma lp_le_of_le {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (u : V d) :
    lp q u ≤ lp p u := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases h0 : lp p u = 0
  · have hsum0 : ∑ i : Fin d, |u i| ^ p = 0 := by
      rw [← lp_rpow hp u, h0, Real.zero_rpow hp.ne']
    have hui0 : ∀ i : Fin d, u i = 0 := by
      intro i
      have hi : |u i| ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _).mp
          hsum0 i (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < |u i| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hne) p
      linarith
    have hq0 : lp q u = 0 := by
      unfold lp
      have hsum : ∑ i : Fin d, |u i| ^ q = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hui0 i, abs_zero, Real.zero_rpow hq.ne']
      rw [hsum, Real.zero_rpow (one_div_ne_zero hq.ne')]
    rw [hq0, h0]
  · have hpos : 0 < lp p u := lt_of_le_of_ne (lp_nonneg p u) (Ne.symm h0)
    have hsum_le : ∑ i : Fin d, (|u i| / lp p u) ^ q ≤ 1 := by
      have hterm : ∀ i : Fin d, (|u i| / lp p u) ^ q ≤ (|u i| / lp p u) ^ p := by
        intro i
        have hle1 : |u i| / lp p u ≤ 1 := by
          rw [div_le_one hpos]
          have h1 : |u i| ^ p ≤ (lp p u) ^ p := by
            rw [lp_rpow hp u]
            exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
          exact (Real.rpow_le_rpow_iff (abs_nonneg _) (lp_nonneg p u) hp).mp h1
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hpos.le) hle1 hp.le hpq
      calc ∑ i : Fin d, (|u i| / lp p u) ^ q
          ≤ ∑ i : Fin d, (|u i| / lp p u) ^ p := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin d, |u i| ^ p) / (lp p u) ^ p := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => Real.div_rpow (abs_nonneg _) hpos.le p
        _ = 1 := by rw [← lp_rpow hp u, div_self (Real.rpow_pos_of_pos hpos p).ne']
    have hq_le : (lp q u) ^ q ≤ (lp p u) ^ q := by
      rw [lp_rpow hq u]
      have hmul : (∑ i : Fin d, |u i| ^ q) / (lp p u) ^ q ≤ 1 := by
        rw [Finset.sum_div]
        convert hsum_le using 1
        refine Finset.sum_congr rfl fun i _ => (Real.div_rpow (abs_nonneg _) hpos.le q).symm
      exact (div_le_one (Real.rpow_pos_of_pos hpos q)).mp hmul
    exact (Real.rpow_le_rpow_iff (lp_nonneg q u) hpos.le hq).mp hq_le

private lemma lp_le_const_mul_lq {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (u : V d) :
    lp p u ≤ (d : ℝ) ^ (1 / p - 1 / q) * lp q u := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin d)))
    (f := fun i => |u i| ^ p) hr (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hpow : ∀ i : Fin d, (|u i| ^ p) ^ (q / p) = |u i| ^ q := by
    intro i
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne']
  simp_rw [hpow] at h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) h1 (by positivity : 0 ≤ 1 / q)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg d)] at h2
  have he1 : q / p * (1 / q) = 1 / p := by field_simp [hp.ne', hq.ne']
  have he2 : (q / p - 1) * (1 / q) = 1 / p - 1 / q := by field_simp [hp.ne', hq.ne']
  rw [he1, he2] at h2
  exact h2

private lemma lp_add_le_factor_lp_sub {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {u v : V d} (huv : perp u v) :
    lp p (u + v) ≤ (d : ℝ) ^ |1 / p - 1 / 2| * lp p (u - v) := by
  have hp0 : 0 < p := by linarith
  have h2eq : lp 2 (u + v) = lp 2 (u - v) := by
    rw [lp_two_eq_sqrt, lp_two_eq_sqrt]
    congr 1
    have h1 : ∑ i : Fin d, ((u + v) i) ^ 2 =
        (∑ i : Fin d, (u i) ^ 2) + 2 * (∑ i : Fin d, u i * v i) + (∑ i : Fin d, (v i) ^ 2) := by
      simp only [Pi.add_apply]
      calc ∑ i : Fin d, (u i + v i) ^ 2
          = ∑ i : Fin d, ((u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin d, (u i) ^ 2) + ∑ i : Fin d, 2 * (u i * v i) + ∑ i : Fin d, (v i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    have h2 : ∑ i : Fin d, ((u - v) i) ^ 2 =
        (∑ i : Fin d, (u i) ^ 2) - 2 * (∑ i : Fin d, u i * v i) + (∑ i : Fin d, (v i) ^ 2) := by
      simp only [Pi.sub_apply]
      calc ∑ i : Fin d, (u i - v i) ^ 2
          = ∑ i : Fin d, ((u i) ^ 2 - 2 * (u i * v i) + (v i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin d, (u i) ^ 2) - ∑ i : Fin d, 2 * (u i * v i) + ∑ i : Fin d, (v i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    rw [h1, h2, huv]
    ring
  rcases le_total p 2 with hp2 | h2p
  · have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 := by
      rw [abs_of_nonneg]
      have : (1 / 2 : ℝ) ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
      linarith
    rw [habs]
    calc lp p (u + v)
        ≤ (d : ℝ) ^ (1 / p - 1 / 2) * lp 2 (u + v) := lp_le_const_mul_lq hp0 hp2 (u + v)
      _ = (d : ℝ) ^ (1 / p - 1 / 2) * lp 2 (u - v) := by rw [h2eq]
      _ ≤ (d : ℝ) ^ (1 / p - 1 / 2) * lp p (u - v) :=
          mul_le_mul_of_nonneg_left (lp_le_of_le hp0 hp2 (u - v)) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
      rw [abs_of_nonpos (by
        have : (1 / p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2p
        linarith)]
      ring
    rw [habs]
    calc lp p (u + v)
        ≤ lp 2 (u + v) := lp_le_of_le (by norm_num) h2p (u + v)
      _ = lp 2 (u - v) := h2eq
      _ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * lp p (u - v) := lp_le_const_mul_lq (by norm_num) h2p (u - v)

private lemma general_lower {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ distances d p) :
    2 / (1 + (d : ℝ) ^ |1 / p - 1 / 2|) ≤ s := by
  rcases hs with ⟨u, v, hu, _, huv, rfl⟩
  have hp0 : 0 < p := by linarith
  have h2u : lp p (u + v + (u - v)) = 2 := by
    have heq : u + v + (u - v) = fun i => 2 * u i := by
      ext i; simp; ring
    rw [heq, lp_smul hp0 2 u, hu, mul_one]
    norm_num
  have htri : (2 : ℝ) ≤ lp p (u + v) + lp p (u - v) := by
    rw [← h2u]
    exact lp_add_le hp (u + v) (u - v)
  have hcmp := lp_add_le_factor_lp_sub hp huv
  have hden : 0 < 1 + (d : ℝ) ^ |1 / p - 1 / 2| := by
    have : 0 ≤ (d : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_nonneg (Nat.cast_nonneg d) _
    linarith
  rw [div_le_iff₀ hden]
  linarith

private lemma explicit_upper (m : ℕ) (hm : 0 < m) (p : ℝ) (hp : 1 ≤ p) :
    2 / (1 + (m : ℝ) ^ |1 - p / 2|) ^ (1 / p) ∈ distances (m + 1) p := by
  have hp0 : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let r : ℝ := Real.sqrt (m : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_pos
  have hr_sq : r ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hr_rpow : r ^ p = (m : ℝ) ^ (p / 2) := by
    rw [show r = (m : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (m : ℝ),
      ← Real.rpow_mul hm_pos.le]
    congr 1; ring
  let D : ℝ := (m : ℝ) ^ (p / 2) + (m : ℝ)
  have hD_pos : 0 < D := by positivity
  let c : ℝ := D ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hD_pos _
  have hcp : c ^ p = D⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul hD_pos.le]
    have hmul : -(1 / p) * p = -1 := by field_simp [hp0.ne']
    rw [hmul, Real.rpow_neg_one]
  let u : V (m + 1) := fun i => if i = 0 then c * r else c
  have hu_norm : lp p u = 1 := by
    have hpow : (lp p u) ^ p = 1 := by
      rw [lp_rpow hp0 u, Fin.sum_univ_succ]
      simp only [u, ↓reduceIte, Fin.succ_ne_zero]
      have htail : ∑ _i : Fin m, |c| ^ p = (m : ℝ) * c ^ p := by
        simp [abs_of_pos hc_pos]
      rw [htail, abs_of_pos (mul_pos hc_pos hr_pos), Real.mul_rpow hc_pos.le hr_pos.le,
        hr_rpow, mul_comm (m : ℝ) (c ^ p), ← mul_add, mul_comm (c ^ p), hcp, mul_inv_cancel₀ hD_pos.ne']
    exact (Real.rpow_left_inj (lp_nonneg p u) zero_le_one hp0.ne').mp (by rw [hpow, Real.one_rpow])
  rcases le_total p 2 with hp2 | h2p
  · let v : V (m + 1) := fun i => if i = 0 then -(c * r) else c
    have hv_norm : lp p v = 1 := by
      have hpow : (lp p v) ^ p = 1 := by
        rw [lp_rpow hp0 v, Fin.sum_univ_succ]
        simp only [v, ↓reduceIte, Fin.succ_ne_zero, abs_neg]
        have htail : ∑ _i : Fin m, |c| ^ p = (m : ℝ) * c ^ p := by
          simp [abs_of_pos hc_pos]
        rw [htail, abs_of_pos (mul_pos hc_pos hr_pos), Real.mul_rpow hc_pos.le hr_pos.le,
          hr_rpow, mul_comm (m : ℝ) (c ^ p), ← mul_add, mul_comm (c ^ p), hcp, mul_inv_cancel₀ hD_pos.ne']
      exact (Real.rpow_left_inj (lp_nonneg p v) zero_le_one hp0.ne').mp (by rw [hpow, Real.one_rpow])
    have huv : perp u v := by
      unfold perp
      rw [Fin.sum_univ_succ]
      simp only [u, v, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      nlinarith [hr_sq]
    refine ⟨u, v, hu_norm, hv_norm, huv, ?_⟩
    have hdiff : lp p (u - v) = 2 * c * r := by
      have hpow : (lp p (u - v)) ^ p = (2 * c * r) ^ p := by
        rw [lp_rpow hp0, Fin.sum_univ_succ]
        simp only [Pi.sub_apply, u, v, ↓reduceIte, Fin.succ_ne_zero, sub_self, abs_zero,
          Real.zero_rpow hp0.ne', Finset.sum_const_zero, add_zero]
        rw [show c * r - -(c * r) = 2 * c * r by ring, abs_of_pos (by positivity)]
      exact (Real.rpow_left_inj (lp_nonneg p _) (by positivity) hp0.ne').mp hpow
    rw [hdiff]
    have habs : |1 - p / 2| = 1 - p / 2 := abs_of_nonneg (by linarith)
    rw [habs]
    have hD_eq : D = (m : ℝ) ^ (p / 2) * (1 + (m : ℝ) ^ (1 - p / 2)) := by
      dsimp only [D]
      rw [mul_add, mul_one, ← Real.rpow_add hm_pos]
      have : p / 2 + (1 - p / 2) = 1 := by ring
      rw [this, Real.rpow_one]
    have hpow_eq : (2 / (1 + (m : ℝ) ^ (1 - p / 2)) ^ (1 / p)) ^ p = (2 * c * r) ^ p := by
      have h1 : 0 < 1 + (m : ℝ) ^ (1 - p / 2) := by positivity
      rw [Real.div_rpow (by norm_num) (Real.rpow_nonneg h1.le _),
        ← Real.rpow_mul h1.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [Real.mul_rpow (by positivity) hr_pos.le, Real.mul_rpow (by norm_num) hc_pos.le,
        hcp, hr_rpow, hD_eq]
      have hmp : (m : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp [hmp, h1.ne']
    exact (Real.rpow_left_inj (by positivity) (by positivity) hp0.ne').mp hpow_eq
  · let v : V (m + 1) := fun i => if i = 0 then c * r else -c
    have hv_norm : lp p v = 1 := by
      have hpow : (lp p v) ^ p = 1 := by
        rw [lp_rpow hp0 v, Fin.sum_univ_succ]
        simp only [v, ↓reduceIte, Fin.succ_ne_zero, abs_neg]
        have htail : ∑ _i : Fin m, |c| ^ p = (m : ℝ) * c ^ p := by
          simp [abs_of_pos hc_pos]
        rw [htail, abs_of_pos (mul_pos hc_pos hr_pos), Real.mul_rpow hc_pos.le hr_pos.le,
          hr_rpow, mul_comm (m : ℝ) (c ^ p), ← mul_add, mul_comm (c ^ p), hcp, mul_inv_cancel₀ hD_pos.ne']
      exact (Real.rpow_left_inj (lp_nonneg p v) zero_le_one hp0.ne').mp (by rw [hpow, Real.one_rpow])
    have huv : perp u v := by
      unfold perp
      rw [Fin.sum_univ_succ]
      simp only [u, v, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      nlinarith [hr_sq]
    refine ⟨u, v, hu_norm, hv_norm, huv, ?_⟩
    have hdiff_pow : (lp p (u - v)) ^ p = (m : ℝ) * (2 * c) ^ p := by
      rw [lp_rpow hp0, Fin.sum_univ_succ]
      simp only [Pi.sub_apply, u, v, ↓reduceIte, Fin.succ_ne_zero, sub_self, abs_zero,
        Real.zero_rpow hp0.ne', zero_add]
      have hterm : ∀ _i : Fin m, |c - -c| ^ p = (2 * c) ^ p := fun _ => by
        rw [show c - -c = 2 * c by ring, abs_of_pos (by positivity)]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    have habs : |1 - p / 2| = p / 2 - 1 := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have hD_eq : D = (m : ℝ) * (1 + (m : ℝ) ^ (p / 2 - 1)) := by
      dsimp only [D]
      rw [mul_add, mul_one, add_comm, ← Real.rpow_one_add' hm_pos.le (by linarith)]
      have : 1 + (p / 2 - 1) = p / 2 := by ring
      rw [this]
    have hpow_eq : (2 / (1 + (m : ℝ) ^ (p / 2 - 1)) ^ (1 / p)) ^ p = (lp p (u - v)) ^ p := by
      have h1 : 0 < 1 + (m : ℝ) ^ (p / 2 - 1) := by positivity
      rw [hdiff_pow, Real.div_rpow (by norm_num) (Real.rpow_nonneg h1.le _),
        ← Real.rpow_mul h1.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (by norm_num) hc_pos.le, hcp, hD_eq]
      field_simp [hm_pos.ne', h1.ne']
    exact (Real.rpow_left_inj (by positivity) (lp_nonneg p _) hp0.ne').mp hpow_eq

private lemma clause1 (p : ℝ) (hp : 1 ≤ p) :
    IsLeast (distances 2 p) (min ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 - 1 / p))) := by
  have hp0 : 0 < p := by linarith
  have hmem1 : (2 : ℝ) ^ (1 / p) ∈ distances 2 p := by
    let u : V 2 := ![1, 0]
    let v : V 2 := ![0, 1]
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · simp [lp, u, Fin.sum_univ_two, Real.zero_rpow hp0.ne']
    · simp [lp, v, Fin.sum_univ_two, Real.zero_rpow hp0.ne']
    · simp [perp, u, v, Fin.sum_univ_two]
    · simp only [lp, Pi.sub_apply, u, v, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, zero_sub, abs_one, abs_neg, Real.one_rpow]
      norm_num
  have hmem2 : (2 : ℝ) ^ (1 - 1 / p) ∈ distances 2 p := by
    have h := explicit_upper 1 (by omega) p hp
    simp only [Nat.cast_one, Real.one_rpow] at h
    have heq : (2 : ℝ) / (1 + 1) ^ (1 / p) = (2 : ℝ) ^ (1 - 1 / p) := by
      norm_num
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    rwa [heq] at h
  refine ⟨?_, ?_⟩
  · rcases le_total ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 - 1 / p)) with h | h
    · rw [min_eq_left h]; exact hmem1
    · rw [min_eq_right h]; exact hmem2
  · rintro s ⟨u, v, hu, hv, huv, rfl⟩
    have ha_sum : |u 0| ^ p + |u 1| ^ p = 1 := by
      have h := lp_rpow hp0 u
      rw [hu, Real.one_rpow, Fin.sum_univ_two] at h
      exact h.symm
    have hb_sum : |v 0| ^ p + |v 1| ^ p = 1 := by
      have h := lp_rpow hp0 v
      rw [hv, Real.one_rpow, Fin.sum_univ_two] at h
      exact h.symm
    have hperp : u 0 * v 0 + u 1 * v 1 = 0 := by
      simpa [perp, Fin.sum_univ_two] using huv
    have hab_eq : |u 0| * |v 0| = |u 1| * |v 1| := by
      rw [← abs_mul, ← abs_mul, show u 0 * v 0 = -(u 1 * v 1) by linarith, abs_neg]
    have hswap : |v 0| = |u 1| ∧ |v 1| = |u 0| := by
      by_cases hu0 : |u 0| = 0
      · have hu1 : |u 1| = 1 := by
          rw [hu0, Real.zero_rpow hp0.ne', zero_add] at ha_sum
          exact (Real.rpow_left_inj (abs_nonneg _) zero_le_one hp0.ne').mp (by rw [ha_sum, Real.one_rpow])
        rw [hu0, zero_mul, hu1, one_mul] at hab_eq
        have hv1 : |v 1| = 0 := hab_eq.symm
        have hv0 : |v 0| = 1 := by
          rw [hv1, Real.zero_rpow hp0.ne', add_zero] at hb_sum
          exact (Real.rpow_left_inj (abs_nonneg _) zero_le_one hp0.ne').mp (by rw [hb_sum, Real.one_rpow])
        exact ⟨by rw [hv0, hu1], by rw [hv1, hu0]⟩
      · have hu0_pos : 0 < |u 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hu0)
        by_cases hu1 : |u 1| = 0
        · have hv0 : |v 0| = 0 := by
            rw [hu1, zero_mul] at hab_eq
            exact (mul_eq_zero.mp hab_eq).resolve_left hu0
          have hv1 : |v 1| = 1 := by
            rw [hv0, Real.zero_rpow hp0.ne', zero_add] at hb_sum
            exact (Real.rpow_left_inj (abs_nonneg _) zero_le_one hp0.ne').mp (by rw [hb_sum, Real.one_rpow])
          have hu0_1 : |u 0| = 1 := by
            rw [hu1, Real.zero_rpow hp0.ne', add_zero] at ha_sum
            exact (Real.rpow_left_inj (abs_nonneg _) zero_le_one hp0.ne').mp (by rw [ha_sum, Real.one_rpow])
          exact ⟨by rw [hv0, hu1], by rw [hv1, hu0_1]⟩
        · have hu1_pos : 0 < |u 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hu1)
          let t : ℝ := |v 0| / |u 1|
          have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg _) hu1_pos.le
          have hv0_t : |v 0| = t * |u 1| := (div_mul_cancel₀ _ hu1).symm
          have hv1_t : |v 1| = t * |u 0| := by
            dsimp only [t]
            rw [div_mul_eq_mul_div, mul_comm |v 0|, hab_eq, mul_div_cancel_left₀ _ hu1]
          have htp : t ^ p = 1 := by
            rw [hv0_t, hv1_t, Real.mul_rpow ht_nn hu1_pos.le, Real.mul_rpow ht_nn hu0_pos.le,
              ← mul_add, add_comm (|u 1| ^ p), ha_sum, mul_one] at hb_sum
            exact hb_sum
          have ht1 : t = 1 := (Real.rpow_left_inj ht_nn zero_le_one hp0.ne').mp (by rw [htp, Real.one_rpow])
          rw [ht1, one_mul] at hv0_t hv1_t
          exact ⟨hv0_t, hv1_t⟩
    -- Now (lp p (u - v))^p = |u 0 - v 0|^p + |u 1 - v 1|^p, and by perp one is |a - b| and one is a + b!
    have hdiff_pow : (lp p (u - v)) ^ p =
        (abs (|u 0| - |u 1|)) ^ p + (|u 0| + |u 1|) ^ p := by
      rw [lp_rpow hp0, Fin.sum_univ_two]
      simp only [Pi.sub_apply]
      rcases le_total 0 (u 0 * v 0) with h0 | h0
      · have h1 : u 1 * v 1 ≤ 0 := by linarith
        have ha0 : |u 0 - v 0| = abs (|u 0| - |u 1|) := by
          rw [← hswap.1]
          have hsq : |u 0 - v 0| ^ 2 = (abs (|u 0| - |v 0|)) ^ 2 := by
            rw [sq_abs, sq_abs]
            have hmul : |u 0| * |v 0| = u 0 * v 0 := by rw [← abs_mul, abs_of_nonneg h0]
            linear_combination -sq_abs (u 0) - sq_abs (v 0) + 2 * hmul
          exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
        have ha1 : |u 1 - v 1| = |u 0| + |u 1| := by
          rw [← hswap.2, add_comm]
          have hsq : |u 1 - v 1| ^ 2 = (|u 1| + |v 1|) ^ 2 := by
            rw [sq_abs]
            have hmul : |u 1| * |v 1| = -(u 1 * v 1) := by rw [← abs_mul, abs_of_nonpos h1]
            linear_combination -sq_abs (u 1) - sq_abs (v 1) - 2 * hmul
          exact (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsq
        rw [ha0, ha1]
      · have h1 : 0 ≤ u 1 * v 1 := by linarith
        have ha0 : |u 0 - v 0| = |u 0| + |u 1| := by
          rw [← hswap.1]
          have hsq : |u 0 - v 0| ^ 2 = (|u 0| + |v 0|) ^ 2 := by
            rw [sq_abs]
            have hmul : |u 0| * |v 0| = -(u 0 * v 0) := by rw [← abs_mul, abs_of_nonpos h0]
            linear_combination -sq_abs (u 0) - sq_abs (v 0) - 2 * hmul
          exact (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsq
        have ha1 : |u 1 - v 1| = abs (|u 0| - |u 1|) := by
          rw [← hswap.2]
          conv_rhs => rw [abs_sub_comm]
          have hsq : |u 1 - v 1| ^ 2 = (abs (|u 1| - |v 1|)) ^ 2 := by
            rw [sq_abs, sq_abs]
            have hmul : |u 1| * |v 1| = u 1 * v 1 := by rw [← abs_mul, abs_of_nonneg h1]
            linear_combination -sq_abs (u 1) - sq_abs (v 1) + 2 * hmul
          exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
        rw [ha0, ha1, add_comm]
    set a := |u 0|
    set b := |u 1|
    have ha_nn : 0 ≤ a := abs_nonneg _
    have hb_nn : 0 ≤ b := abs_nonneg _
    set X := (a - b) ^ 2
    set Y := (a + b) ^ 2
    have hX_nn : 0 ≤ X := sq_nonneg _
    have hY_nn : 0 ≤ Y := sq_nonneg _
    have hXY : X + Y = 2 * (a ^ 2 + b ^ 2) := by dsimp only [X, Y]; ring
    have hXp : |a - b| ^ p = X ^ (p / 2) := by
      rw [show X = |a - b| ^ (2 : ℝ) by dsimp only [X]; rw [Real.rpow_two, sq_abs],
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    have hYp : (a + b) ^ p = Y ^ (p / 2) := by
      rw [show Y = (a + b) ^ (2 : ℝ) by dsimp only [Y]; rw [Real.rpow_two],
        ← Real.rpow_mul (add_nonneg ha_nn hb_nn)]
      congr 1; ring
    rw [hXp, hYp] at hdiff_pow
    rcases le_total p 2 with hp2 | h2p
    · refine le_trans (min_le_right _ _) ?_
      have hpow_ge : (2 : ℝ) ^ (p - 1) ≤ (lp p (u - v)) ^ p := by
        rw [hdiff_pow]
        have hsub : (X + Y) ^ (p / 2) ≤ X ^ (p / 2) + Y ^ (p / 2) :=
          Real.rpow_add_le_add_rpow hX_nn hY_nn (by positivity) (by linarith)
        have h2norm : (2 : ℝ) ^ (1 / 2 - 1 / p) ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
          have hc := lp_le_const_mul_lq (d := 2) (p := p) (q := 2) hp0 hp2 u
          rw [hu, lp_two_eq_sqrt, Fin.sum_univ_two, Real.sqrt_eq_rpow] at hc
          have hsq_eq : u 0 ^ 2 + u 1 ^ 2 = a ^ 2 + b ^ 2 := by
            simp only [a, b, sq_abs]
          rw [hsq_eq] at hc
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (1 / p - 1 / 2) := by positivity
          calc (2 : ℝ) ^ (1 / 2 - 1 / p)
              = ((2 : ℝ) ^ (1 / p - 1 / 2))⁻¹ := by
                rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
            _ ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
                rw [inv_le_iff_one_le_mul₀' hpos2]; exact hc
        have h2pow : (2 : ℝ) ^ (p / 2 - 1) ≤ (a ^ 2 + b ^ 2) ^ (p / 2) := by
          have h := Real.rpow_le_rpow (by positivity) h2norm hp0.le
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h
          have he1 : (1 / 2 - 1 / p) * p = p / 2 - 1 := by field_simp [hp0.ne']
          have he2 : (1 / 2 : ℝ) * p = p / 2 := by ring
          rw [he1, he2] at h
          exact h
        calc (2 : ℝ) ^ (p - 1)
            = (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2 - 1) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (p / 2) * (a ^ 2 + b ^ 2) ^ (p / 2) :=
              mul_le_mul_of_nonneg_left h2pow (by positivity)
          _ = (2 * (a ^ 2 + b ^ 2)) ^ (p / 2) :=
              (Real.mul_rpow (by norm_num) (by positivity)).symm
          _ = (X + Y) ^ (p / 2) := by rw [hXY]
          _ ≤ X ^ (p / 2) + Y ^ (p / 2) := hsub
      have hrhs : ((2 : ℝ) ^ (1 - 1 / p)) ^ p = (2 : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; field_simp [hp0.ne']
      exact (Real.rpow_le_rpow_iff (by positivity) (lp_nonneg p _) hp0).mp (by rwa [hrhs])
    · refine le_trans (min_le_left _ _) ?_
      have hpow_ge : (2 : ℝ) ≤ (lp p (u - v)) ^ p := by
        rw [hdiff_pow]
        have h1 : (X + Y) ^ (p / 2) ≤ (2 : ℝ) ^ (p / 2 - 1) * (X ^ (p / 2) + Y ^ (p / 2)) := by
          have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
            (s := (Finset.univ : Finset (Fin 2))) (f := ![X, Y]) (p := p / 2)
            (by linarith) (fun i _ => by fin_cases i <;> assumption)
          simpa [Fin.sum_univ_two] using h
        have ha2 : 1 ≤ a ^ 2 + b ^ 2 := by
          have ha_le1 : a ≤ 1 := by
            have : a ^ p ≤ 1 := by linarith [Real.rpow_nonneg hb_nn p]
            exact (Real.rpow_le_rpow_iff ha_nn zero_le_one hp0).mp (by rwa [Real.one_rpow])
          have hb_le1 : b ≤ 1 := by
            have : b ^ p ≤ 1 := by linarith [Real.rpow_nonneg ha_nn p]
            exact (Real.rpow_le_rpow_iff hb_nn zero_le_one hp0).mp (by rwa [Real.one_rpow])
          have h1a : a ^ p ≤ a ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' ha_nn ha_le1 (by norm_num) h2p
          have h1b : b ^ p ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hb_nn hb_le1 (by norm_num) h2p
          rw [Real.rpow_two] at h1a h1b
          linarith
        have h2pow : (2 : ℝ) ^ (p / 2) ≤ (X + Y) ^ (p / 2) := by
          rw [hXY]
          calc (2 : ℝ) ^ (p / 2) = (2 * 1) ^ (p / 2) := by norm_num
            _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ (p / 2) :=
                Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (p / 2 - 1) := by positivity
        have hmul : (2 : ℝ) ^ (p / 2 - 1) * 2 = (2 : ℝ) ^ (p / 2) := by
          calc (2 : ℝ) ^ (p / 2 - 1) * 2
              = (2 : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ (p / 2 - 1 + 1) := (Real.rpow_add (by norm_num) _ _).symm
            _ = (2 : ℝ) ^ (p / 2) := by congr 1; ring
        nlinarith [h1, h2pow, hmul]
      have hrhs : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one]
      exact (Real.rpow_le_rpow_iff (by positivity) (lp_nonneg p _) hp0).mp (by rwa [hrhs])

private lemma clause2 (m : ℕ) (hm : 0 < m) :
    IsLeast (distances (m + 1) 1) (2 / (1 + Real.sqrt m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · have h := explicit_upper m hm 1 le_rfl
    have heq : 2 / (1 + (m : ℝ) ^ |1 - (1 : ℝ) / 2|) ^ (1 / (1 : ℝ)) = 2 / (1 + Real.sqrt m) := by
      have habs : |1 - (1 : ℝ) / 2| = 1 / 2 := by norm_num
      rw [habs, div_one, Real.rpow_one, Real.sqrt_eq_rpow]
    rwa [heq] at h
  · rintro s ⟨u, v, hu, hv, huv, rfl⟩
    rw [lp_one] at hu hv ⊢
    let P : Finset (Fin (m + 1)) := Finset.univ.filter fun i => 0 < u i * v i
    let Q : Finset (Fin (m + 1)) := Finset.univ.filter fun i => ¬ 0 < u i * v i
    have hdisj : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : P ∪ Q = Finset.univ := by
      ext i
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em (0 < u i * v i))
    have hS_eq : ∑ i ∈ P, |u i| * |v i| = ∑ i ∈ Q, |u i| * |v i| := by
      have h0 : ∑ i ∈ P, u i * v i + ∑ i ∈ Q, u i * v i = 0 := by
        rw [← Finset.sum_union hdisj, hunion]
        exact huv
      have hP : ∑ i ∈ P, |u i| * |v i| = ∑ i ∈ P, u i * v i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : 0 < u i * v i := (Finset.mem_filter.mp hi).2
        rw [← abs_mul, abs_of_pos hpos]
      have hQ : ∑ i ∈ Q, |u i| * |v i| = -(∑ i ∈ Q, u i * v i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnp : u i * v i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
        rw [← abs_mul, abs_of_nonpos hnp]
      linarith
    have hdiff_P : ∀ i ∈ P, |u i - v i| = abs (|u i| - |v i|) := by
      intro i hi
      have hpos : 0 < u i * v i := (Finset.mem_filter.mp hi).2
      have hsq : |u i - v i| ^ 2 = (abs (|u i| - |v i|)) ^ 2 := by
        rw [sq_abs, sq_abs]
        have : |u i| * |v i| = u i * v i := by rw [← abs_mul, abs_of_pos hpos]
        nlinarith [sq_abs (u i), sq_abs (v i)]
      exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
    have hdiff_Q : ∀ i ∈ Q, |u i - v i| = |u i| + |v i| := by
      intro i hi
      have hnp : u i * v i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hsq : |u i - v i| ^ 2 = (|u i| + |v i|) ^ 2 := by
        rw [sq_abs]
        have : |u i| * |v i| = -(u i * v i) := by rw [← abs_mul, abs_of_nonpos hnp]
        nlinarith [sq_abs (u i), sq_abs (v i)]
      exact (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsq
    set x := ∑ i ∈ P, (|u i| + |v i|)
    set y := ∑ i ∈ Q, (|u i| + |v i|)
    set z := ∑ i ∈ P, abs (|u i| - |v i|)
    have hx_nn : 0 ≤ x := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hy_nn : 0 ≤ y := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hz_nn : 0 ≤ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hxy : x + y = 2 := by
      dsimp only [x, y]
      rw [← Finset.sum_union hdisj, hunion, Finset.sum_add_distrib, hu, hv]
      norm_num
    have hs_eq : ∑ i : Fin (m + 1), |(u - v) i| = y + z := by
      rw [← hunion, Finset.sum_union hdisj, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => hdiff_Q i hi
      · refine Finset.sum_congr rfl fun i hi => hdiff_P i hi
    rw [hs_eq]
    by_cases hP_empty : P = ∅
    · have hx0 : x = 0 := by simp [x, hP_empty]
      have hy2 : y = 2 := by linarith
      have hden : 1 ≤ 1 + Real.sqrt m := by linarith [Real.sqrt_nonneg (m : ℝ)]
      calc 2 / (1 + Real.sqrt m) ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ = 2 := div_one _
        _ ≤ y + z := by linarith
    · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
      have hP_le : P.card ≤ m := by
        by_contra hgt
        have hP_all : P.card = m + 1 := by
          have := Finset.card_le_univ P
          simp only [Fintype.card_fin] at this
          omega
        have hQ_empty : Q = ∅ := by
          have hcard : P.card + Q.card = m + 1 := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
          have hQ0 : Q.card = 0 := by omega
          exact Finset.card_eq_zero.mp hQ0
        have hS0 : ∑ i ∈ P, |u i| * |v i| = 0 := by rw [hS_eq, hQ_empty, Finset.sum_empty]
        rcases hP_ne with ⟨i0, hi0⟩
        have hpos : 0 < |u i0| * |v i0| := by
          rw [← abs_mul]; exact abs_pos.mpr (Finset.mem_filter.mp hi0).2.ne'
        have hge := Finset.single_le_sum (fun i _ => mul_nonneg (abs_nonneg (u i)) (abs_nonneg (v i))) hi0
        linarith
      have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
      have hP_le_m : (P.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hP_le
      have h4Sp : x ^ 2 / (m : ℝ) - z ^ 2 ≤ 4 * ∑ i ∈ P, |u i| * |v i| := by
        have hcs : x ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ P, (|u i| + |v i|) ^ 2 := by
          have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := P)
            (f := fun i => |u i| + |v i|) (p := 2) (by norm_num)
            (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          norm_num at h
          simpa [x] using h
        have hcs_m : x ^ 2 / (m : ℝ) ≤ ∑ i ∈ P, (|u i| + |v i|) ^ 2 := by
          rw [div_le_iff₀ hm_pos]
          calc x ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ P, (|u i| + |v i|) ^ 2 := hcs
            _ ≤ (m : ℝ) * ∑ i ∈ P, (|u i| + |v i|) ^ 2 :=
                mul_le_mul_of_nonneg_right hP_le_m (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = (∑ i ∈ P, (|u i| + |v i|) ^ 2) * (m : ℝ) := mul_comm _ _
        have hz_sq : ∑ i ∈ P, (abs (|u i| - |v i|)) ^ 2 ≤ z ^ 2 := by
          have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := P) (f := fun i => abs (|u i| - |v i|))
            (fun _ _ => abs_nonneg _)
          exact h
        have hid : 4 * ∑ i ∈ P, |u i| * |v i| =
            (∑ i ∈ P, (|u i| + |v i|) ^ 2) - ∑ i ∈ P, (abs (|u i| - |v i|)) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs]
          ring
        linarith
      have h4Sq : 4 * ∑ i ∈ Q, |u i| * |v i| ≤ y ^ 2 := by
        have h1 : 4 * ∑ i ∈ Q, |u i| * |v i| ≤ ∑ i ∈ Q, (|u i| + |v i|) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|u i| - |v i|)]
        have h2 : ∑ i ∈ Q, (|u i| + |v i|) ^ 2 ≤ y ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith
      have hsq_ineq : x ^ 2 ≤ (m : ℝ) * (y + z) ^ 2 := by
        have h1 : x ^ 2 / (m : ℝ) ≤ y ^ 2 + z ^ 2 := by linarith [hS_eq]
        have h2 : y ^ 2 + z ^ 2 ≤ (y + z) ^ 2 := by nlinarith
        exact (div_le_iff₀ hm_pos).mp (h1.trans h2) |>.trans_eq (mul_comm _ _)
      have hx_le : x ≤ Real.sqrt m * (y + z) := by
        have hsq : x ^ 2 ≤ (Real.sqrt m * (y + z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm_pos.le]
          exact hsq_ineq
        exact (sq_le_sq₀ hx_nn (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hy_nn hz_nn))).mp hsq
      have hden : 0 < 1 + Real.sqrt m := by positivity
      rw [div_le_iff₀ hden]
      nlinarith

private lemma clause3 (m : ℕ) (hm : 1 < m) : sInf (distances (m + 1) 1) < 1 := by
  have hl := clause2 m (by omega)
  rw [hl.csInf_eq]
  have hsq : (1 : ℝ) < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hm)
  rw [div_lt_one (by linarith)]
  linarith

private lemma clause4 (m : ℕ) (hm : 0 < m) : distances (m + 1) 2 = {Real.sqrt 2} := by
  ext s
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    rw [lp_two_eq_sqrt]
    congr 1
    have hu2 : ∑ i : Fin (m + 1), (u i) ^ 2 = 1 := by
      have h := lp_two_sq u; rw [hu] at h; norm_num at h; exact h.symm
    have hv2 : ∑ i : Fin (m + 1), (v i) ^ 2 = 1 := by
      have h := lp_two_sq v; rw [hv] at h; norm_num at h; exact h.symm
    have hexp : ∑ i : Fin (m + 1), ((u - v) i) ^ 2 =
        (∑ i : Fin (m + 1), (u i) ^ 2) - 2 * (∑ i : Fin (m + 1), u i * v i) +
          (∑ i : Fin (m + 1), (v i) ^ 2) := by
      simp only [Pi.sub_apply]
      calc ∑ i : Fin (m + 1), (u i - v i) ^ 2
          = ∑ i : Fin (m + 1), ((u i) ^ 2 - 2 * (u i * v i) + (v i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin (m + 1), (u i) ^ 2) - ∑ i : Fin (m + 1), 2 * (u i * v i) +
              ∑ i : Fin (m + 1), (v i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    rw [hexp, hu2, hv2, huv]
    ring
  · rintro rfl
    have h := explicit_upper m hm 2 (by norm_num)
    have heq : 2 / (1 + (m : ℝ) ^ |1 - (2 : ℝ) / 2|) ^ (1 / (2 : ℝ)) = Real.sqrt 2 := by
      have h0 : |1 - (2 : ℝ) / 2| = 0 := by norm_num
      rw [h0, Real.rpow_zero]
      norm_num
      rw [← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', Real.mul_self_sqrt (by norm_num)]
    rwa [heq] at h

private lemma clause5 (m : ℕ) (p : ℝ) (hm : 0 < m) (hp : 1 ≤ p) :
    2 / (1 + ((m + 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2|) ≤ sInf (distances (m + 1) p) ∧
    2 / (1 + (m : ℝ) ^ |1 - p / 2|) ^ (1 / p) ∈ distances (m + 1) p := by
  have hmem := explicit_upper m hm p hp
  refine ⟨?_, hmem⟩
  exact le_csInf ⟨_, hmem⟩ fun s hs => general_lower hp hs

private lemma clause6 (p : ℝ) (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2| * sInf (distances (m + 1) p))
      Filter.atTop (nhds 2) ∧
    Filter.Tendsto (fun m : ℕ => sInf (distances (m + 1) p)) Filter.atTop (nhds 0) := by
  have hp0 : 0 < p := by linarith
  set α : ℝ := |1 / p - 1 / 2|
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [abs_pos]
    intro h0
    apply hp2
    have : 1 / p = 1 / 2 := sub_eq_zero.mp h0
    field_simp [hp0.ne'] at this
    linarith
  have hβ_eq : |1 - p / 2| = p * α := by
    dsimp only [α]
    have heq : 1 - p / 2 = p * (1 / p - 1 / 2) := by field_simp [hp0.ne']
    rw [heq, abs_mul, abs_of_pos hp0]
  have hlower_tend : Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ α * (2 / (1 + ((m + 1 : ℕ) : ℝ) ^ α)))
      Filter.atTop (nhds 2) := by
    have hinv : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ α)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_rpow_atTop hα_pos).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)) |>.inv_tendsto_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => 2 / ((((m + 1 : ℕ) : ℝ) ^ α)⁻¹ + 1))
        Filter.atTop (nhds (2 / (0 + 1))) :=
      tendsto_const_nhds.div (hinv.add tendsto_const_nhds) (by norm_num)
    simp only [zero_add, div_one] at h2
    refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ => ?_⟩)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    field_simp [hpos.ne']
  have hupper_tend : Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ α * (2 / (1 + (m : ℝ) ^ |1 - p / 2|) ^ (1 / p)))
      Filter.atTop (nhds 2) := by
    have hratio : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ α)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun m : ℕ => 1 + (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h0
        refine h0.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hm0]
      have hcont : ContinuousAt (fun x : ℝ => x ^ α) 1 :=
        Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
      simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp h1
    have hinv_m : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ (p * α))⁻¹) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_atTop (mul_pos hp0 hα_pos)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hden_tend : Filter.Tendsto (fun m : ℕ => (((m : ℝ) ^ (p * α))⁻¹ + 1) ^ (1 / p))
        Filter.atTop (nhds 1) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / p)) 1 :=
        Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ (p * α))⁻¹ + 1) Filter.atTop (nhds 1) := by
        simpa using hinv_m.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp h1
    have hquot : Filter.Tendsto
        (fun m : ℕ => 2 * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ α /
          (((m : ℝ) ^ (p * α))⁻¹ + 1) ^ (1 / p))
        Filter.atTop (nhds (2 * 1 / 1)) :=
      (tendsto_const_nhds.mul hratio).div hden_tend one_ne_zero
    rw [mul_one, div_one] at hquot
    refine hquot.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmp_pos : 0 < (m : ℝ) ^ (p * α) := Real.rpow_pos_of_pos hm_pos _
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [hβ_eq]
    have hfact : (1 + (m : ℝ) ^ (p * α)) ^ (1 / p) =
        (m : ℝ) ^ α * (((m : ℝ) ^ (p * α))⁻¹ + 1) ^ (1 / p) := by
      have hmul : 1 + (m : ℝ) ^ (p * α) = (m : ℝ) ^ (p * α) * (((m : ℝ) ^ (p * α))⁻¹ + 1) := by
        field_simp [hmp_pos.ne']
      rw [hmul, Real.mul_rpow hmp_pos.le (by positivity), ← Real.rpow_mul hm_pos.le]
      congr 2
      field_simp [hp0.ne']
    dsimp only
    rw [hfact, Real.div_rpow hm1_pos.le hm_pos.le]
    have hma_ne : (m : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hm_pos α).ne'
    have hd_ne : (((m : ℝ) ^ (p * α))⁻¹ + 1) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hma_ne, hd_ne]
  have htend2 : Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ α * sInf (distances (m + 1) p))
      Filter.atTop (nhds 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend hupper_tend ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
      exact mul_le_mul_of_nonneg_left (clause5 m p hm hp).1 (by positivity)
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
      have h5 := clause5 m p hm hp
      have hbdd : BddBelow (distances (m + 1) p) :=
        ⟨0, fun s hs => by rcases hs with ⟨u, v, _, _, _, rfl⟩; exact lp_nonneg p (u - v)⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd h5.2) (by positivity)
  refine ⟨htend2, ?_⟩
  have hinv : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ α)⁻¹) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_atTop hα_pos).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).inv_tendsto_atTop
  have hmul : Filter.Tendsto
      (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ α)⁻¹ *
        (((m + 1 : ℕ) : ℝ) ^ α * sInf (distances (m + 1) p)))
      Filter.atTop (nhds (0 * 2)) := hinv.mul htend2
  rw [zero_mul] at hmul
  refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ => ?_⟩)
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) α
  field_simp [hpos.ne']

private lemma solve :
    (∀ p : ℝ, 1 ≤ p → IsLeast (distances 2 p) (min ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 - 1 / p)))) ∧
    (∀ m : ℕ, 0 < m → IsLeast (distances (m + 1) 1) (2 / (1 + Real.sqrt m))) ∧
    (∀ m : ℕ, 1 < m → sInf (distances (m + 1) 1) < 1) ∧
    (∀ m : ℕ, 0 < m → distances (m + 1) 2 = {Real.sqrt 2}) ∧
    (∀ (m : ℕ) (p : ℝ), 0 < m → 1 ≤ p →
      2 / (1 + ((m + 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2|) ≤ sInf (distances (m + 1) p) ∧
      2 / (1 + (m : ℝ) ^ |1 - p / 2|) ^ (1 / p) ∈ distances (m + 1) p) ∧
    (∀ p : ℝ, 1 ≤ p → p ≠ 2 → Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ |1 / p - 1 / 2| * sInf (distances (m + 1) p)) Filter.atTop (nhds 2) ∧
      Filter.Tendsto (fun m : ℕ => sInf (distances (m + 1) p)) Filter.atTop (nhds 0)) :=
  ⟨clause1, clause2, clause3, clause4, fun m p hm hp => clause5 m p hm hp, clause6⟩

end OMA.S_mo_254006.Proof

theorem OMA.solution : type_of% @OMA.S_mo_254006.main :=
  OMA.S_mo_254006.Proof.solve
