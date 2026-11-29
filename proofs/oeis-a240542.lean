import OMAStatements.S_oeis_a240542

namespace OMA.P_oeis_a240542

open OMA.S_oeis_a240542

private lemma sqrt_cond_iff (n d : ℕ) (hn : 1 ≤ n) :
    (Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ))) ↔
      n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have h2n0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  rw [Real.sqrt_le_left hd0, Real.lt_sqrt hd0]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by linarith
    constructor
    · exact_mod_cast h1'
    · exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    have h1' : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast h1
    have h2' : (d : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, h2'⟩

private lemma T_diff (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (if k * (k + 1) / 2 ≤ n then (T n k : ℤ) else 0) -
      (if k * (k + 1) / 2 ≤ n - 1 then (T (n - 1) k : ℤ) else 0) =
    if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0 := by
  set t := k * (k + 1) / 2
  by_cases hle : t ≤ n
  · by_cases heq : t = n
    · rw [if_pos hle, if_neg (by omega), if_pos ⟨hle, by rw [heq, Nat.sub_self]; exact dvd_zero k⟩]
      unfold T
      change (((n - t) / k + 1 : ℕ) : ℤ) - 0 = 1
      rw [heq, Nat.sub_self, Nat.zero_div]; norm_num
    · have hle1 : t ≤ n - 1 := by omega
      rw [if_pos hle, if_pos hle1]
      unfold T
      change (((n - t) / k + 1 : ℕ) : ℤ) - (((n - 1 - t) / k + 1 : ℕ) : ℤ) = _
      have hsub : n - t = (n - 1 - t) + 1 := by omega
      by_cases hdvd : k ∣ (n - t)
      · rw [if_pos ⟨hle, hdvd⟩]
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hd1 : (n - t) / k = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
        have hd2 : (n - 1 - t) / k = q - 1 := by
          have : n - 1 - t = k * (q - 1) + (k - 1) := by
            have : k * (q - 1) + k = k * q := by
              rw [← mul_add_one, Nat.sub_add_cancel hq1]
            omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hd1, hd2]; omega
      · rw [if_neg (fun h => hdvd h.2)]
        have hrem : (n - t) % k ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hdiv : (n - t) / k = (n - 1 - t) / k := by
          set q := (n - 1 - t) / k
          set r := (n - 1 - t) % k
          have h1 : n - 1 - t = k * q + r := (Nat.div_add_mod _ _).symm
          have hr : r < k := Nat.mod_lt _ (by omega)
          have hr' : r + 1 < k := by
            by_contra hge
            have hreq : r + 1 = k := by omega
            apply hrem
            have : n - t = k * (q + 1) := by rw [hsub, h1]; ring_nf; omega
            rw [this, Nat.mul_mod_right]
          have : n - t = k * q + (r + 1) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr', add_zero]
        rw [hdiv, sub_self]
  · rw [if_neg hle, if_neg (by omega), if_neg (fun h => hle h.1), sub_self]

private lemma odd_tri_cond (n k : ℕ) (hk : 1 ≤ k) (hodd : Odd k) :
    (k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2)) ↔
      k ∣ n ∧ k ^ 2 < 2 * n := by
  rcases hodd with ⟨m, rfl⟩
  have ht : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
    have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
    omega
  rw [ht]
  constructor
  · rintro ⟨hle, ⟨q, hq⟩⟩
    have hn : n = (2 * m + 1) * (m + 1 + q) := by
      have : n = (2 * m + 1) * (m + 1) + (2 * m + 1) * q := by omega
      linarith
    refine ⟨⟨m + 1 + q, hn⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨q, hq⟩, hsq⟩
    have hmq : m + 1 ≤ q := by nlinarith
    refine ⟨by nlinarith, ⟨q - (m + 1), ?_⟩⟩
    have : (2 * m + 1) * (m + 1) + (2 * m + 1) * (q - (m + 1)) = (2 * m + 1) * q := by
      rw [← mul_add, Nat.add_sub_cancel' hmq]
    omega

private lemma even_tri_cond (n m : ℕ) (hm : 1 ≤ m) :
    ((2 * m) * (2 * m + 1) / 2 ≤ n ∧ (2 * m) ∣ (n - (2 * m) * (2 * m + 1) / 2)) ↔
      m ∣ n ∧ Odd (n / m) ∧ (2 * m) ^ 2 < 2 * n := by
  have ht : (2 * m) * (2 * m + 1) / 2 = m * (2 * m + 1) := by
    have : (2 * m) * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
    omega
  rw [ht]
  constructor
  · rintro ⟨hle, ⟨q, hq⟩⟩
    have hn : n = m * (2 * (m + q) + 1) := by
      have : n = m * (2 * m + 1) + 2 * m * q := by omega
      linarith
    have hdiv : n / m = 2 * (m + q) + 1 := by
      rw [hn, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨⟨2 * (m + q) + 1, hn⟩, ⟨m + q, hdiv⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨d, hd⟩, hodd, hsq⟩
    have hdiv : n / m = d := by rw [hd, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv] at hodd
    rcases hodd with ⟨r, rfl⟩
    have hmr : m ≤ r := by nlinarith
    refine ⟨by nlinarith, ⟨r - m, ?_⟩⟩
    have : m * (2 * m + 1) + 2 * m * (r - m) = m * (2 * r + 1) := by
      have : 2 * m * (r - m) + 2 * m * m = 2 * m * r := by
        rw [← mul_add, Nat.sub_add_cancel hmr]
      linarith
    omega

private theorem proof : ∀ n : ℕ, 1 ≤ n → a n - a (n - 1) = (md n : ℤ) := by
  intro n hn
  -- Step 1: express a n - a (n - 1) as sum over Icc 1 n of (-1)^(k+1) * [tri cond]
  have hdiff : a n - a (n - 1) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (k + 1) *
          (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) := by
    unfold a
    have ha1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n),
          (-1 : ℤ) ^ (k + 1) * (T n k : ℤ) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n then (T n k : ℤ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have ha2 : ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => k * (k + 1) / 2 ≤ n - 1),
          (-1 : ℤ) ^ (k + 1) * (T (n - 1) k : ℤ) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n - 1 then (T (n - 1) k : ℤ) else 0) := by
      rw [Finset.sum_filter]
      have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      · intro k hk hkn
        rw [Finset.mem_Icc] at hk hkn
        have hkn' : k = n := by omega
        rw [hkn']
        have hnot : ¬ (n * (n + 1) / 2 ≤ n - 1) := by
          have : 2 * n ≤ n * (n + 1) := by nlinarith
          omega
        simp [hnot]
    rw [ha1, ha2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← mul_sub, T_diff n k hk.1 hn]
  rw [hdiff]
  -- Factor n = 2^e * U with U odd
  let e := n.factorization 2
  let U := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ e * U := (Nat.mul_div_cancel' h2e_dvd).symm
  have hU_odd : Odd U := by
    have hndvd : ¬ 2 ∣ U := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n ≠ 0)
    exact Nat.odd_iff.mpr (by omega)
  have hU_pos : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with h0 | hpos
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hpos
  -- Split the sum into odd k and even k
  let oddSet := (Finset.Icc 1 n).filter (fun k => Odd k ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))
  let evenSet := (Finset.Icc 1 n).filter (fun k => Even k ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2))
  have hsum_split : ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) =
      (oddSet.card : ℤ) - (evenSet.card : ℤ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => Odd k)
      (fun k => (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0))).symm
    rw [hsp]
    have h1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k),
          (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) =
        (oddSet.card : ℤ) := by
      have hcon : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k),
            (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) =
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k),
            if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have ho : Odd k := (Finset.mem_filter.mp hk).2
        have hev : Even (k + 1) := ho.add_one
        rw [hev.neg_one_pow, one_mul]
      rw [hcon, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext k; simp [oddSet, and_assoc]
    have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Odd k),
          (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) =
        -(evenSet.card : ℤ) := by
      have hcon : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Odd k),
            (-1 : ℤ) ^ (k + 1) * (if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then 1 else 0) =
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Odd k),
            -(if k * (k + 1) / 2 ≤ n ∧ k ∣ (n - k * (k + 1) / 2) then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hev : Even k := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2
        have ho : Odd (k + 1) := hev.add_one
        rw [ho.neg_one_pow]; ring
      rw [hcon, Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 3; ext k; simp [evenSet, Nat.not_odd_iff_even, and_assoc]
    rw [h1, h2]; ring
  rw [hsum_split]
  -- Define f j = #{u | U : (2^j * u)^2 < 2*n}
  let f (j : ℕ) : ℕ := (U.divisors.filter (fun u => (2 ^ j * u) ^ 2 < 2 * n)).card
  have hodd_eq : oddSet.card = f 0 := by
    refine Finset.card_bij (fun k _ => k) ?_ ?_ ?_
    · intro k hk
      simp only [oddSet, Finset.mem_filter, Finset.mem_Icc] at hk
      have hc := (odd_tri_cond n k hk.1.1 hk.2.1).mp hk.2.2
      simp only [f, Finset.mem_filter, Nat.mem_divisors, pow_zero, one_mul]
      refine ⟨⟨?_, by omega⟩, hc.2⟩
      have h2k : Nat.Coprime 2 k :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
          rcases hk.2.1 with ⟨m, hm⟩; omega
      have hcop : Nat.Coprime k (2 ^ e) := h2k.symm.pow_right e
      rw [hn_eq] at hc
      exact hcop.dvd_of_dvd_mul_left hc.1
    · intro _ _ _ _ h; exact h
    · intro u hu
      simp only [f, Finset.mem_filter, Nat.mem_divisors, pow_zero, one_mul] at hu
      have hu_odd : Odd u := by
        refine Nat.odd_iff.mpr ?_
        by_contra hne
        have h2u : 2 ∣ u := by omega
        have h2U : 2 ∣ U := dvd_trans h2u hu.1.1
        rcases hU_odd with ⟨t, ht⟩
        omega
      have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos hu.1.1 (by omega)
      have hu_dvd_n : u ∣ n := dvd_trans hu.1.1 (by rw [hn_eq]; exact dvd_mul_left U _)
      have hu_le : u ≤ n := Nat.le_of_dvd (by omega) hu_dvd_n
      refine ⟨u, ?_, rfl⟩
      simp only [oddSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hu_pos, hu_le⟩, hu_odd, (odd_tri_cond n u hu_pos hu_odd).mpr ⟨hu_dvd_n, hu.2⟩⟩
  have heven_eq : evenSet.card = f (e + 1) := by
    refine Finset.card_bij (fun k _ => k / 2 ^ (e + 1)) ?_ ?_ ?_
    · intro k hk
      simp only [evenSet, Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2.1 with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have hkm : k = 2 * m := by omega
      rw [hkm] at hk
      have hc := (even_tri_cond n m hm1).mp hk.2.2
      -- m | n and n / m is odd => 2^e | m and u = m / 2^e | U
      have h2em : 2 ^ e ∣ m := by
        rcases hc.1 with ⟨d, hd⟩
        have hdiv : n / m = d := by rw [hd, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv] at hc
        have hcop : Nat.Coprime (2 ^ e) d :=
          Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (by rcases hc.2.1 with ⟨t, rfl⟩; omega))
        have h2d : 2 ^ e ∣ m * d := hd ▸ h2e_dvd
        exact hcop.dvd_of_dvd_mul_right h2d
      rcases h2em with ⟨u, hu⟩
      have hkm' : 2 * m = 2 ^ (e + 1) * u := by rw [hu, pow_succ']; ring
      have hdiv_eq : 2 * m / 2 ^ (e + 1) = u := by
        rw [hkm', Nat.mul_div_cancel_left _ (by positivity)]
      rw [hkm, hdiv_eq]
      simp only [f, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, by omega⟩, by rw [← hkm']; exact hc.2.2⟩
      rcases hc.1 with ⟨d, hd⟩
      have : 2 ^ e * U = 2 ^ e * (u * d) := by rw [← hn_eq, hd, hu]; ring
      exact ⟨d, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) this⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [evenSet, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have hdiv2 : ∀ k, k ∈ evenSet → 2 ^ (e + 1) ∣ k := by
        intro k hk
        simp only [evenSet, Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk.2.1 with ⟨m, hm⟩
        have hkm : k = 2 * m := by omega
        rw [hkm] at hk
        have hc := (even_tri_cond n m (by omega)).mp hk.2.2
        rcases hc.1 with ⟨d, hd⟩
        have hdiv : n / m = d := by rw [hd, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv] at hc
        have hcop : Nat.Coprime (2 ^ e) d :=
          Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (by rcases hc.2.1 with ⟨t, rfl⟩; omega))
        rcases hcop.dvd_of_dvd_mul_right (hd ▸ h2e_dvd) with ⟨u, hu⟩
        exact ⟨u, by rw [hkm, hu, pow_succ']; ring⟩
      have d1 := hdiv2 k₁ (by simp only [evenSet, Finset.mem_filter, Finset.mem_Icc]; exact hk₁)
      have d2 := hdiv2 k₂ (by simp only [evenSet, Finset.mem_filter, Finset.mem_Icc]; exact hk₂)
      rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
    · intro u hu
      simp only [f, Finset.mem_filter, Nat.mem_divisors] at hu
      have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos hu.1.1 (by omega)
      set m := 2 ^ e * u
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.one_le_pow e 2 (by omega)) hu_pos
      have hm_dvd : m ∣ n := by
        rcases hu.1.1 with ⟨d, hd⟩
        exact ⟨d, by rw [hn_eq, hd]; ring⟩
      have hdiv_odd : Odd (n / m) := by
        rcases hu.1.1 with ⟨d, hd⟩
        have hnd : n = m * d := by rw [hn_eq, hd]; ring
        rw [hnd, Nat.mul_div_cancel_left _ (by omega)]
        refine Nat.odd_iff.mpr ?_
        by_contra hne
        have h2d : 2 ∣ d := by omega
        have h2U : 2 ∣ U := dvd_trans h2d ⟨u, by rw [hd]; ring⟩
        rcases hU_odd with ⟨t, ht⟩
        omega
      have h2m_sq : (2 * m) ^ 2 < 2 * n := by
        have : 2 * m = 2 ^ (e + 1) * u := by rw [pow_succ']; ring
        rw [this]; exact hu.2
      have h2m_le : 2 * m ≤ n := by nlinarith
      refine ⟨2 * m, ?_, ?_⟩
      · simp only [evenSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, h2m_le⟩, ⟨m, by omega⟩, (even_tri_cond n m hm1).mpr ⟨hm_dvd, hdiv_odd, h2m_sq⟩⟩
      · have : 2 * m = 2 ^ (e + 1) * u := by rw [pow_succ']; ring
        rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hodd_eq, heven_eq]
  -- Telescope f 0 - f (e + 1) = ∑ j in range (e + 1), (f j - f (j + 1)) = md n
  have hf_mono : ∀ j, f (j + 1) ≤ f j := by
    intro j
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have hpow : 2 ^ j * u ≤ 2 ^ (j + 1) * u := by
      have : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [pow_succ']; ring
      omega
    have hsq := Nat.pow_le_pow_left hpow 2
    omega
  have hstep_card : ∀ j, f j - f (j + 1) =
      (U.divisors.filter (fun u => n ≤ 2 * (2 ^ j * u) ^ 2 ∧ (2 ^ j * u) ^ 2 < 2 * n)).card := by
    intro j
    have hsub : U.divisors.filter (fun u => (2 ^ (j + 1) * u) ^ 2 < 2 * n) ⊆
        U.divisors.filter (fun u => (2 ^ j * u) ^ 2 < 2 * n) := by
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      have hpow : 2 ^ j * u ≤ 2 ^ (j + 1) * u := by
        have : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [pow_succ']; ring
        omega
      have hsq := Nat.pow_le_pow_left hpow 2
      omega
    have hsdiff_card :
        ((U.divisors.filter (fun u => (2 ^ j * u) ^ 2 < 2 * n)) \
          (U.divisors.filter (fun u => (2 ^ (j + 1) * u) ^ 2 < 2 * n))).card =
          f j - f (j + 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [← hsdiff_card]
    congr 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    have h4 : (2 ^ (j + 1) * u) ^ 2 = 4 * (2 ^ j * u) ^ 2 := by rw [pow_succ']; ring
    rw [h4]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_, h2⟩
      by_contra hlt; exact h3 ⟨h1, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun h => by omega⟩
  have htele : (f 0 : ℤ) - (f (e + 1) : ℤ) =
      ∑ j ∈ Finset.range (e + 1), ((f j - f (j + 1) : ℕ) : ℤ) := by
    have hsum_nat : ∀ k : ℕ, f k + ∑ j ∈ Finset.range k, (f j - f (j + 1)) = f 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have := hf_mono k
        omega
    have := hsum_nat (e + 1)
    have hcast : (f (e + 1) : ℤ) + ∑ j ∈ Finset.range (e + 1), ((f j - f (j + 1) : ℕ) : ℤ) = (f 0 : ℤ) := by
      exact_mod_cast this
    linarith
  rw [htele]
  have hmd_eq : md n = ∑ j ∈ Finset.range (e + 1), (f j - f (j + 1)) := by
    simp_rw [hstep_card]
    unfold md
    have hfilt_eq : n.divisors.filter (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ))) =
        n.divisors.filter (fun d : ℕ => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
      ext d; simp only [Finset.mem_filter, sqrt_cond_iff n d hn]
    rw [hfilt_eq]
    have hsum_img : ∑ j ∈ Finset.range (e + 1),
          (U.divisors.filter (fun u => n ≤ 2 * (2 ^ j * u) ^ 2 ∧ (2 ^ j * u) ^ 2 < 2 * n)).card =
        ∑ j ∈ Finset.range (e + 1),
          ((U.divisors.filter (fun u => n ≤ 2 * (2 ^ j * u) ^ 2 ∧ (2 ^ j * u) ^ 2 < 2 * n)).image
            (fun u => (j, u))).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => congrArg Prod.snd h)]
    rw [hsum_img, ← Finset.card_biUnion]
    · symm
      refine Finset.card_bij (fun p _ => 2 ^ p.1 * p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨u, hu, rfl⟩
        simp only [Finset.mem_filter, Nat.mem_divisors] at hu ⊢
        rw [Finset.mem_range] at hj
        refine ⟨⟨?_, by omega⟩, hu.2⟩
        rcases hu.1.1 with ⟨q, hq⟩
        refine ⟨2 ^ (e - j) * q, ?_⟩
        calc n = 2 ^ e * U := hn_eq
          _ = 2 ^ (j + (e - j)) * (u * q) := by rw [Nat.add_sub_of_le (by omega), hq]
          _ = 2 ^ j * u * (2 ^ (e - j) * q) := by rw [pow_add]; ring
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_biUnion.mp hp₁ with ⟨j₁, _, hp₁'⟩
        rcases Finset.mem_image.mp hp₁' with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_biUnion.mp hp₂ with ⟨j₂, _, hp₂'⟩
        rcases Finset.mem_image.mp hp₂' with ⟨u₂, hu₂, rfl⟩
        have hu1_odd : Odd u₁ := by
          rcases (Nat.mem_divisors.mp (Finset.mem_filter.mp hu₁).1).1 with ⟨q, hq⟩
          rcases hU_odd with ⟨t, ht⟩
          rw [Nat.odd_iff]
          by_contra hne
          have h2 : 2 ∣ u₁ := by omega
          rcases h2 with ⟨r, rfl⟩
          have hmod : (2 * r * q) % 2 = 0 := by rw [mul_assoc]; exact Nat.mul_mod_right 2 _
          omega
        have hu2_odd : Odd u₂ := by
          rcases (Nat.mem_divisors.mp (Finset.mem_filter.mp hu₂).1).1 with ⟨q, hq⟩
          rcases hU_odd with ⟨t, ht⟩
          rw [Nat.odd_iff]
          by_contra hne
          have h2 : 2 ∣ u₂ := by omega
          rcases h2 with ⟨r, rfl⟩
          have hmod : (2 * r * q) % 2 = 0 := by rw [mul_assoc]; exact Nat.mul_mod_right 2 _
          omega
        have hj_eq : j₁ = j₂ := by
          have h1 := congrArg (fun x => x.factorization 2) heq
          have hu1_pos : u₁ ≠ 0 := by rcases hu1_odd with ⟨t, rfl⟩; omega
          have hu2_pos : u₂ ≠ 0 := by rcases hu2_odd with ⟨t, rfl⟩; omega
          rw [Nat.factorization_mul (by positivity) hu1_pos,
            Nat.factorization_mul (by positivity) hu2_pos,
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same, Finsupp.single_eq_same] at h1
          have h01 : u₁.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rcases hu1_odd with ⟨t, rfl⟩; omega)
          have h02 : u₂.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rcases hu2_odd with ⟨t, rfl⟩; omega)
          omega
        subst hj_eq
        have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j₁) heq
        subst hu_eq; rfl
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        have hd_pos : d ≠ 0 := by
          intro h0; subst h0; exact absurd hd.1.1 (by simp [show n ≠ 0 by omega])
        let j := d.factorization 2
        let u := d / 2 ^ j
        have hd_eq : d = 2 ^ j * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)).symm
        have hj_le : j ≤ e :=
          (Nat.factorization_le_iff_dvd hd_pos (by omega : n ≠ 0)).mpr hd.1.1 2
        have hu_dvd : u ∣ U := by
          have hnd : 2 ^ j * u ∣ 2 ^ e * U := hd_eq ▸ hn_eq ▸ hd.1.1
          have hu_odd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hd_pos
          have hcop : Nat.Coprime u (2 ^ e) :=
            (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hu_odd)).symm
          exact hcop.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left u (2 ^ j)) hnd)
        refine ⟨(j, u), ?_, hd_eq.symm⟩
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨u, ?_, rfl⟩⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hu_dvd, by omega⟩, hd_eq ▸ hd.2⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  rw [hmd_eq]
  push_cast
  rfl

end OMA.P_oeis_a240542

theorem OMA.solution : type_of% @OMA.S_oeis_a240542.main := OMA.P_oeis_a240542.proof
