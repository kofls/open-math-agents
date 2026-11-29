import OMAStatements.S_oeis_a352269

namespace OMA.P_oeis_a352269

open OMA.S_oeis_a352269

private lemma sum_consec (a k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (2 * k - 1), (a + i) = (2 * k - 1) * (a + k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hlen : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hlen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_range_id]
  have h1 : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
    have : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
    omega
  have h2 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [h2, h1, show a + (m + 1) - 1 = a + m by omega]
  ring

private lemma le_A351846_iff (n k : ℕ) (hk : 1 ≤ k) :
    k ≤ A351846 n ↔ k * (2 * k - 1) ≤ n := by
  unfold A351846
  have h1 : k ≤ (Nat.sqrt (8 * n + 1) + 1) / 4 ↔ 4 * k - 1 ≤ Nat.sqrt (8 * n + 1) := by omega
  rw [h1, Nat.le_sqrt]
  have hsq : (4 * k - 1) * (4 * k - 1) = 8 * (k * (2 * k - 1)) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [‹4 * (m + 1) - 1 = 4 * m + 3›, ‹2 * (m + 1) - 1 = 2 * m + 1›]
    ring
  rw [hsq]
  omega

private lemma odd_le_A003056_iff (n k : ℕ) (hk : 1 ≤ k) :
    2 * k - 1 ≤ A003056 n ↔ k ≤ A351846 n := by
  unfold A003056 A351846
  have hs : 1 ≤ Nat.sqrt (8 * n + 1) := by
    rw [Nat.le_sqrt]; omega
  omega

private theorem proof : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 (A351846 n), T n k = A341309 n := by
  intro n hn
  unfold T A341309
  have hT : ∀ k ∈ Finset.Icc 1 (A351846 n),
      (if ∃ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (2 * k - 1), (a + i) = n then 2 * k - 1 else 0) =
      if (2 * k - 1) ∣ n then 2 * k - 1 else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hhex : k * (2 * k - 1) ≤ n := (le_A351846_iff n k hk.1).mp hk.2
    have hiff : (∃ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (2 * k - 1), (a + i) = n) ↔
        (2 * k - 1) ∣ n := by
      constructor
      · rintro ⟨a, _, ha⟩
        rw [sum_consec a k hk.1] at ha
        exact ⟨a + k - 1, ha.symm⟩
      · rintro ⟨q, hq⟩
        have hqk : k ≤ q := by
          have hdpos : 0 < 2 * k - 1 := by omega
          nlinarith
        have hqn : q ≤ n := by
          have : 1 ≤ 2 * k - 1 := by omega
          nlinarith
        refine ⟨q + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        · rw [sum_consec (q + 1 - k) k hk.1, show q + 1 - k + k - 1 = q by omega]
          exact hq.symm
    simp only [hiff]
  rw [Finset.sum_congr rfl hT, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => 2 * k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
    refine ⟨⟨hk.2, by omega⟩, ⟨k - 1, by omega⟩, (odd_le_A003056_iff n k hk.1.1).mpr hk.1.2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd.2.1 with ⟨m, rfl⟩
    refine ⟨m + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    refine ⟨⟨by omega, (odd_le_A003056_iff n (m + 1) (by omega)).mp (by rw [h1]; exact hd.2.2)⟩,
      by rw [h1]; exact hd.1.1⟩
  · intro _ _; rfl

end OMA.P_oeis_a352269

theorem OMA.solution : type_of% @OMA.S_oeis_a352269.main := OMA.P_oeis_a352269.proof
