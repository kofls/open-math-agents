import OMAStatements.S_mse_4989540

/-!
Proof of Math StackExchange 4989540 (`mse-4989540`):
Let `S n = ⋃_{k < n} (2^k + 2^(k+1) ℤ)`.
- Each `S n` is a finite union of `n` nonzero-modulus cosets, hence satisfies both
  `FiniteCosetUnion` and `ArbitraryCosetUnion`.
- The cosets `2^k + 2^(k+1) ℤ` are pairwise disjoint (elements of the `k`-th coset have
  2-adic valuation `k`), so `2^n ∈ S (n + 1) \ S n`, showing `StrictMono S`.
-/

namespace MSE4989540

open Set Finset

private def cosetUnion (n : ℕ) : Set ℤ :=
  {x : ℤ | ∃ k ∈ Finset.range n, (2 : ℤ) ^ (k + 1) ∣ x - (2 : ℤ) ^ k}

private lemma pow2_not_mem (n : ℕ) : (2 : ℤ) ^ n ∉ cosetUnion n := by
  rintro ⟨k, hk, hdvd⟩
  have hkn : k < n := Finset.mem_range.mp hk
  have hle : k + 1 ≤ n := hkn
  have hpow : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ n := pow_dvd_pow (2 : ℤ) hle
  have h2k : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ k := by
    have hsub := dvd_sub hpow hdvd
    simpa using hsub
  obtain ⟨m, hm⟩ := h2k
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hmul : (2 : ℤ) ^ k * 1 = (2 : ℤ) ^ k * (2 * m) := by
    calc (2 : ℤ) ^ k * 1 = (2 : ℤ) ^ k := mul_one _
      _ = (2 : ℤ) ^ (k + 1) * m := hm
      _ = (2 : ℤ) ^ k * (2 * m) := by rw [pow_succ]; ring
  have h1 : (1 : ℤ) = 2 * m := mul_left_cancel₀ hpos.ne' hmul
  omega

private lemma pow2_mem_succ (n : ℕ) : (2 : ℤ) ^ n ∈ cosetUnion (n + 1) := by
  exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by simp⟩

private lemma cosetUnion_strictMono : StrictMono cosetUnion := by
  intro m n hmn
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun x ⟨k, hk, h⟩ => ⟨k, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) hmn), h⟩, ?_⟩
  intro heq
  have hmem : (2 : ℤ) ^ m ∈ cosetUnion n :=
    ⟨m, Finset.mem_range.mpr hmn, by simp⟩
  rw [← heq] at hmem
  exact pow2_not_mem m hmem

private lemma cosetUnion_finite (n : ℕ) : OMA.S_mse_4989540.FiniteCosetUnion (cosetUnion n) := by
  refine ⟨(Finset.range n).image (fun k => ((2 : ℤ) ^ k, (2 : ℤ) ^ (k + 1))), ?_, ?_⟩
  · intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact pow_ne_zero _ (by decide)
  · ext x
    simp only [cosetUnion, mem_setOf_eq, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, hd⟩
      exact ⟨((2 : ℤ) ^ k, (2 : ℤ) ^ (k + 1)), ⟨k, hk, rfl⟩, hd⟩
    · rintro ⟨c, ⟨k, hk, rfl⟩, hd⟩
      exact ⟨k, hk, hd⟩

private lemma cosetUnion_arbitrary (n : ℕ) :
    OMA.S_mse_4989540.ArbitraryCosetUnion (cosetUnion n) := by
  obtain ⟨C, hnz, heq⟩ := cosetUnion_finite n
  exact ⟨(C : Set (ℤ × ℤ)), fun c hc => hnz c hc, heq⟩

theorem main : ∃ S : ℕ → Set ℤ, StrictMono S ∧
    (∀ n, OMA.S_mse_4989540.FiniteCosetUnion (S n)) ∧
    (∀ n, OMA.S_mse_4989540.ArbitraryCosetUnion (S n)) :=
  ⟨cosetUnion, cosetUnion_strictMono, cosetUnion_finite, cosetUnion_arbitrary⟩

end MSE4989540

theorem OMA.solution : type_of% @OMA.S_mse_4989540.main := MSE4989540.main
