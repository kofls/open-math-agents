import OMAStatements.S_oeis_a244973

namespace OMA.P_oeis_a244973

open OMA.S_oeis_a244973

private theorem choose_mul_choose_sq_mul_choose_two_mul (n j k : ℕ) (hkj : k ≤ j) :
    n.choose j * j.choose k ^ 2 * (2 * k).choose j =
      n.choose k * (2 * k).choose k * ((n - k).choose (j - k) * k.choose (j - k)) := by
  have h1 : n.choose j * j.choose k = n.choose k * (n - k).choose (j - k) := Nat.choose_mul hkj
  have h2 : (2 * k).choose j * j.choose k = (2 * k).choose k * k.choose (j - k) := by
    have h := Nat.choose_mul (n := 2 * k) hkj
    have hsub : 2 * k - k = k := by omega
    rwa [hsub] at h
  calc
    n.choose j * j.choose k ^ 2 * (2 * k).choose j
        = (n.choose j * j.choose k) * ((2 * k).choose j * j.choose k) := by ring
    _ = (n.choose k * (n - k).choose (j - k)) * ((2 * k).choose k * k.choose (j - k)) := by
          rw [h1, h2]
    _ = n.choose k * (2 * k).choose k * ((n - k).choose (j - k) * k.choose (j - k)) := by ring

private theorem sum_choose_mul_choose_eq (a b : ℕ) :
    ∑ m ∈ Finset.range (a + 1), a.choose m * b.choose m = (a + b).choose a := by
  have h1 : ∑ m ∈ Finset.range (a + 1), a.choose m * b.choose m =
      ∑ m ∈ Finset.range (a + 1), a.choose (a - m) * b.choose m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.choose_symm hma]
  rw [h1]
  have h2 := Nat.add_choose_eq a b a
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)] at h2
  have h3 : ∑ m ∈ Finset.range (a + 1), a.choose m * b.choose (a - m) =
      ∑ m ∈ Finset.range (a + 1), a.choose (a - m) * b.choose m := by
    rw [← Finset.sum_range_reflect (fun m => a.choose m * b.choose (a - m)) (a + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Nat.add_sub_cancel_right, show a - (a - m) = m by omega]
  rw [← h3, ← h2]

private theorem proof : ∀ n : ℕ, a n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * b j := by
  intro n
  unfold a b
  simp only [Finset.mul_sum]
  have hswap :
      (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        (n.choose j : ℤ) * ((-1 : ℤ) ^ k * (j.choose k : ℤ) ^ 2 * ((2 * k).choose j : ℤ))) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc k n,
        (n.choose j : ℤ) * ((-1 : ℤ) ^ k * (j.choose k : ℤ) ^ 2 * ((2 * k).choose j : ℤ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      simp [h.1, h.2]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p _
      rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hinner :
      ∑ j ∈ Finset.Icc k n,
        (n.choose j : ℤ) * ((-1 : ℤ) ^ k * (j.choose k : ℤ) ^ 2 * ((2 * k).choose j : ℤ)) =
      (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((2 * k).choose k : ℤ) *
        ∑ j ∈ Finset.Icc k n, (((n - k).choose (j - k) * k.choose (j - k) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hnat := choose_mul_choose_sq_mul_choose_two_mul n j k hj.1
    have hz : ((n.choose j * j.choose k ^ 2 * (2 * k).choose j : ℕ) : ℤ) =
        ((n.choose k * (2 * k).choose k * ((n - k).choose (j - k) * k.choose (j - k)) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hz ⊢
    linear_combination (-1 : ℤ) ^ k * hz
  rw [hinner]
  have hshift :
      ∑ j ∈ Finset.Icc k n, (((n - k).choose (j - k) * k.choose (j - k) : ℕ) : ℤ) =
      ∑ m ∈ Finset.range (n - k + 1), (((n - k).choose m * k.choose m : ℕ) : ℤ) := by
    refine Finset.sum_nbij (fun j => j - k) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨m + k, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro j _
      rfl
  rw [hshift, ← Nat.cast_sum, sum_choose_mul_choose_eq (n - k) k]
  have hadd : n - k + k = n := Nat.sub_add_cancel hkn
  rw [hadd, Nat.choose_symm hkn]
  ring

end OMA.P_oeis_a244973

theorem OMA.solution : type_of% @OMA.S_oeis_a244973.main := OMA.P_oeis_a244973.proof
