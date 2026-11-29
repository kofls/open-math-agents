import OMAStatements.S_oeis_a265161

namespace OMA.S_oeis_a265161

private lemma A005836_one : A005836 1 = 0 := by
  unfold A005836
  simp only [Nat.sub_self, Nat.nth_zero]
  have h0 : 2 ∉ Nat.digits 3 0 := by simp
  exact Nat.sInf_eq_zero.mpr (Or.inl h0)

private lemma InA191107_ge_one {x : ℕ} (hx : InA191107 x) : 1 ≤ x := by
  induction hx with
  | base => exact le_refl 1
  | step1 _ ih => omega
  | step2 _ ih => omega

private lemma A191107_one : A191107 1 = 1 := by
  unfold A191107
  simp only [Nat.sub_self, Nat.nth_zero]
  exact IsLeast.csInf_eq ⟨InA191107.base, fun x hx => InA191107_ge_one hx⟩

private lemma main_proof :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ k - 1) := by
  intro h
  have h11 := h 1 (le_refl 1) 1 (le_refl 1)
  unfold A A265159 at h11
  simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.reduceSub, pow_one, A005836_one,
    A191107_one] at h11
  norm_num at h11

end OMA.S_oeis_a265161

theorem OMA.solution : type_of% @OMA.S_oeis_a265161.main :=
  OMA.S_oeis_a265161.main_proof
