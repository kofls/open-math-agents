import OMAStatements.S_oeis_a267445

namespace OMA.P_oeis_a267445

open OMA.S_oeis_a267445

private lemma testBit_129_eq_not_126 (b₁ b₂ b₃ : Bool) :
    Nat.testBit 129 (4 * b₁.toNat + 2 * b₂.toNat + b₃.toNat) =
      !(Nat.testBit 126 (4 * b₁.toNat + 2 * b₂.toNat + b₃.toNat)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private lemma testBit_129_not_args (b₁ b₂ b₃ : Bool) :
    Nat.testBit 129 (4 * (!b₁).toNat + 2 * (!b₂).toNat + (!b₃).toNat) =
      !(Nat.testBit 126 (4 * b₁.toNat + 2 * b₂.toNat + b₃.toNat)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private lemma state_129_eq_not_126 (n : ℕ) (hn : 1 ≤ n) :
    ∀ x : ℤ, state 129 n x = !(state 126 n x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    intro x
    simp only [Nat.zero_add, state, step]
    exact testBit_129_eq_not_126 _ _ _
  | succ m ih =>
    intro x
    change step 129 (state 129 (m + 1)) x = !(step 126 (state 126 (m + 1)) x)
    unfold step
    rw [ih (x - 1), ih x, ih (x + 1)]
    exact testBit_129_not_args _ _ _

private theorem proof : ∀ n : ℕ, 0 < n → a n = b n := by
  intro n hn
  unfold a b
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [state_129_eq_not_126 n hn]
  cases state 126 n ((i : ℤ) - n) <;> rfl

end OMA.P_oeis_a267445

theorem OMA.solution : type_of% @OMA.S_oeis_a267445.main := OMA.P_oeis_a267445.proof
