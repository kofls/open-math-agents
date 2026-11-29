import OMAStatements.S_oeis_a327119

namespace OMA.P_oeis_a327119

open OMA.S_oeis_a327119

private lemma stage_eq_A004442_down : ∀ K p : ℕ, 1 ≤ K → stage K p = A004442 (down K p) := by
  intro K
  induction K with
  | zero => intro _ h; omega
  | succ K ih =>
    intro p _
    cases K with
    | zero =>
      change move 1 p = A004442 p
      unfold move A004442
      simp only [Nat.one_dvd, Nat.div_one, ↓reduceIte]
    | succ K =>
      simp only [stage, down]
      exact ih (move (K + 2) p) (by omega)

private theorem proof : ∀ n : ℕ, 1 ≤ n → a n = A004442 (A327420 (n - 1)) := by
  intro n hn
  unfold a A327420
  rw [Nat.sub_add_cancel hn]
  exact stage_eq_A004442_down n n hn

end OMA.P_oeis_a327119

theorem OMA.solution : type_of% @OMA.S_oeis_a327119.main := OMA.P_oeis_a327119.proof
