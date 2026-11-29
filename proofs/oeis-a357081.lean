import OMAStatements.S_oeis_a357081

namespace OMA.P_oeis_a357081

open OMA.S_oeis_a357081

private def pos3 (n : ℕ) : ℕ := (4 - n % 4) % 4

private def cnt (n : ℕ) : ℕ := n - (n + 3) / 4

private def insertAt (p : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < p then s i + 1 else if i = p then 3 else s (i - 1) + 1

private lemma state_ge_three (n : ℕ) : ∀ i : ℕ, 3 ≤ state n i := by
  induction n with
  | zero => intro i; simp [state]
  | succ n ih =>
    intro i
    have hst : state (n + 1) = step (state n) := Function.iterate_succ_apply' step n _
    rw [hst]
    unfold step
    split_ifs <;> exact ih _

private lemma state_eq_insertAt (n : ℕ) :
    state n = insertAt (pos3 n) (state (cnt n)) := by
  induction n with
  | zero =>
    have hp0 : pos3 0 = 0 := rfl
    have hc0 : cnt 0 = 0 := rfl
    rw [hp0, hc0]
    funext i
    simp only [state, Function.iterate_zero_apply, insertAt]
    split_ifs <;> omega
  | succ n ih =>
    have hst : state (n + 1) = step (state n) := Function.iterate_succ_apply' step n _
    rw [hst, ih]
    by_cases h0 : n % 4 = 0
    · have hp : pos3 n = 0 := by unfold pos3; omega
      have hp1 : pos3 (n + 1) = 3 := by unfold pos3; omega
      have hc1 : cnt (n + 1) = cnt n := by unfold cnt; omega
      rw [hp, hp1, hc1]
      funext i
      unfold step insertAt
      simp only [Nat.not_lt_zero, ↓reduceIte]
      by_cases hi1 : i < 3
      · rw [if_pos hi1, if_pos hi1, if_neg (by omega : ¬ (i + 1 = 0))]
        simp
      · by_cases hi2 : i = 3
        · rw [if_neg hi1, if_pos hi2, if_neg hi1, if_pos hi2]
        · rw [if_neg hi1, if_neg hi2, if_neg (by omega : ¬ (i = 0)),
            if_neg hi1, if_neg hi2]
    · have hp_pos : 1 ≤ pos3 n ∧ pos3 n ≤ 3 := by unfold pos3; omega
      have hp1 : pos3 (n + 1) = pos3 n - 1 := by unfold pos3; omega
      have hc1 : cnt (n + 1) = cnt n + 1 := by unfold cnt; omega
      have hst_c : state (cnt (n + 1)) = step (state (cnt n)) := by
        rw [hc1]; exact Function.iterate_succ_apply' step (cnt n) _
      rw [hp1, hst_c]
      have hL : 3 ≤ state (cnt n) 0 := state_ge_three (cnt n) 0
      funext i
      unfold step insertAt
      have hlead : (if 0 < pos3 n then state (cnt n) 0 + 1 else if 0 = pos3 n then 3 else state (cnt n) (0 - 1) + 1) =
          state (cnt n) 0 + 1 := by rw [if_pos (by omega)]
      simp only [hlead]
      by_cases hi1 : i < pos3 n - 1
      · rw [if_pos (by omega), if_pos (by omega), if_pos hi1, if_pos (by omega)]
      · by_cases hi2 : i = pos3 n - 1
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg hi1, if_pos hi2]
        · rw [if_neg hi1, if_neg hi2]
          by_cases hi3 : i < state (cnt n) 0 + 1
          · rw [if_pos hi3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have : i + 1 - 1 = i := by omega
            have : i - 1 + 1 = i := by omega
            rw [‹i + 1 - 1 = i›, ‹i - 1 + 1 = i›]
          · by_cases hi4 : i = state (cnt n) 0 + 1
            · rw [if_neg hi3, if_pos hi4, if_neg (by omega), if_pos (by omega)]
            · rw [if_neg hi3, if_neg hi4, if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega)]

private lemma a_eq_b (n : ℕ) : a n = b (n + 1) + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold a
    rw [state_eq_insertAt n]
    unfold insertAt
    by_cases h0 : n % 4 = 0
    · have hp : pos3 n = 0 := by unfold pos3; omega
      rw [hp]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      unfold b
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [dif_neg (by omega), if_pos (by omega)]
    · have hp : 1 ≤ pos3 n := by unfold pos3; omega
      rw [if_pos (by omega)]
      have hcnt_lt : cnt n < n := by unfold cnt; omega
      have hrec := ih (cnt n) hcnt_lt
      unfold a at hrec
      rw [hrec]
      conv_rhs => unfold b
      rw [dif_neg (by omega), if_neg (by omega)]
      have harg : n + 1 - (n + 1 + 3) / 4 = cnt n + 1 := by unfold cnt; omega
      rw [harg]

private lemma a_step_lift (j : ℕ) : a (j + 1 + j / 3) = a j + 1 := by
  have hmod : (j + 1 + j / 3) % 4 ≠ 0 := by omega
  have hcnt : cnt (j + 1 + j / 3) = j := by unfold cnt; omega
  have hp : 1 ≤ pos3 (j + 1 + j / 3) := by unfold pos3; omega
  unfold a
  rw [state_eq_insertAt (j + 1 + j / 3), hcnt]
  unfold insertAt
  rw [if_pos (by omega)]

private lemma a_infinite (k : ℕ) : Set.Infinite {n : ℕ | a n = k + 3} := by
  induction k with
  | zero =>
    have hsub : Set.range (fun j : ℕ => 4 * j) ⊆ {n : ℕ | a n = 3} := by
      rintro _ ⟨j, rfl⟩
      simp only [Set.mem_setOf_eq, a]
      rw [state_eq_insertAt (4 * j)]
      have hp : pos3 (4 * j) = 0 := by unfold pos3; omega
      simp [insertAt, hp]
    exact (Set.infinite_range_of_injective (fun _ _ h => by omega)).mono hsub
  | succ k ih =>
    let g : ℕ → ℕ := fun j => j + 1 + j / 3
    have hginj : Function.Injective g := by
      intro x y h
      dsimp only [g] at h
      omega
    have hsub : g '' {n : ℕ | a n = k + 3} ⊆ {n : ℕ | a n = k + 1 + 3} := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Set.mem_setOf_eq] at hj ⊢
      dsimp only [g]
      rw [a_step_lift j, hj]
    exact (ih.image hginj.injOn).mono hsub

private theorem proof :
    (∀ m : ℕ, 3 ≤ m → Set.Infinite {n : ℕ | a n = m}) ∧ ∀ n : ℕ, a n = b (n + 1) + 2 := by
  refine ⟨fun m hm => ?_, a_eq_b⟩
  have := a_infinite (m - 3)
  rwa [Nat.sub_add_cancel hm] at this

end OMA.P_oeis_a357081

theorem OMA.solution : type_of% @OMA.S_oeis_a357081.main := OMA.P_oeis_a357081.proof
