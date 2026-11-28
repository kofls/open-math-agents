import OMAStatements.S_oeis_a285127

namespace OMA.P_oeis_a285127

open OMA.S_oeis_a285127

private lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  simp only [iter, Function.iterate_succ_apply']

private lemma flatMap_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    l₁.flatMap sigma <+: l₂.flatMap sigma := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.flatMap sigma, List.flatMap_append.symm⟩

private lemma iter_prefix_add_two (k : ℕ) : iter k <+: iter (k + 2) := by
  induction k with
  | zero =>
    refine ⟨[0, 0, 0, 1, 0], ?_⟩
    decide
  | succ k ih =>
    rw [iter_succ k, iter_succ (k + 2)]
    exact flatMap_prefix ih

private lemma iter_prefix_of_le (a b : ℕ) (h : a ≤ b) :
    iter (2 * a) <+: iter (2 * b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact List.prefix_refl _
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact List.prefix_refl _
    · exact (ih (by omega)).trans (by simpa [Nat.mul_add] using iter_prefix_add_two (2 * b))

private lemma getD_of_prefix {l₁ l₂ : List ℕ} (hp : l₁ <+: l₂) {idx : ℕ} (hidx : idx < l₁.length) :
    l₂.getD idx 0 = l₁.getD idx 0 := by
  rcases hp with ⟨t, rfl⟩
  rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getD_eq_getElem _ 0 hidx]
  exact List.getElem_append_left hidx

private def p4 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]

private lemma p4_prefix_iter4 : p4 <+: iter 4 := by
  have hp3 : [1, 0, 1, 0] <+: iter 3 := ⟨[1, 0, 1, 0, 0, 0, 0, 0, 1, 0], by decide⟩
  have h1 : ([1, 0, 1, 0] : List ℕ).flatMap sigma <+: iter 4 := by
    rw [iter_succ 3]; exact flatMap_prefix hp3
  have h2 : p4 = ([1, 0, 1, 0] : List ℕ).flatMap sigma := by decide
  rw [h2]; exact h1

private lemma A285125_eq_ref (i : ℕ) (hi1 : 1 ≤ i) (himax : i ≤ 11) :
    A285125 i = p4.getD (i - 1) 0 := by
  unfold A285125
  by_cases hi : i = 1
  · subst hi; decide
  · have hp : p4 <+: iter (2 * i) := p4_prefix_iter4.trans (iter_prefix_of_le 2 i (by omega))
    have hlen : i - 1 < p4.length := by
      have hl : p4.length = 12 := rfl
      omega
    exact getD_of_prefix hp hlen

private theorem disproof : ¬ (∃ r : ℝ, 35621 / 10000 ≤ r ∧ r < 35622 / 10000 ∧ ∀ n : ℕ, 1 ≤ n →
    -3 < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < 0) := by
  rintro ⟨r, hrlo, hrhi, hmain⟩
  let P : ℕ → Prop := fun i => 1 ≤ i ∧ A285125 i = 1
  have hP_iff : ∀ i, i < 12 → (P i ↔ (1 ≤ i ∧ p4.getD (i - 1) 0 = 1)) := by
    intro i hi
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨h1, by rw [← A285125_eq_ref i h1 (by omega)]; exact h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨h1, by rw [A285125_eq_ref i h1 (by omega)]; exact h2⟩
  have hPan : P 11 := (hP_iff 11 (by norm_num)).2 ⟨by norm_num, by decide⟩
  have hcnt : Nat.count P 11 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range 11).filter P =
        (Finset.range 11).filter (fun i => 1 ≤ i ∧ p4.getD (i - 1) 0 = 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hi, hpi⟩; exact ⟨hi, (hP_iff i (by omega)).1 hpi⟩
      · intro ⟨hi, hpi⟩; exact ⟨hi, (hP_iff i (by omega)).2 hpi⟩
    rw [hfilt]
    decide
  have ha_n : a 2 = 11 := by
    unfold a
    have hidx : 2 - 1 = Nat.count P 11 := by rw [hcnt]
    rw [hidx]
    exact Nat.nth_count hPan
  have hcontra := (hmain 2 (by norm_num)).1
  rw [ha_n] at hcontra
  push_cast at hcontra
  linarith

end OMA.P_oeis_a285127

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285127.main) := OMA.P_oeis_a285127.disproof
