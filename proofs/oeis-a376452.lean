import OMAStatements.S_oeis_a376452

namespace OMA.P_oeis_a376452

open OMA.S_oeis_a376452

private lemma q_mono : Monotone q := by
  intro a b hab
  unfold q
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)

private lemma digits_ne_nil (k r : ℕ) (hk : 1 ≤ k) : digits k r ≠ [] := by
  cases k with
  | zero => omega
  | succ k => simp [digits]

private lemma digits_getLastD_succ (k r : ℕ) (hk : 1 ≤ k) :
    (digits (k + 1) r).getLastD 0 = (digits k (r % q k)).getLastD 0 := by
  simp only [digits]
  have hne := digits_ne_nil k (r % q k) hk
  cases h : digits k (r % q k) with
  | nil => exact absurd h hne
  | cons a l => simp

private lemma digits_getLastD_drop {m k r : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hr : r < q m) :
    (digits k r).getLastD 0 = (digits m r).getLastD 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : m = k + 1
    · subst heq; rfl
    · have hmk' : m ≤ k := by omega
      have hqm : q m ≤ q k := q_mono hmk'
      have hrk : r < q k := lt_of_lt_of_le hr hqm
      rw [digits_getLastD_succ k r (by omega), Nat.mod_eq_of_lt hrk]
      exact ih hmk'

private lemma digits_getLastD_step {m k r : ℕ} (hm : 1 ≤ m) (hmk : m + 1 ≤ k) (hr : r < q (m + 1)) :
    (digits k r).getLastD 0 = (digits m (r % q m)).getLastD 0 := by
  rw [digits_getLastD_drop (by omega) hmk hr, digits_getLastD_succ m r hm]

private lemma digits_zero (k : ℕ) (hk : 1 ≤ k) : (digits k 0).getLastD 0 = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · rw [digits_getLastD_succ k 0 (by omega), Nat.zero_mod]
      exact ih (by omega)

private lemma digits_one (k : ℕ) (hk : 1 ≤ k) : (digits k 1).getLastD 0 = 1 := by
  rw [digits_getLastD_drop (by omega) hk (by unfold q; norm_num)]
  decide

private lemma lastDigit_7 : (digits 17 7).getLastD 0 = 1 := by decide
private lemma lastDigit_8 : (digits 17 8).getLastD 0 = 0 := by decide
private lemma lastDigit_9 : (digits 17 9).getLastD 0 = 0 := by decide

private lemma ld_799 : lastDigit 104080799 = 1 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20401) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080799 % q 20401 = 10197 := by unfold q; norm_num
  rw [h1, digits_getLastD_step (m := 199) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h2 : 10197 % q 199 = 97 := by unfold q; norm_num
  rw [h2, digits_getLastD_step (m := 17) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h3 : 97 % q 17 = 7 := by unfold q; norm_num
  rw [h3]
  exact lastDigit_7

private lemma ld_800 : lastDigit 104080800 = 0 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20401) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080800 % q 20401 = 10198 := by unfold q; norm_num
  rw [h1, digits_getLastD_step (m := 199) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h2 : 10198 % q 199 = 98 := by unfold q; norm_num
  rw [h2, digits_getLastD_step (m := 17) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h3 : 98 % q 17 = 8 := by unfold q; norm_num
  rw [h3]
  exact lastDigit_8

private lemma ld_801 : lastDigit 104080801 = 0 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20401) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080801 % q 20401 = 10199 := by unfold q; norm_num
  rw [h1, digits_getLastD_step (m := 199) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h2 : 10199 % q 199 = 99 := by unfold q; norm_num
  rw [h2, digits_getLastD_step (m := 17) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h3 : 99 % q 17 = 9 := by unfold q; norm_num
  rw [h3]
  exact lastDigit_9

private lemma ld_802 : lastDigit 104080802 = 0 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20401) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080802 % q 20401 = 10200 := by unfold q; norm_num
  rw [h1, digits_getLastD_step (m := 199) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h2 : 10200 % q 199 = 100 := by unfold q; norm_num
  rw [h2, digits_getLastD_step (m := 18) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h3 : 100 % q 18 = 0 := by unfold q; norm_num
  rw [h3]
  exact digits_zero 18 (by norm_num)

private lemma ld_803 : lastDigit 104080803 = 0 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20401) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080803 % q 20401 = 10201 := by unfold q; norm_num
  rw [h1, digits_getLastD_step (m := 200) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h2 : 10201 % q 200 = 0 := by unfold q; norm_num
  rw [h2]
  exact digits_zero 200 (by norm_num)

private lemma ld_804 : lastDigit 104080804 = 0 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20402) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080804 % q 20402 = 0 := by unfold q; norm_num
  rw [h1]
  exact digits_zero 20402 (by norm_num)

private lemma ld_805 : lastDigit 104080805 = 1 := by
  unfold lastDigit
  rw [digits_getLastD_step (m := 20402) (by norm_num) (by norm_num) (by unfold q; norm_num)]
  have h1 : 104080805 % q 20402 = 1 := by unfold q; norm_num
  rw [h1]
  exact digits_one 20402 (by norm_num)

private lemma q_add_one_lastDigit (t : ℕ) (ht : 3 ≤ t) : lastDigit (q t + 1) = 1 := by
  unfold lastDigit
  have hlt1 : q t + 1 < q (t + 1) := by
    unfold q
    have heq : t + 1 + 2 = t + 3 := by omega
    rw [heq]
    have h1 : (t + 2) ^ 2 + 8 ≤ (t + 3) ^ 2 := by nlinarith
    omega
  have hle : t + 1 ≤ q t + 1 + 1 := by
    unfold q
    have h1 : 4 * t ≤ (t + 2) ^ 2 := by nlinarith
    omega
  rw [digits_getLastD_step (m := t) (by omega) hle hlt1]
  have hmod : (q t + 1) % q t = 1 := by
    have hq2 : 2 ≤ q t := by
      unfold q
      have : 8 ≤ (t + 2) ^ 2 := by nlinarith
      omega
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  exact digits_one t (by omega)

private lemma inf_nonzero : {m : ℕ | lastDigit m ≠ 0}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  set t := N + 3
  refine ⟨q t + 1, ?_, ?_⟩
  · show lastDigit (q t + 1) ≠ 0
    rw [q_add_one_lastDigit t (by omega)]
    norm_num
  · unfold q
    have : 4 * N < (t + 2) ^ 2 := by dsimp only [t]; nlinarith
    omega

private theorem disproof_main :
    ¬ ({d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)} = ({2, 3, 4, 5} : Set ℤ)) := by
  intro heq
  set P : ℕ → Prop := fun m => lastDigit m ≠ 0
  have hinf : (setOf P).Infinite := inf_nonzero
  have h799 : P 104080799 := by show lastDigit 104080799 ≠ 0; rw [ld_799]; norm_num
  have h805 : P 104080805 := by show lastDigit 104080805 ≠ 0; rw [ld_805]; norm_num
  set k := Nat.count P 104080799
  have hbk : Nat.nth P k = 104080799 := Nat.nth_count h799
  have hbk1 : Nat.nth P (k + 1) = 104080805 := by
    have hlt : Nat.nth P k < Nat.nth P (k + 1) := Nat.nth_strictMono hinf (Nat.lt_succ_self k)
    rw [hbk] at hlt
    have hle : Nat.nth P (k + 1) ≤ 104080805 := by
      have hc : k < Nat.count P 104080805 := Nat.count_strict_mono h799 (by norm_num)
      have hnth := Nat.nth_count h805
      rw [← hnth]
      exact Nat.nth_monotone hinf hc
    have hPnext : P (Nat.nth P (k + 1)) := Nat.nth_mem_of_infinite hinf (k + 1)
    by_contra hne
    have hmid : Nat.nth P (k + 1) = 104080800 ∨ Nat.nth P (k + 1) = 104080801 ∨
        Nat.nth P (k + 1) = 104080802 ∨ Nat.nth P (k + 1) = 104080803 ∨
        Nat.nth P (k + 1) = 104080804 := by omega
    rcases hmid with h | h | h | h | h <;> rw [h] at hPnext
    · exact hPnext ld_800
    · exact hPnext ld_801
    · exact hPnext ld_802
    · exact hPnext ld_803
    · exact hPnext ld_804
  have h6mem : (6 : ℤ) ∈ {d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)} := by
    refine ⟨k + 1, by omega, ?_⟩
    unfold b
    simp only [Nat.add_sub_cancel]
    change (6 : ℤ) = (Nat.nth P (k + 1) : ℤ) - (Nat.nth P k : ℤ)
    rw [hbk, hbk1]
    norm_num
  rw [heq] at h6mem
  norm_num at h6mem

end OMA.P_oeis_a376452

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) :=
  OMA.P_oeis_a376452.disproof_main
