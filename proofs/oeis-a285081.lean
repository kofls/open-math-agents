import OMAStatements.S_oeis_a285081

namespace OMA.P_oeis_a285081

open OMA.S_oeis_a285081

private noncomputable def rVal : ℝ := (3 + Real.sqrt 5) / 2
private noncomputable def muVal : ℝ := (3 - Real.sqrt 5) / 2

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt5_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
    nlinarith [sqrt5_pos]
  · have : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
    nlinarith [sqrt5_pos]

private lemma muVal_pos : 0 < muVal := by
  unfold muVal; linarith [sqrt5_bounds.2]

private noncomputable def disc (w : List ℕ) : ℝ :=
  (w.count 0 : ℝ) * rVal - (w.length : ℝ)

private lemma disc_nil : disc [] = 0 := by simp [disc]

private lemma disc_append (u v : List ℕ) : disc (u ++ v) = disc u + disc v := by
  simp only [disc, List.count_append, List.length_append, Nat.cast_add]
  ring

private lemma disc_singleton_zero : disc [0] = (1 + Real.sqrt 5) / 2 := by
  simp [disc, rVal]; ring

private lemma disc_singleton_one : disc [1] = -1 := by
  simp [disc]

private lemma disc_sigma_zero : disc (sigma 0) = muVal * disc [0] := by
  have h1 : sigma 0 = [1, 0] := rfl
  rw [h1]
  simp only [disc, List.count_cons, List.count_nil, List.length_cons, List.length_nil]
  norm_num
  unfold rVal muVal
  nlinarith [sqrt5_sq]

private lemma disc_sigma_one : disc (sigma 1) = muVal * disc [1] := by
  have h1 : sigma 1 = [0, 1, 1] := rfl
  rw [h1]
  simp only [disc, List.count_cons, List.count_nil, List.length_cons, List.length_nil]
  norm_num
  unfold rVal muVal
  nlinarith [sqrt5_sq]

private lemma isBin_sigma {c : ℕ} : ∀ x ∈ sigma c, x = 0 ∨ x = 1 := by
  cases c with
  | zero => intro x hx; simp [sigma] at hx; omega
  | succ c' => intro x hx; simp [sigma] at hx; omega

private lemma isBin_iter (k : ℕ) : ∀ x ∈ iter k, x = 0 ∨ x = 1 := by
  induction k with
  | zero => intro x hx; simp [iter] at hx; left; exact hx
  | succ k ih =>
    intro x hx
    rw [iter, Function.iterate_succ_apply'] at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨c, _, hxc⟩ := hx
    exact isBin_sigma x hxc

private lemma disc_flatMap_sigma {w : List ℕ} (hw : ∀ x ∈ w, x = 0 ∨ x = 1) :
    disc (w.flatMap sigma) = muVal * disc w := by
  induction w with
  | nil => simp [disc_nil]
  | cons a rest ih =>
    have ha : a = 0 ∨ a = 1 := hw a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x = 0 ∨ x = 1 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, disc_append, ih hrest]
    have hcons : a :: rest = [a] ++ rest := rfl
    rw [hcons, disc_append, mul_add]
    congr 1
    rcases ha with rfl | rfl
    · exact disc_sigma_zero
    · exact disc_sigma_one

private lemma flatMap_take_decomp (w : List ℕ) (j : ℕ) (hj : j < (w.flatMap sigma).length) :
    ∃ (i : ℕ) (hi : i < w.length) (t : ℕ) (ht : t < (sigma w[i]).length),
      (w.flatMap sigma).take j = (w.take i).flatMap sigma ++ (sigma w[i]).take t ∧
      (w.flatMap sigma)[j] = (sigma w[i])[t] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append] at hj ⊢
    by_cases hja : j < (sigma a).length
    · refine ⟨0, Nat.zero_lt_succ _, j, hja, ?_, ?_⟩
      · rw [List.take_zero, List.flatMap_nil, List.nil_append,
          List.take_append_of_le_length (le_of_lt hja)]; rfl
      · rw [List.getElem_append_left hja]; rfl
    · have hj' : j - (sigma a).length < (rest.flatMap sigma).length := by omega
      obtain ⟨i, hi, t, ht, htake, hget⟩ := ih (j - (sigma a).length) hj'
      refine ⟨i + 1, Nat.succ_lt_succ hi, t, ht, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (by omega),
          List.take_succ_cons, List.flatMap_cons, List.append_assoc, htake]
        rfl
      · rw [List.getElem_append_right (by omega)]
        exact hget

private noncomputable def inBounds (c : ℕ) (x : ℝ) : Prop :=
  if c = 0 then -(1 + Real.sqrt 5) / 2 ≤ x ∧ x ≤ 1
  else (1 - Real.sqrt 5) / 2 ≤ x ∧ x ≤ (3 + Real.sqrt 5) / 2

private lemma iter_prefix_bounds (k : ℕ) :
    ∀ (j : ℕ) (hj : j < (iter k).length),
      inBounds (iter k)[j] (disc ((iter k).take j)) := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simp [iter] at hj; omega
    subst hj0
    simp only [iter, Function.iterate_zero_apply, List.getElem_cons_zero, List.take_zero,
      disc_nil, inBounds, ↓reduceIte]
    constructor <;> linarith [sqrt5_bounds.1]
  | succ k ih =>
    intro j hj
    have hstep : iter (k + 1) = (iter k).flatMap sigma := by
      rw [iter, Function.iterate_succ_apply']; rfl
    revert hj
    rw [hstep]
    intro hj
    obtain ⟨i, hi, t, ht, htake, hget⟩ := flatMap_take_decomp (iter k) j hj
    rw [htake, hget, disc_append, disc_flatMap_sigma (fun x hx => isBin_iter k x (List.mem_of_mem_take hx))]
    have hih := ih i hi
    have hbin := isBin_iter k (iter k)[i] (List.getElem_mem hi)
    set x := disc ((iter k).take i)
    generalize (iter k)[i] = c at ht hih hbin ⊢
    rcases hbin with rfl | rfl
    · simp only [inBounds, ↓reduceIte] at hih
      have ht2 : t < 2 := by simpa [sigma] using ht
      interval_cases t
      · simp only [sigma, List.getElem_cons_zero, List.take_zero, disc_nil, add_zero, inBounds,
          one_ne_zero, ↓reduceIte]
        unfold muVal
        constructor <;> nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2, hih.1, hih.2]
      · simp only [sigma, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, disc_singleton_one, inBounds, ↓reduceIte]
        unfold muVal
        constructor <;> nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2, hih.1, hih.2]
    · simp only [inBounds, one_ne_zero, ↓reduceIte] at hih
      have ht3 : t < 3 := by simpa [sigma] using ht
      interval_cases t
      · simp only [sigma, List.getElem_cons_zero, List.take_zero, disc_nil, add_zero, inBounds,
          ↓reduceIte]
        unfold muVal
        constructor <;> nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2, hih.1, hih.2]
      · simp only [sigma, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, disc_singleton_zero, inBounds, one_ne_zero, ↓reduceIte]
        unfold muVal
        constructor <;> nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2, hih.1, hih.2]
      · have hd01 : disc [0, 1] = (Real.sqrt 5 - 1) / 2 := by
          have : ([0, 1] : List ℕ) = [0] ++ [1] := rfl
          rw [this, disc_append, disc_singleton_zero, disc_singleton_one]; ring
        simp only [sigma, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
          List.take_zero, hd01, inBounds, one_ne_zero, ↓reduceIte]
        unfold muVal
        constructor <;> nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2, hih.1, hih.2]

private lemma iter_prefix_add_two (k : ℕ) : (iter k) <+: (iter (k + 2)) := by
  induction k with
  | zero =>
    have h0 : iter 0 = [0] := rfl
    have h2 : iter 2 = [0, 1, 1, 1, 0] := rfl
    rw [h0, h2]
    exact ⟨[1, 1, 1, 0], rfl⟩
  | succ k ih =>
    obtain ⟨tail, htail⟩ := ih
    have hk1 : iter (k + 1) = (iter k).flatMap sigma := by rw [iter, Function.iterate_succ_apply']; rfl
    have hk3 : iter (k + 3) = (iter (k + 2)).flatMap sigma := by rw [iter, Function.iterate_succ_apply']; rfl
    rw [hk1, hk3, ← htail, List.flatMap_append]
    exact ⟨tail.flatMap sigma, rfl⟩

private lemma iter_even_prefix {a b : ℕ} (hab : a ≤ b) : (iter (2 * a)) <+: (iter (2 * b)) := by
  induction hab with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (iter_prefix_add_two (2 * m))

private lemma length_sigma_ge_two (c : ℕ) : 2 ≤ (sigma c).length := by
  cases c <;> simp [sigma]

private lemma length_flatMap_sigma_ge (w : List ℕ) : 2 * w.length ≤ (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_sigma_ge_two a
    omega

private lemma length_iter_ge (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have hstep : iter (k + 1) = (iter k).flatMap sigma := by rw [iter, Function.iterate_succ_apply']; rfl
    rw [hstep]
    have := length_flatMap_sigma_ge (iter k)
    omega

private lemma count_zero_flatMap_sigma (w : List ℕ) : w.length ≤ (w.flatMap sigma).count 0 := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.count_append, List.length_cons]
    have ha : 1 ≤ (sigma a).count 0 := by cases a <;> simp [sigma]
    omega

private lemma A285080_eq_getElem {i M : ℕ} (hi : 1 ≤ i) (hM : i ≤ M) :
    A285080 i = (iter (2 * M))[i - 1]'(by have := length_iter_ge (2 * M); omega) := by
  unfold A285080
  have hlt1 : i - 1 < (iter (2 * i)).length := by have := length_iter_ge (2 * i); omega
  have hpref := iter_even_prefix hM
  obtain ⟨tail, htail⟩ := hpref
  rw [List.getD_eq_getElem _ _ hlt1]
  have hget : (iter (2 * i) ++ tail)[i - 1]'(by rw [List.length_append]; omega) = (iter (2 * i))[i - 1]'hlt1 :=
    List.getElem_append_left hlt1
  simpa [htail] using hget.symm

private lemma infinite_zeros : {i : ℕ | 1 ≤ i ∧ A285080 i = 0}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let w := iter (2 * (N + 1))
  have hlen : 2 * (N + 1) + 1 ≤ w.length := length_iter_ge (2 * (N + 1))
  have hcnt : 2 * N + 2 ≤ w.count 0 := by
    have hstep : w = (iter (2 * N + 1)).flatMap sigma := by
      dsimp only [w]; rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, iter, Function.iterate_succ_apply']; rfl
    rw [hstep]
    have h1 := count_zero_flatMap_sigma (iter (2 * N + 1))
    have h2 := length_iter_ge (2 * N + 1)
    omega
  have hdrop : (w.drop N).count 0 ≥ 1 := by
    have hsplit : w = w.take N ++ w.drop N := (List.take_append_drop N w).symm
    have hc : w.count 0 = (w.take N).count 0 + (w.drop N).count 0 := by
      conv_lhs => rw [hsplit]
      exact List.count_append
    have hle : (w.take N).count 0 ≤ N := le_trans (List.count_le_length) (by simp)
    omega
  have hmem : (0 : ℕ) ∈ w.drop N := List.count_pos_iff.mp (by omega)
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hval⟩ := hmem
  rw [List.length_drop] at hj
  rw [List.getElem_drop] at hval
  refine ⟨N + j + 1, ⟨by omega, ?_⟩, by omega⟩
  have hpref := iter_even_prefix (show N + 1 ≤ N + j + 1 by omega)
  obtain ⟨tail, htail⟩ := hpref
  have heq := A285080_eq_getElem (i := N + j + 1) (M := N + j + 1) (by omega) le_rfl
  rw [heq]
  have hltw : N + j < w.length := by omega
  have hget : (w ++ tail)[N + j]'(by rw [List.length_append]; omega) = w[N + j]'hltw :=
    List.getElem_append_left hltw
  have hsub : N + j + 1 - 1 = N + j := by omega
  simpa [w, htail, hsub] using hget.trans hval

private lemma count_take_eq_card_filter (w : List ℕ) (m : ℕ) (hm : m ≤ w.length) :
    (w.take m).count 0 = ((Finset.range m).filter fun j => w.getD j 0 = 0).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htake : w.take (m + 1) = w.take m ++ [w[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.count_append, ih (by omega), Finset.range_add_one, Finset.filter_insert]
    have hgetD : w.getD m 0 = w[m]'(by omega) := List.getD_eq_getElem w 0 (by omega)
    rw [hgetD]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), List.count_singleton]
      simp [h]
    · rw [List.count_singleton]
      have hne : (w[m] == 0) = false := beq_false_of_ne h
      simp [hne]

private lemma irrational_rVal : Irrational rVal := by
  have h5 : Irrational (Real.sqrt 5) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨k, hk⟩
    have hkle : k ≤ 2 := by nlinarith
    interval_cases k <;> norm_num at hk)
  have hadd : Irrational (3 + Real.sqrt 5) := h5.ratCast_add 3
  have hdiv : Irrational ((3 + Real.sqrt 5) / 2) := by
    have := hadd.ratCast_mul (q := (1 / 2 : ℚ)) (by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using this
  exact hdiv

private theorem proof : ∀ n : ℕ, 1 ≤ n →
    0 < (n : ℝ) * ((3 + Real.sqrt 5) / 2) - a n ∧
      (n : ℝ) * ((3 + Real.sqrt 5) / 2) - a n < (3 + Real.sqrt 5) / 2 := by
  intro n hn
  let P : ℕ → Prop := fun i => 1 ≤ i ∧ A285080 i = 0
  have hinf : {i | P i}.Infinite := infinite_zeros
  have han_mem : P (a n) := Nat.nth_mem_of_infinite hinf (n - 1)
  have han1 : 1 ≤ a n := han_mem.1
  have han0 : A285080 (a n) = 0 := han_mem.2
  have hcount_lt : Nat.count P (a n) = n - 1 := by
    have := Nat.count_nth_of_infinite hinf (n - 1)
    exact this
  let K := 2 * a n
  let w := iter K
  have hlen : a n ≤ w.length := by
    have h1 := length_iter_ge (2 * a n)
    dsimp only [w, K]; omega
  have hget_an : w[a n - 1]'(by omega) = 0 := by
    have := A285080_eq_getElem (i := a n) (M := a n) han1 le_rfl
    rw [← this, han0]
  have hcnt_prev : (w.take (a n - 1)).count 0 = n - 1 := by
    rw [count_take_eq_card_filter w (a n - 1) (by omega), ← hcount_lt, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      rw [A285080_eq_getElem (i := j + 1) (M := a n) (by omega) (by omega)]
      have hgd : w.getD j 0 = w[j]'(by omega) := List.getD_eq_getElem w 0 (by omega)
      rw [hgd] at hj
      exact hj.2
    · intro j₁ _ j₂ _ h; omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i - 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hgd : w.getD (i - 1) 0 = w[i - 1]'(by omega) := List.getD_eq_getElem w 0 (by omega)
      rw [hgd]
      have heq := A285080_eq_getElem (i := i) (M := a n) hi.2.1 (by omega)
      rw [← heq]
      exact hi.2.2
  have htake_eq : w.take (a n) = w.take (a n - 1) ++ [0] := by
    have h1 : a n = (a n - 1) + 1 := (Nat.sub_add_cancel han1).symm
    conv_lhs => rw [h1]
    rw [List.take_succ_eq_append_getElem (by omega), hget_an]
  have hdisc_an : disc (w.take (a n)) = (n : ℝ) * rVal - (a n : ℝ) := by
    rw [disc, htake_eq, List.count_append, hcnt_prev, List.count_singleton, beq_self_eq_true, if_pos rfl,
      List.length_append, List.length_take_of_le (by omega), List.length_singleton,
      Nat.sub_add_cancel hn, Nat.sub_add_cancel han1]
  have hbd := iter_prefix_bounds K (a n - 1) (by dsimp only [w] at hlen; omega)
  rw [hget_an] at hbd
  simp only [inBounds, ↓reduceIte] at hbd
  have hdisc_eq : disc (w.take (a n)) = disc (w.take (a n - 1)) + (1 + Real.sqrt 5) / 2 := by
    rw [htake_eq, disc_append, disc_singleton_zero]
  have hle_lo : 0 ≤ (n : ℝ) * rVal - (a n : ℝ) := by
    rw [← hdisc_an, hdisc_eq]; linarith [hbd.1]
  have hle_hi : (n : ℝ) * rVal - (a n : ℝ) ≤ rVal := by
    rw [← hdisc_an, hdisc_eq]; unfold rVal; linarith [hbd.2]
  have hne_lo : (n : ℝ) * rVal - (a n : ℝ) ≠ 0 := by
    intro heq
    have hrat : rVal = (((a n : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast
      rw [eq_div_iff hn0]
      linarith
    exact irrational_rVal ⟨(a n : ℚ) / (n : ℚ), hrat.symm⟩
  have hne_hi : (n : ℝ) * rVal - (a n : ℝ) ≠ rVal := by
    intro heq
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : (1 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast han1
      rw [Nat.cast_one, one_mul] at heq
      linarith
    · have hrat : rVal = (((a n : ℚ) / ((n - 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        have hn0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
          have : 1 ≤ n - 1 := by omega
          exact_mod_cast (by omega : n - 1 ≠ 0)
        push_cast
        rw [eq_div_iff hn0, Nat.cast_sub hn, Nat.cast_one]
        linarith
      exact irrational_rVal ⟨(a n : ℚ) / ((n - 1 : ℕ) : ℚ), hrat.symm⟩
  exact ⟨lt_of_le_of_ne hle_lo hne_lo.symm, lt_of_le_of_ne hle_hi hne_hi⟩

end OMA.P_oeis_a285081

theorem OMA.solution : type_of% @OMA.S_oeis_a285081.main := OMA.P_oeis_a285081.proof
