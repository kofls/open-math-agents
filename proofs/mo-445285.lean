import OMAStatements.S_mo_445285

open Finset

namespace OMA.S_mo_445285.Proof

private def a (j : ℕ) : ℚ := (involutions j : ℚ) / (j.factorial : ℚ)

private def b (m : ℕ) : ℚ := (longCycles m : ℚ) / (m.factorial : ℚ)

private def d (m : ℕ) : ℚ :=
  match m with
  | 0 => b 0
  | m + 1 => b (m + 1) - b m

private lemma R_eq_sum (n k : ℕ) :
    R n k = ∑ j ∈ range (k + 1), (j : ℚ) ^ n * a j * b (k - j) := by
  unfold R a b
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hch : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  have hkjf : ((k - j).factorial : ℚ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hjf, hkjf, hkf]
  rw [← hch]
  ring

private lemma mul_a_succ (j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * a (j + 1) = a j + (if j = 0 then 0 else a (j - 1)) := by
  cases j with
  | zero =>
    simp [a, involutions]
  | succ j =>
    have hj1 : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    have hj0 : (j.factorial : ℚ) ≠ 0 := by positivity
    have hfac2 : (((j + 2).factorial : ℕ) : ℚ) = ((j + 2 : ℕ) : ℚ) * ((j + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac1 : (((j + 1).factorial : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    simp only [a, involutions, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [hfac2, hfac1]
    push_cast
    have h1 : ((j : ℚ) + 1 + 1) ≠ 0 := by positivity
    have h2 : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hj0, h1, h2]
    ring

private lemma mul_d_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * d (m + 1) = -(d m + (if m = 0 then 0 else d (m - 1))) := by
  cases m with
  | zero =>
    simp [d, b, longCycles]
  | succ m =>
    cases m with
    | zero =>
      simp [d, b, longCycles]
    | succ m =>
      simp only [d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hb_rec : ((m + 3 : ℕ) : ℚ) * b (m + 3) =
          ((m + 2 : ℕ) : ℚ) * b (m + 2) + b m := by
        unfold b
        simp only [longCycles]
        have hf0 : (m.factorial : ℚ) ≠ 0 := by positivity
        have h3 : ((m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfac3 : ((m + 3).factorial : ℚ) =
            ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hfac2 : ((m + 2).factorial : ℚ) =
            ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        rw [hfac3, hfac2]
        push_cast
        field_simp [hf0, h1, h2, h3]
      have hmul : ((m + 3 : ℕ) : ℚ) * (b (m + 3) - b (m + 2)) = b m - b (m + 2) := by
        have hstep : ((m + 3 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) + 1 := by push_cast; ring
        rw [mul_sub, hb_rec, hstep]
        ring
      linarith

private lemma conv_a_d_zero (r : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ range (r + 1), a i * d (r - i) = 0 := by
  have hr_ne : (r : ℚ) ≠ 0 := by positivity
  suffices h : (r : ℚ) * ∑ i ∈ range (r + 1), a i * d (r - i) = 0 by
    exact (mul_eq_zero.mp h).resolve_left hr_ne
  have hsplit : (r : ℚ) * ∑ i ∈ range (r + 1), a i * d (r - i) =
      (∑ i ∈ range (r + 1), (i : ℚ) * a i * d (r - i)) +
        ∑ i ∈ range (r + 1), a i * (((r - i : ℕ) : ℚ) * d (r - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((r - i : ℕ) : ℚ) = (r : ℚ) - (i : ℚ) := Nat.cast_sub hir
    rw [hcast]
    ring
  rw [hsplit]
  have h1 : ∑ i ∈ range (r + 1), (i : ℚ) * a i * d (r - i) =
      (∑ j ∈ range r, a j * d (r - 1 - j)) +
        ∑ j ∈ range (r - 1), a j * d (r - 2 - j) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hsub : ∑ j ∈ range r, ((j + 1 : ℕ) : ℚ) * a (j + 1) * d (r - (j + 1)) =
        (∑ j ∈ range r, a j * d (r - 1 - j)) +
          ∑ j ∈ range r, (if j = 0 then 0 else a (j - 1)) * d (r - 1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_a_succ, add_mul, show r - (j + 1) = r - 1 - j by omega]
    rw [hsub]
    congr 1
    cases r with
    | zero => omega
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have heq : r - (j + 1) = r + 1 - 2 - j := by omega
      rw [heq]
  have h2 : ∑ i ∈ range (r + 1), a i * (((r - i : ℕ) : ℚ) * d (r - i)) =
      -((∑ j ∈ range r, a j * d (r - 1 - j)) +
        ∑ j ∈ range (r - 1), a j * d (r - 2 - j)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hsub : ∑ j ∈ range r, a j * (((r - j : ℕ) : ℚ) * d (r - j)) =
        -(∑ j ∈ range r, a j * d (r - 1 - j)) +
          -(∑ j ∈ range r, a j * (if r - 1 - j = 0 then 0 else d (r - 2 - j))) := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjr : j < r := mem_range.mp hj
      have hpos : r - j = (r - 1 - j) + 1 := by omega
      rw [hpos, mul_d_succ]
      have hsub2 : r - 1 - j - 1 = r - 2 - j := by omega
      rw [hsub2]
      ring
    rw [hsub]
    have htail : ∑ j ∈ range r, a j * (if r - 1 - j = 0 then 0 else d (r - 2 - j)) =
        ∑ j ∈ range (r - 1), a j * d (r - 2 - j) := by
      cases r with
      | zero => omega
      | succ r =>
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjr : j < r := mem_range.mp hj
        have hne : r - j ≠ 0 := by omega
        simp [hne]
    rw [htail]
    ring
  rw [h1, h2]
  ring

private lemma conv_a_b_eq_one (r : ℕ) :
    ∑ i ∈ range (r + 1), a i * b (r - i) = 1 := by
  induction r with
  | zero =>
    simp [a, b, involutions, longCycles]
  | succ r ih =>
    have hdiff : (∑ i ∈ range (r + 2), a i * b (r + 1 - i)) -
        (∑ i ∈ range (r + 1), a i * b (r - i)) =
        ∑ i ∈ range (r + 2), a i * d (r + 1 - i) := by
      rw [Finset.sum_range_succ (fun i => a i * b (r + 1 - i)),
        Finset.sum_range_succ (fun i => a i * d (r + 1 - i))]
      have hd0 : d 0 = b 0 := rfl
      simp only [Nat.sub_self, hd0]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hsub : r + 1 - i = (r - i) + 1 := by omega
      have hds : d ((r - i) + 1) = b ((r - i) + 1) - b (r - i) := rfl
      rw [hsub, hds]
      ring
    have h0 := conv_a_d_zero (r + 1) (by omega)
    linarith

private lemma pow_mul_a_eq_sum_T (n : ℕ) :
    ∀ j : ℕ, (j : ℚ) ^ n * a j = ∑ m ∈ range (j + 1), (T n m : ℚ) * a (j - m) := by
  induction n with
  | zero =>
    intro j
    rw [Finset.sum_range_succ']
    have hzero : ∑ m ∈ range j, (T 0 (m + 1) : ℚ) * a (j - (m + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp [T]
    rw [hzero]
    simp [T]
  | succ n ih =>
    intro j
    have hstep : (j : ℚ) ^ (n + 1) * a j = (j : ℚ) * ((j : ℚ) ^ n * a j) := by ring
    rw [hstep, ih j, Finset.mul_sum]
    have hsplit : ∑ m ∈ range (j + 1), (j : ℚ) * ((T n m : ℚ) * a (j - m)) =
        (∑ m ∈ range (j + 1), (m : ℚ) * (T n m : ℚ) * a (j - m)) +
          ∑ m ∈ range (j + 1), (T n m : ℚ) * (((j - m : ℕ) : ℚ) * a (j - m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hcast : ((j - m : ℕ) : ℚ) = (j : ℚ) - (m : ℚ) := Nat.cast_sub hmj
      rw [hcast]
      ring
    rw [hsplit]
    have hsecond : ∑ m ∈ range (j + 1), (T n m : ℚ) * (((j - m : ℕ) : ℚ) * a (j - m)) =
        (∑ m ∈ range j, (T n m : ℚ) * a (j - 1 - m)) +
          ∑ m ∈ range (j - 1), (T n m : ℚ) * a (j - 2 - m) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hsub : ∑ m ∈ range j, (T n m : ℚ) * (((j - m : ℕ) : ℚ) * a (j - m)) =
          (∑ m ∈ range j, (T n m : ℚ) * a (j - 1 - m)) +
            ∑ m ∈ range j, (T n m : ℚ) * (if j - 1 - m = 0 then 0 else a (j - 2 - m)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hmj : m < j := mem_range.mp hm
        have hpos : j - m = (j - 1 - m) + 1 := by omega
        rw [hpos, mul_a_succ]
        have hsub2 : j - 1 - m - 1 = j - 2 - m := by omega
        rw [hsub2]
        ring
      rw [hsub]
      congr 1
      cases j with
      | zero => simp
      | succ j =>
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hmj : m < j := mem_range.mp hm
        have hne : j - m ≠ 0 := by omega
        simp [hne]
    rw [hsecond]
    have hs1 : ∑ m ∈ range j, (T n m : ℚ) * a (j - 1 - m) =
        ∑ m ∈ range (j + 1), (if 1 ≤ m then (T n (m - 1) : ℚ) else 0) * a (j - m) := by
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h1 : 1 ≤ m + 1 := by omega
      have h2 : j - (m + 1) = j - 1 - m := by omega
      rw [if_pos h1, h2, Nat.add_sub_cancel]
    have hs2 : ∑ m ∈ range (j - 1), (T n m : ℚ) * a (j - 2 - m) =
        ∑ m ∈ range (j + 1), (if 2 ≤ m then (T n (m - 2) : ℚ) else 0) * a (j - m) := by
      cases j with
      | zero =>
        simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, Nat.zero_add,
          Finset.sum_range_one]
        simp
      | succ j =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel]
        have h0 : ¬ (2 ≤ 0) := by omega
        have h1 : ¬ (2 ≤ 1) := by omega
        simp only [h0, h1, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have h2 : 2 ≤ m + 2 := by omega
        have h3 : j + 1 - (m + 2) = j - 1 - m := by omega
        have h4 : m + 2 - 2 = m := by omega
        simp [h2, h3, h4]
    rw [hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    cases m with
    | zero =>
      simp [T]
    | succ m =>
      cases m with
      | zero =>
        simp [T]
        ring
      | succ m =>
        simp only [T, Nat.cast_add, Nat.cast_mul]
        have h1 : 1 ≤ m + 2 := by omega
        have h2 : 2 ≤ m + 2 := by omega
        have hs1' : m + 2 - 1 = m + 1 := by omega
        have hs2' : m + 2 - 2 = m := by omega
        simp only [h1, h2, hs1', hs2', ↓reduceIte]
        ring

private lemma R_eq_sum_T (n k : ℕ) :
    R n k = ∑ m ∈ range (k + 1), (T n m : ℚ) := by
  rw [R_eq_sum]
  have h1 : ∑ j ∈ range (k + 1), (j : ℚ) ^ n * a j * b (k - j) =
      ∑ j ∈ range (k + 1), ∑ m ∈ range (j + 1), (T n m : ℚ) * a (j - m) * b (k - j) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_mul_a_eq_sum_T n j, Finset.sum_mul]
  rw [h1]
  have hswap : ∑ j ∈ range (k + 1), ∑ m ∈ range (j + 1), (T n m : ℚ) * a (j - m) * b (k - j) =
      ∑ m ∈ range (k + 1), (T n m : ℚ) * ∑ i ∈ range (k - m + 1), a i * b (k - m - i) := by
    have h2 : ∀ j ∈ range (k + 1),
        ∑ m ∈ range (j + 1), (T n m : ℚ) * a (j - m) * b (k - j) =
          ∑ m ∈ range (k + 1), if m ≤ j then (T n m : ℚ) * a (j - m) * b (k - j) else 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_range]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [Finset.mul_sum]
    have hfilt : ∑ j ∈ range (k + 1),
          (if m ≤ j then (T n m : ℚ) * a (j - m) * b (k - j) else 0) =
        ∑ j ∈ (range (k + 1)).filter (fun j => m ≤ j), (T n m : ℚ) * a (j - m) * b (k - j) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [mem_filter, mem_range] at hj1 hj2
      omega
    · intro i hi
      simp only [mem_range] at hi
      refine ⟨i + m, ?_, Nat.add_sub_cancel i m⟩
      simp only [mem_filter, mem_range]
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      have heq : k - m - (j - m) = k - j := by omega
      rw [heq]
      ring
  rw [hswap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [conv_a_b_eq_one, mul_one]

private lemma main_proof :
    ∀ n k : ℕ, R n k = (T n k : ℚ) + (if k = 0 then 0 else R n (k - 1)) := by
  intro n k
  cases k with
  | zero =>
    rw [R_eq_sum_T]
    simp
  | succ k =>
    rw [R_eq_sum_T, R_eq_sum_T]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Finset.sum_range_succ]
    ring

end OMA.S_mo_445285.Proof

theorem OMA.solution : type_of% @OMA.S_mo_445285.main :=
  OMA.S_mo_445285.Proof.main_proof
