import OMAStatements.S_mo_315485

namespace OMA.S_mo_315485.Proof

private def IsPartitionLo (lo n k : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ l.length = k ∧ (∀ a ∈ l, lo ≤ a) ∧ (∀ a ∈ l, 0 < a) ∧
    l.Pairwise (fun a b => a < b ∧ a ∣ b)

private lemma list_map_mul_div (a : ℕ) :
    ∀ t : List ℕ, (∀ x ∈ t, a ∣ x) → (t.map (· / a)).map (a * ·) = t
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, Nat.mul_div_cancel' (h x List.mem_cons_self)]
    congr 1
    exact list_map_mul_div a xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma list_sum_map_mul (a : ℕ) (l : List ℕ) :
    (l.map (a * ·)).sum = a * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma pairwise_map_div (a : ℕ) (ha : 0 < a) :
    ∀ t : List ℕ, (∀ x ∈ t, a ∣ x) →
      t.Pairwise (fun x y => x < y ∧ x ∣ y) →
      (t.map (· / a)).Pairwise (fun x y => x < y ∧ x ∣ y)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hdvd, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.pairwise_cons]
    have hax : a ∣ x := hdvd x List.mem_cons_self
    have hxs_dvd : ∀ y ∈ xs, a ∣ y := fun y hy => hdvd y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, pairwise_map_div a ha xs hxs_dvd hpw.2⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    have hay : a ∣ y := hxs_dvd y hy
    rcases hpw.1 y hy with ⟨hlt, hxy⟩
    constructor
    · have hx_e := Nat.mul_div_cancel' hax
      have hy_e := Nat.mul_div_cancel' hay
      nlinarith
    · rcases hxy with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left ha
      have hx_e := Nat.mul_div_cancel' hax
      calc a * (x * c / a) = x * c := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hax c)
        _ = a * (x / a) * c := by rw [hx_e]
        _ = a * ((x / a) * c) := by ring

private lemma isPartition_div {n k a : ℕ} {l : List ℕ} (ha : 0 < a)
    (hdvd : ∀ x ∈ l, a ∣ x) (hl : IsPartition n k l) :
    IsPartition (n / a) k (l.map (· / a)) := by
  rcases hl with ⟨hsum, hlen, hpos, hpw⟩
  have han : a ∣ n := by rw [← hsum]; exact List.dvd_sum hdvd
  refine ⟨?_, by simpa using hlen, ?_, pairwise_map_div a ha l hdvd hpw⟩
  · apply Nat.eq_of_mul_eq_mul_left ha
    rw [← list_sum_map_mul, list_map_mul_div a l hdvd, hsum, Nat.mul_div_cancel' han]
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Nat.div_pos (Nat.le_of_dvd (hpos x hx) (hdvd x hx)) ha

private lemma mem_partitions_iff :
    ∀ k lo n l, l ∈ partitions lo k n ↔ IsPartitionLo lo n k l := by
  intro k
  induction k with
  | zero =>
    intro lo n l
    simp only [partitions, IsPartitionLo]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hlen, _, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [hn, ite_false, Finset.notMem_empty, false_iff]
      rintro ⟨hsum, hlen, _, _, _⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this
      exact hn hsum.symm
  | succ k ih =>
    intro lo n l
    simp only [partitions, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨d, ⟨⟨hd_dvd, hn0⟩, hlo⟩, l', hl', rfl⟩
      rw [ih] at hl'
      rcases hl' with ⟨hsum', hlen', hge2', hpos', hpw'⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)
      have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd) hd_pos
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.sum_cons, list_sum_map_mul, hsum']
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hsub : d * (n / d - 1) + d = d * (n / d) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hnd_pos]
        omega
      · simp [hlen']
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hlo
        · rcases List.mem_map.mp ha' with ⟨x, hx, rfl⟩
          have hx2 := hge2' x hx
          nlinarith
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hd_pos
        · rcases List.mem_map.mp ha' with ⟨x, hx, rfl⟩
          exact Nat.mul_pos hd_pos (hpos' x hx)
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
          have hx2 := hge2' x hx
          exact ⟨by nlinarith, dvd_mul_right d x⟩
        · rw [List.pairwise_map]
          exact hpw'.imp fun {a b} ⟨hab_lt, hab_dvd⟩ =>
            ⟨Nat.mul_lt_mul_of_pos_left hab_lt hd_pos, mul_dvd_mul_left d hab_dvd⟩
    · rintro ⟨hsum, hlen, hlo, hpos, hpw⟩
      cases l with
      | nil => simp at hlen
      | cons d t =>
        rw [List.pairwise_cons] at hpw
        rcases hpw with ⟨hd_t, hpw_t⟩
        have hd_pos : 0 < d := hpos d List.mem_cons_self
        have hd_lo : lo ≤ d := hlo d List.mem_cons_self
        have ht_dvd : ∀ x ∈ t, d ∣ x := fun x hx => (hd_t x hx).2
        have hsum_t_dvd : d ∣ t.sum := List.dvd_sum ht_dvd
        have hn_dvd : d ∣ n := by
          rw [← hsum, List.sum_cons]
          exact dvd_add dvd_rfl hsum_t_dvd
        have hn0 : n ≠ 0 := by
          rw [← hsum, List.sum_cons]
          omega
        let l' : List ℕ := t.map (· / d)
        have ht_eq : l'.map (d * ·) = t := list_map_mul_div d t ht_dvd
        refine ⟨d, ⟨⟨hn_dvd, hn0⟩, hd_lo⟩, l', ?_, ?_⟩
        · rw [ih]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have hmul_sum : d * l'.sum = t.sum := by
              rw [← list_sum_map_mul, ht_eq]
            have hn_eq : d + t.sum = n := by simpa [List.sum_cons] using hsum
            have hdiv : d * (n / d) = n := Nat.mul_div_cancel' hn_dvd
            have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hn_dvd) hd_pos
            have hmul_eq : d * l'.sum = d * (n / d - 1) := by
              rw [Nat.mul_sub_one, hdiv]
              omega
            exact Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
          · simp [l'] at hlen ⊢; omega
          · intro a ha
            rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
            have hdx := hd_t x hx
            have hx_eq : d * (x / d) = x := Nat.mul_div_cancel' hdx.2
            have hlt : d < d * (x / d) := by rw [hx_eq]; exact hdx.1
            have : 1 < x / d := by nlinarith
            omega
          · intro a ha
            rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
            have hdx := hd_t x hx
            exact Nat.div_pos hdx.1.le hd_pos
          · exact pairwise_map_div d hd_pos t ht_dvd hpw_t
        · rw [ht_eq]

private lemma clause1 : ∀ n k l, l ∈ partitions 1 k n ↔ IsPartition n k l := by
  intro n k l
  rw [mem_partitions_iff]
  simp only [IsPartitionLo, IsPartition]
  constructor
  · rintro ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩; exact ⟨h1, h2, fun a ha => h4 a ha, h4, h5⟩

private lemma card_partitions_eq_count :
    ∀ k lo n, (partitions lo k n).card = count lo k n := by
  intro k
  induction k with
  | zero =>
    intro lo n
    simp only [partitions, count]
    split_ifs <;> simp
  | succ k ih =>
    intro lo n
    simp only [partitions, count]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro d hd
      have hd_pos : 0 < d := by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        exact Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
      rw [Finset.card_image_of_injective]
      · exact ih 2 (n / d - 1)
      · intro l1 l2 h
        have hmap : l1.map (d * ·) = l2.map (d * ·) := (List.cons.inj h).2
        exact List.map_injective_iff.mpr (mul_right_injective₀ hd_pos.ne') hmap
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨l2, _, h2⟩
      exact hne (List.cons.inj h2).1.symm

private def pow4List : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => pow4List k ++ [3 * 4 ^ k]

private lemma pow4List_sum (k : ℕ) : (pow4List k).sum = 2 ^ (2 * k) := by
  induction k with
  | zero => simp [pow4List]
  | succ k ih =>
    simp only [pow4List, List.sum_append, List.sum_singleton, ih]
    have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    have h2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    linarith

private lemma pow4List_length (k : ℕ) : (pow4List k).length = k + 1 := by
  induction k with
  | zero => simp [pow4List]
  | succ k ih => simp [pow4List, ih]

private lemma pow4List_pos (k : ℕ) : ∀ a ∈ pow4List k, 0 < a := by
  induction k with
  | zero => simp [pow4List]
  | succ k ih =>
    intro a ha
    simp only [pow4List, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · positivity

private lemma pow4List_lt_and_dvd (k : ℕ) :
    ∀ a ∈ pow4List k, a < 3 * 4 ^ k ∧ a ∣ 3 * 4 ^ k := by
  induction k with
  | zero =>
    intro a ha
    simp only [pow4List, List.mem_singleton] at ha
    subst ha
    norm_num
  | succ k ih =>
    intro a ha
    simp only [pow4List, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rcases ih a ha with ⟨hlt, hdvd⟩
      have hpow : 3 * 4 ^ (k + 1) = 4 * (3 * 4 ^ k) := by rw [pow_succ]; ring
      rw [hpow]
      exact ⟨by omega, dvd_mul_of_dvd_right hdvd 4⟩
    · have hpow : 3 * 4 ^ (k + 1) = 4 * (3 * 4 ^ k) := by rw [pow_succ]; ring
      rw [hpow]
      have hpos : 0 < 3 * 4 ^ k := by positivity
      exact ⟨by omega, dvd_mul_left (3 * 4 ^ k) 4⟩

private lemma pow4List_pairwise (k : ℕ) :
    (pow4List k).Pairwise (fun a b => a < b ∧ a ∣ b) := by
  induction k with
  | zero => simp [pow4List]
  | succ k ih =>
    simp only [pow4List, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
      forall_eq, true_and]
    exact ⟨ih, fun a ha => pow4List_lt_and_dvd k a ha⟩

private lemma isPartition_scale {n k m : ℕ} {l : List ℕ} (hm : 0 < m)
    (hl : IsPartition n k l) : IsPartition (m * n) k (l.map (m * ·)) := by
  rcases hl with ⟨hsum, hlen, hpos, hpw⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [list_sum_map_mul, hsum]
  · simp [hlen]
  · intro a ha
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    exact Nat.mul_pos hm (hpos x hx)
  · rw [List.pairwise_map]
    exact hpw.imp fun {a b} ⟨hlt, hdvd⟩ =>
      ⟨Nat.mul_lt_mul_of_pos_left hlt hm, mul_dvd_mul_left m hdvd⟩

private lemma isPartition_pow4_mul (k m : ℕ) (hm : 0 < m) :
    IsPartition (m * 2 ^ (2 * k)) (k + 1) ((pow4List k).map (m * ·)) := by
  apply isPartition_scale hm
  exact ⟨pow4List_sum k, pow4List_length k, pow4List_pos k, pow4List_pairwise k⟩

private lemma exists_partition_of_cutoff :
    ∀ k n, cutoff k ≤ n → ∃ l, IsPartition n (k + 1) l := by
  intro k
  induction k with
  | zero =>
    intro n hn
    refine ⟨[n], ?_⟩
    simp only [cutoff] at hn
    refine ⟨by simp, by simp, ?_, by simp⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    omega
  | succ k ih =>
    intro n hn
    by_cases hdvd : 2 ^ (2 * (k + 1)) ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      have hm : 0 < m := by
        have hcut : 0 < cutoff (k + 1) := by
          simp only [cutoff]
          positivity
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hn
        omega
      refine ⟨(pow4List (k + 1)).map (m * ·), ?_⟩
      simpa [mul_comm] using isPartition_pow4_mul (k + 1) m hm
    · have hn_pos : 0 < n := by
        have hcut : 0 < cutoff (k + 1) := by simp only [cutoff]; positivity
        omega
      set t := padicValNat 2 n
      have h2t_dvd : 2 ^ t ∣ n := pow_padicValNat_dvd
      have ht_lt : t < 2 * (k + 1) := by
        by_contra hge
        push_neg at hge
        exact hdvd (dvd_trans (Nat.pow_dvd_pow 2 hge) h2t_dvd)
      have h2t_le : 2 ^ t ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by norm_num) ht_lt.le
      set q := n / 2 ^ t
      have hq_mul : 2 ^ t * q = n := Nat.mul_div_cancel' h2t_dvd
      have hq_odd : ¬ (2 ∣ q) := by
        intro h2q
        have hpow_succ : 2 ^ (t + 1) ∣ n := by
          rw [pow_succ, ← hq_mul]
          exact mul_dvd_mul_left (2 ^ t) h2q
        have hle : t + 1 ≤ t := (padicValNat_dvd_iff_le hn_pos.ne').mp hpow_succ
        omega
      have hq_ge : 2 * cutoff k + 1 ≤ q := by
        simp only [cutoff] at hn
        have h1 : 2 ^ t * (2 * cutoff k + 1) ≤ 2 ^ (2 * (k + 1)) * (2 * cutoff k + 1) :=
          Nat.mul_le_mul_right _ h2t_le
        have h2 : 2 ^ t * (2 * cutoff k + 1) ≤ 2 ^ t * q := by omega
        exact Nat.le_of_mul_le_mul_left h2 (by positivity)
      set m := (q - 1) / 2
      have hm_eq : 2 * m + 1 = q := by omega
      have hm_ge : cutoff k ≤ m := by omega
      rcases ih m hm_ge with ⟨l, hl⟩
      have hl_scaled := isPartition_scale (m := 2 * 2 ^ t) (by positivity) hl
      rcases hl_scaled with ⟨hsum_s, hlen_s, hpos_s, hpw_s⟩
      refine ⟨2 ^ t :: l.map ((2 * 2 ^ t) * ·), ?_, ?_, ?_, ?_⟩
      · rw [List.sum_cons, hsum_s]
        have : 2 ^ t + 2 * 2 ^ t * m = 2 ^ t * (2 * m + 1) := by ring
        rw [this, hm_eq, hq_mul]
      · simp [hlen_s]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · positivity
        · exact hpos_s a ha'
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw_s⟩
        intro b hb
        rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
        have hx_pos : 0 < x := hl.2.2.1 x hx
        have h2t_pos : 0 < 2 ^ t := by positivity
        refine ⟨by nlinarith, ⟨2 * x, by ring⟩⟩

private lemma clause4 :
    ∀ k b : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 0 < n → M ∣ n → b ≤ count 1 (k + 2) n := by
  intro k b
  let q : ℕ → ℕ := fun j => 2 ^ (2 * k + 1) * (j + 1) + 1
  let M : ℕ := ∏ j ∈ Finset.range b, q j
  have hM_pos : 0 < M := Finset.prod_pos fun j _ => by dsimp [q]; positivity
  refine ⟨M, hM_pos, fun n hn hMn => ?_⟩
  rw [← card_partitions_eq_count]
  let f : ℕ → List ℕ := fun j =>
    (n / q j) :: ((pow4List k).map ((2 * (j + 1) * (n / q j)) * ·))
  have hf_mem : ∀ j ∈ Finset.range b, f j ∈ partitions 1 (k + 2) n := by
    intro j hj
    rw [clause1]
    have hqj_dvd : q j ∣ n := dvd_trans (Finset.dvd_prod_of_mem q hj) hMn
    have hqj_pos : 0 < q j := by dsimp [q]; positivity
    set d := n / q j with hd_def
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hqj_dvd) hqj_pos
    have hdq : d * q j = n := Nat.div_mul_cancel hqj_dvd
    have hl_base := isPartition_pow4_mul k (2 * (j + 1) * d) (by positivity)
    rcases hl_base with ⟨hsum_b, hlen_b, hpos_b, hpw_b⟩
    have hf_eq : f j = d :: ((pow4List k).map ((2 * (j + 1) * d) * ·)) := by
      simp [f, hd_def]
    rw [hf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.sum_cons, hsum_b]
      have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ]; ring
      calc d + 2 * (j + 1) * d * 2 ^ (2 * k)
          = d * (2 * 2 ^ (2 * k) * (j + 1) + 1) := by ring
        _ = d * q j := by rw [← hpow]
        _ = n := hdq
    · simp [hlen_b]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hd_pos
      · exact hpos_b a ha'
    · rw [List.pairwise_cons]
      refine ⟨?_, hpw_b⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := pow4List_pos k y hy
      refine ⟨?_, ⟨2 * (j + 1) * y, by ring⟩⟩
      have h2y : 2 ≤ 2 * (j + 1) * y := by nlinarith
      nlinarith
  have hf_inj : Set.InjOn f (Finset.range b : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    have hhead : n / q j1 = n / q j2 := (List.cons.inj heq).1
    have hq1_dvd : q j1 ∣ n := dvd_trans (Finset.dvd_prod_of_mem q (Finset.mem_coe.mp hj1)) hMn
    have hq2_dvd : q j2 ∣ n := dvd_trans (Finset.dvd_prod_of_mem q (Finset.mem_coe.mp hj2)) hMn
    have h1 : n / q j1 * q j1 = n := Nat.div_mul_cancel hq1_dvd
    have h2 : n / q j2 * q j2 = n := Nat.div_mul_cancel hq2_dvd
    have hd_pos : 0 < n / q j1 := Nat.div_pos (Nat.le_of_dvd hn hq1_dvd) (by dsimp [q]; positivity)
    have hq_eq : q j1 = q j2 := by
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [h1, hhead, h2]
    dsimp [q] at hq_eq
    have h2k_pos : 0 < 2 ^ (2 * k + 1) := by positivity
    have hmul_eq : 2 ^ (2 * k + 1) * (j1 + 1) = 2 ^ (2 * k + 1) * (j2 + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left h2k_pos hmul_eq
    omega
  have hsub : (Finset.range b).image f ⊆ partitions 1 (k + 2) n := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
    exact hf_mem j hj
  calc b = (Finset.range b).card := (Finset.card_range b).symm
    _ = ((Finset.range b).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (partitions 1 (k + 2) n).card := Finset.card_le_card hsub

private def pow2List : ℕ → List ℕ
  | 0 => []
  | k + 1 => 1 :: (pow2List k).map (2 * ·)

private lemma pow2List_isPartition (k : ℕ) : IsPartition (2 ^ k - 1) k (pow2List k) := by
  induction k with
  | zero => simp [pow2List, IsPartition]
  | succ k ih =>
    have hsc := isPartition_scale (m := 2) (by norm_num) ih
    rcases hsc with ⟨hsum, hlen, hpos, hpw⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pow2List, List.sum_cons, hsum]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      rw [pow_succ']
      omega
    · simp [pow2List, hlen]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · norm_num
      · exact hpos a ha'
    · simp only [pow2List, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro b hb
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have hx_pos := ih.2.2.1 x hx
      exact ⟨by omega, one_dvd _⟩

private lemma min_sum_and_unique :
    ∀ k, (∀ n l, IsPartition n k l → 2 ^ k - 1 ≤ n) ∧
      (∀ l, IsPartition (2 ^ k - 1) k l → l = pow2List k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro n l _; simp
    · intro l hl
      exact List.eq_nil_of_length_eq_zero hl.2.1
  | succ k ih =>
    have hmin : ∀ n l, IsPartition n (k + 1) l → 2 ^ (k + 1) - 1 ≤ n := by
      intro n l hl
      rw [← clause1] at hl
      simp only [partitions, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_image] at hl
      rcases hl with ⟨d, ⟨⟨hd_dvd, hn0⟩, hd1⟩, l', hl', _⟩
      rw [mem_partitions_iff] at hl'
      rcases hl' with ⟨hsum', hlen', hge2', hpos', hpw'⟩
      have hl'_even_ge : 2 * (2 ^ k - 1) ≤ n / d - 1 := by
        cases k with
        | zero => simp
        | succ k' =>
          cases l' with
          | nil => simp at hlen'
          | cons a t =>
            have ha2 : 2 ≤ a := hge2' a List.mem_cons_self
            have hdiv : ∀ x ∈ a :: t, a ∣ x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact dvd_rfl
              · exact ((List.pairwise_cons.mp hpw').1 x hx').2
            have ha_pos : 0 < a := by omega
            have hl'' := isPartition_div ha_pos hdiv ⟨hsum', hlen', hpos', hpw'⟩
            have hbound := ih.1 _ _ hl''
            have ha_sum : a ∣ n / d - 1 := by rw [← hsum']; exact List.dvd_sum hdiv
            have hmul_sum : a * ((n / d - 1) / a) = n / d - 1 := Nat.mul_div_cancel' ha_sum
            nlinarith
      have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd) (by omega)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hnd_ge : 2 ^ (k + 1) - 1 ≤ n / d := by
        rw [pow_succ']
        omega
      have hle_n : n / d ≤ n := by nlinarith
      omega
    refine ⟨hmin, ?_⟩
    intro l hl
    rw [← clause1] at hl
    simp only [partitions, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_image] at hl
    rcases hl with ⟨d, ⟨⟨hd_dvd, hn0⟩, hd1⟩, l', hl', rfl⟩
    rw [mem_partitions_iff] at hl'
    rcases hl' with ⟨hsum', hlen', hge2', hpos', hpw'⟩
    cases k with
    | zero =>
      have hl'_nil : l' = [] := List.eq_nil_of_length_eq_zero hlen'
      subst hl'_nil
      have h1 : 2 ^ 1 - 1 = 1 := by norm_num
      rw [h1] at hd_dvd
      have hd_eq : d = 1 := Nat.dvd_one.mp hd_dvd
      subst hd_eq
      rfl
    | succ k' =>
      cases l' with
      | nil => simp at hlen'
      | cons a t =>
        have ha2 : 2 ≤ a := hge2' a List.mem_cons_self
        have hdiv : ∀ x ∈ a :: t, a ∣ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact dvd_rfl
          · exact ((List.pairwise_cons.mp hpw').1 x hx').2
        have ha_pos : 0 < a := by omega
        have ha_sum : a ∣ (2 ^ (k' + 2) - 1) / d - 1 := by rw [← hsum']; exact List.dvd_sum hdiv
        have hmap_eq : ((a :: t).map (· / a)).map (a * ·) = a :: t :=
          list_map_mul_div a (a :: t) hdiv
        have hl'' := isPartition_div ha_pos hdiv ⟨hsum', hlen', hpos', hpw'⟩
        have hbound := ih.1 _ _ hl''
        have hmul_a : a * (((2 ^ (k' + 2) - 1) / d - 1) / a) = (2 ^ (k' + 2) - 1) / d - 1 :=
          Nat.mul_div_cancel' ha_sum
        have hmul_d : d * ((2 ^ (k' + 2) - 1) / d) = 2 ^ (k' + 2) - 1 := Nat.mul_div_cancel' hd_dvd
        have hnd_pos : 1 ≤ (2 ^ (k' + 2) - 1) / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd) (by omega)
        set Q := ((2 ^ (k' + 2) - 1) / d - 1) / a
        set P := (2 ^ (k' + 2) - 1) / d
        set M := 2 ^ (k' + 1) - 1
        have hM_pos : 1 ≤ M := by
          have := Nat.one_le_pow k' 2 (by norm_num)
          dsimp only [M]; rw [pow_succ']; omega
        have h2M : 2 ^ (k' + 2) - 1 = 2 * M + 1 := by
          have := Nat.one_le_pow k' 2 (by norm_num)
          dsimp only [M]; rw [pow_succ', pow_succ']; omega
        have hP_eq : P = a * Q + 1 := by omega
        have hdP_eq : d * P = 2 * M + 1 := by rw [← h2M]; exact hmul_d
        have hd_eq : d = 1 := by nlinarith
        have ha_eq : a = 2 := by nlinarith
        have hQ_eq : Q = M := by nlinarith
        rw [hQ_eq] at hl''
        have hrec := ih.2 _ hl''
        rw [hd_eq, ← hmap_eq, hrec, ha_eq]
        simp [pow2List]

private lemma main_proof :
    (∀ n k l, l ∈ partitions 1 k n ↔ IsPartition n k l) ∧
    (∀ n k, (partitions 1 k n).card = count 1 k n) ∧
    (∀ n k, cutoff k ≤ n → ∃ l, IsPartition n (k+1) l) ∧
    (∀ k b : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 0 < n → M ∣ n → b ≤ count 1 (k+2) n) ∧
    (∀ k, (∀ n l, IsPartition n k l → 2^k-1 ≤ n) ∧ ∃! l, IsPartition (2^k-1) k l) := by
  refine ⟨clause1, fun n k => card_partitions_eq_count k 1 n,
    fun n k h => exists_partition_of_cutoff k n h, clause4, ?_⟩
  intro k
  exact ⟨(min_sum_and_unique k).1, pow2List k, pow2List_isPartition k, (min_sum_and_unique k).2⟩

end OMA.S_mo_315485.Proof

theorem OMA.solution : type_of% @OMA.S_mo_315485.main :=
  OMA.S_mo_315485.Proof.main_proof
