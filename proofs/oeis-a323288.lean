import OMAStatements.S_oeis_a323288

namespace OMA.P_oeis_a323288

open OMA.S_oeis_a323288

private lemma ofDigits_append_eq (A B : List ℕ) :
    Nat.ofDigits 10 (A ++ B) = Nat.ofDigits 10 A + 10 ^ A.length * Nat.ofDigits 10 B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp [Nat.ofDigits_cons, ih, pow_succ]
    ring

private lemma ofDigits_lt_pow (L : List ℕ) (hL : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a < 10 := hL a (by simp)
    have hL' : ∀ d ∈ L, d < 10 := fun d hd => hL d (by simp [hd])
    have hrec := ih hL'
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private lemma ofDigits_lt_half_pow (L : List ℕ) (hL : ∀ d ∈ L, d < 5) :
    2 * Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a < 5 := hL a (by simp)
    have hL' : ∀ d ∈ L, d < 5 := fun d hd => hL d (by simp [hd])
    have hrec := ih hL'
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private lemma ofDigits_ge_last_mul_pow (M : List ℕ) (hM : M ≠ []) :
    M.getLast hM * 10 ^ (M.length - 1) ≤ Nat.ofDigits 10 M := by
  induction M with
  | nil => contradiction
  | cons a M ih =>
    cases M with
    | nil => simp
    | cons b M' =>
      have hne : b :: M' ≠ [] := List.cons_ne_nil _ _
      have hrec := ih hne
      simp only [List.getLast_cons hne, List.length_cons, Nat.add_sub_cancel] at hrec ⊢
      rw [Nat.ofDigits_cons, pow_succ']
      nlinarith

private lemma ofDigits_lt_of_last (M : List ℕ) (hM : M ≠ []) (h10 : ∀ d ∈ M, d < 10) :
    Nat.ofDigits 10 M < (M.getLast hM + 1) * 10 ^ (M.length - 1) := by
  induction M with
  | nil => contradiction
  | cons a M ih =>
    cases M with
    | nil =>
      have ha : a < 10 := h10 a (by simp)
      simp
    | cons b M' =>
      have hne : b :: M' ≠ [] := List.cons_ne_nil _ _
      have ha : a < 10 := h10 a (by simp)
      have h10' : ∀ d ∈ b :: M', d < 10 := fun d hd => h10 d (by simp [hd])
      have hrec := ih hne h10'
      simp only [List.getLast_cons hne, List.length_cons, Nat.add_sub_cancel] at hrec ⊢
      rw [Nat.ofDigits_cons, pow_succ']
      nlinarith

private lemma digits_length_le_of_lt {x k : ℕ} (hx : x < 10 ^ k) :
    (Nat.digits 10 x).length ≤ k := by
  by_cases h0 : x = 0
  · subst h0; simp
  · by_contra hgt
    push_neg at hgt
    have h1 := Nat.base_pow_length_digits_le 10 x (by norm_num) h0
    have h2 : 10 ^ (k + 1) ≤ 10 ^ (Nat.digits 10 x).length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega

private lemma digits_length_eq_of_bounds {x k : ℕ} (hlo : 10 ^ k ≤ x) (hhi : x < 10 ^ (k + 1)) :
    (Nat.digits 10 x).length = k + 1 := by
  have hx0 : x ≠ 0 := by
    have : 0 < 10 ^ k := by positivity
    omega
  have hle : (Nat.digits 10 x).length ≤ k + 1 := digits_length_le_of_lt hhi
  have hge : k + 1 ≤ (Nat.digits 10 x).length := by
    by_contra hlt
    push_neg at hlt
    have hlt' : x < 10 ^ (Nat.digits 10 x).length := Nat.lt_base_pow_length_digits (by norm_num)
    have hpow : 10 ^ (Nat.digits 10 x).length ≤ 10 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

private lemma digits_all_lt_10 (n : ℕ) : ∀ d ∈ Nat.digits 10 n, d < 10 :=
  fun _ hd => Nat.digits_lt_base (by norm_num) hd

private lemma half_step_le (n : ℕ) (L M H : List ℕ)
    (hdig : Nat.digits 10 n = L ++ M ++ H) (hM : M ≠ []) (hlast : M.getLast? ≠ some 0)
    (heven : Even (Nat.ofDigits 10 M)) :
    Nat.ofDigits 10 (L ++ Nat.digits 10 (Nat.ofDigits 10 M / 2) ++ H) ≤ n := by
  have hn_eq : n = Nat.ofDigits 10 (L ++ M ++ H) := by
    rw [← hdig, Nat.ofDigits_digits]
  have h10 : ∀ d ∈ L ++ M ++ H, d < 10 := by
    rw [← hdig]; exact digits_all_lt_10 n
  have h10M : ∀ d ∈ M, d < 10 := fun d hd => h10 d (by simp [hd])
  have hx_lt : Nat.ofDigits 10 M < 10 ^ M.length := ofDigits_lt_pow M h10M
  have ht_lt : Nat.ofDigits 10 M / 2 < 10 ^ M.length := by omega
  have hlen_t : (Nat.digits 10 (Nat.ofDigits 10 M / 2)).length ≤ M.length := digits_length_le_of_lt ht_lt
  rw [hn_eq]
  simp only [ofDigits_append_eq, List.length_append, Nat.ofDigits_digits]
  have hpow_le : 10 ^ (L.length + (Nat.digits 10 (Nat.ofDigits 10 M / 2)).length) ≤
      10 ^ (L.length + M.length) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul_le : 10 ^ (L.length + (Nat.digits 10 (Nat.ofDigits 10 M / 2)).length) *
      Nat.ofDigits 10 H ≤ 10 ^ (L.length + M.length) * Nat.ofDigits 10 H :=
    Nat.mul_le_mul_right _ hpow_le
  have hx_le : Nat.ofDigits 10 M / 2 ≤ Nat.ofDigits 10 M := Nat.div_le_self _ 2
  have hmid : 10 ^ L.length * (Nat.ofDigits 10 M / 2) ≤ 10 ^ L.length * Nat.ofDigits 10 M :=
    Nat.mul_le_mul_left _ hx_le
  omega

private lemma step_bddAbove (n : ℕ) : BddAbove (step n) := by
  refine ⟨10 ^ ((Nat.digits 10 n).length + 2), ?_⟩
  intro m hm
  rcases hm with hmn | ⟨L, M, H, hdig, hM, _, t, ht, rfl⟩
  · rw [hmn]
    have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
    have h2 : 10 ^ (Nat.digits 10 n).length ≤ 10 ^ ((Nat.digits 10 n).length + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h10 : ∀ d ∈ L ++ M ++ H, d < 10 := by
      rw [← hdig]; exact digits_all_lt_10 n
    have h10L : ∀ d ∈ L, d < 10 := fun d hd => h10 d (by simp [hd])
    have h10M : ∀ d ∈ M, d < 10 := fun d hd => h10 d (by simp [hd])
    have h10H : ∀ d ∈ H, d < 10 := fun d hd => h10 d (by simp [hd])
    have hx_lt : Nat.ofDigits 10 M < 10 ^ M.length := ofDigits_lt_pow M h10M
    have ht_lt : t < 10 ^ (M.length + 1) := by
      rcases ht with rfl | ⟨_, rfl⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega
    have hlen_t : (Nat.digits 10 t).length ≤ M.length + 1 := digits_length_le_of_lt ht_lt
    have h10all : ∀ d ∈ L ++ Nat.digits 10 t ++ H, d < 10 := by
      intro d hd
      simp only [List.mem_append] at hd
      rcases hd with (hd | hd) | hd
      · exact h10L d hd
      · exact digits_all_lt_10 t d hd
      · exact h10H d hd
    have hm_lt := ofDigits_lt_pow (L ++ Nat.digits 10 t ++ H) h10all
    have hlen_n : (Nat.digits 10 n).length = L.length + M.length + H.length := by
      rw [hdig, List.length_append, List.length_append]
    have hlen_m : (L ++ Nat.digits 10 t ++ H).length ≤ (Nat.digits 10 n).length + 2 := by
      simp only [List.length_append]
      omega
    have hpow : 10 ^ (L ++ Nat.digits 10 t ++ H).length ≤ 10 ^ ((Nat.digits 10 n).length + 2) :=
      Nat.pow_le_pow_right (by norm_num) hlen_m
    omega

private lemma part1 (n : ℕ) (hn : 0 < n) (hlt5 : ∀ d ∈ Nat.digits 10 n, d < 5) :
    a n = 2 * n := by
  have hmem : 2 * n ∈ step n := by
    right
    refine ⟨[], Nat.digits 10 n, [], by simp, ?_, ?_, 2 * n,
      Or.inl (by simp [Nat.ofDigits_digits]), by simp [Nat.ofDigits_digits]⟩
    · exact Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    · intro hlast
      have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      rw [List.getLast?_eq_some_getLast hne] at hlast
      injection hlast with h0
      exact Nat.getLast_digit_ne_zero 10 (by omega) h0
  apply le_antisymm
  · apply csSup_le ⟨2 * n, hmem⟩
    intro m hm
    rcases hm with hmn | ⟨L, M, H, hdig, hM, hlast, t, ht, rfl⟩
    · omega
    · rcases ht with rfl | ⟨heven, rfl⟩
      · have h5M : ∀ d ∈ M, d < 5 := fun d hd => hlt5 d (by rw [hdig]; simp [hd])
        have h2x_lt : 2 * Nat.ofDigits 10 M < 10 ^ M.length := ofDigits_lt_half_pow M h5M
        have hlen_t : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length :=
          digits_length_le_of_lt h2x_lt
        have hn_eq : n = Nat.ofDigits 10 (L ++ M ++ H) := by
          rw [← hdig, Nat.ofDigits_digits]
        rw [hn_eq]
        simp only [ofDigits_append_eq, List.length_append, Nat.ofDigits_digits]
        have hpow : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) ≤
            10 ^ (L.length + M.length) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hH : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) *
            Nat.ofDigits 10 H ≤ 10 ^ (L.length + M.length) * Nat.ofDigits 10 H :=
          Nat.mul_le_mul_right _ hpow
        have hmid : 10 ^ L.length * (2 * Nat.ofDigits 10 M) =
            2 * (10 ^ L.length * Nat.ofDigits 10 M) := by ring
        omega
      · have hle := half_step_le n L M H hdig hM hlast heven
        omega
  · exact le_csSup (step_bddAbove n) hmem

private lemma split_list_at_index {α : Type*} (L₁ L₂ : List α) (d : α) (A B : List α)
    (heq : L₁ ++ d :: L₂ = A ++ B) (hgt : L₁.length < A.length) :
    ∃ C : List α, A = L₁ ++ d :: C ∧ L₂ = C ++ B := by
  rcases List.append_eq_append_iff.mp heq with ⟨C', hA, hB⟩ | ⟨C', hL₁, _⟩
  · cases C' with
    | nil =>
      have := congrArg List.length hA
      simp at this; omega
    | cons d' C =>
      simp only [List.cons_append, List.cons.injEq] at hB
      rcases hB with ⟨rfl, rfl⟩
      exact ⟨C, hA, rfl⟩
  · have := congrArg List.length hL₁
    simp at this; omega

private lemma split_list_prefix {α : Type*} (L₁ L₂ : List α) (d : α) (A B : List α)
    (heq : L₁ ++ d :: L₂ = A ++ B) (hle : A.length ≤ L₁.length) :
    ∃ C : List α, L₁ = A ++ C ∧ B = C ++ d :: L₂ := by
  rcases List.append_eq_append_iff.mp heq with ⟨C', hA, hB⟩ | ⟨C', hL₁, hB⟩
  · have hlen := congrArg List.length hA
    simp only [List.length_append] at hlen
    have hC0 : C' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hC0
    simp only [List.append_nil, List.nil_append] at hA hB
    exact ⟨[], by simp [hA], hB.symm⟩
  · exact ⟨C', hL₁, hB⟩

private lemma part2 (n : ℕ) (hn : 0 < n) (L₀ H₀ : List ℕ) (d₀ : ℕ)
    (hdig₀ : Nat.digits 10 n = L₀ ++ d₀ :: H₀)
    (hL₀ : ∀ x ∈ L₀, x < 5) (hd₀ : 5 ≤ d₀) :
    a n = Nat.ofDigits 10 (Nat.digits 10 (2 * Nat.ofDigits 10 (L₀ ++ [d₀])) ++ H₀) := by
  set M₀ := L₀ ++ [d₀]
  set x₀ := Nat.ofDigits 10 M₀
  set S := Nat.ofDigits 10 (Nat.digits 10 (2 * x₀) ++ H₀)
  have h10_all : ∀ x ∈ L₀ ++ d₀ :: H₀, x < 10 := by
    rw [← hdig₀]; exact digits_all_lt_10 n
  have h10_M₀ : ∀ x ∈ M₀, x < 10 := by
    intro x hx
    simp only [M₀, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h10_all x (by simp [hx])
    · rw [hx]; exact h10_all d₀ (by simp)
  have hM₀_ne : M₀ ≠ [] := by simp [M₀]
  have hM₀_last : M₀.getLast hM₀_ne = d₀ := by simp [M₀]
  have hx₀_ge : 5 * 10 ^ L₀.length ≤ x₀ := by
    have h := ofDigits_ge_last_mul_pow M₀ hM₀_ne
    rw [hM₀_last] at h
    have hlenM : M₀.length - 1 = L₀.length := by simp [M₀]
    rw [hlenM] at h
    have h2 : 5 * 10 ^ L₀.length ≤ d₀ * 10 ^ L₀.length := Nat.mul_le_mul_right _ hd₀
    exact le_trans h2 h
  have hx₀_lt : x₀ < 10 ^ (L₀.length + 1) := by
    have h := ofDigits_lt_pow M₀ h10_M₀
    simpa [M₀] using h
  have hlen_2x₀ : (Nat.digits 10 (2 * x₀)).length = L₀.length + 2 := by
    apply digits_length_eq_of_bounds
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
  have hS_eq : S = 2 * x₀ + 10 ^ (L₀.length + 2) * Nat.ofDigits 10 H₀ := by
    simp only [S, ofDigits_append_eq, Nat.ofDigits_digits, hlen_2x₀]
  have hmem : S ∈ step n := by
    right
    refine ⟨[], M₀, H₀, ?_, hM₀_ne, ?_, 2 * x₀, Or.inl rfl, by simp [S]⟩
    · simp [hdig₀, M₀]
    · rw [List.getLast?_eq_some_getLast hM₀_ne, hM₀_last]
      intro h
      injection h with h0
      omega
  have hS_ge_pow : 10 ^ (Nat.digits 10 n).length ≤ S := by
    have hlen_n : (Nat.digits 10 n).length = L₀.length + 1 + H₀.length := by
      rw [hdig₀]; simp; omega
    by_cases hH₀ : H₀ = []
    · subst hH₀
      rw [hS_eq, hlen_n]
      simp only [List.length_nil, Nat.add_zero, Nat.ofDigits_nil, mul_zero, Nat.add_zero]
      rw [pow_succ]; omega
    · have hH₀_last_ne : H₀.getLast hH₀ ≠ 0 := by
        have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
        have hlast_eq : (Nat.digits 10 n).getLast hne = H₀.getLast hH₀ := by
          have : L₀ ++ d₀ :: H₀ = (L₀ ++ [d₀]) ++ H₀ := by simp
          simp only [hdig₀]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact List.getLast_cons hH₀
        rw [← hlast_eq]
        exact Nat.getLast_digit_ne_zero 10 (by omega)
      have hH₀_ge : 10 ^ (H₀.length - 1) ≤ Nat.ofDigits 10 H₀ := by
        have h := ofDigits_ge_last_mul_pow H₀ hH₀
        have h1 : 1 ≤ H₀.getLast hH₀ := by omega
        have h2 : 1 * 10 ^ (H₀.length - 1) ≤ H₀.getLast hH₀ * 10 ^ (H₀.length - 1) :=
          Nat.mul_le_mul_right _ h1
        omega
      rw [hS_eq, hlen_n]
      have hHlen : 1 ≤ H₀.length := List.length_pos_iff.mpr hH₀
      have hpow_eq : 10 ^ (L₀.length + 2) * 10 ^ (H₀.length - 1) =
          10 ^ (L₀.length + 1 + H₀.length) := by
        rw [← pow_add]
        congr 1
        omega
      have hmul : 10 ^ (L₀.length + 2) * 10 ^ (H₀.length - 1) ≤
          10 ^ (L₀.length + 2) * Nat.ofDigits 10 H₀ :=
        Nat.mul_le_mul_left _ hH₀_ge
      omega
  apply le_antisymm
  · apply csSup_le ⟨S, hmem⟩
    intro m hm
    rcases hm with hmn | ⟨L, M, H, hdig, hM, hlast, t, ht, rfl⟩
    · rw [hmn]
      have hn_lt : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
      omega
    · rcases ht with rfl | ⟨heven, rfl⟩
      · have h10 : ∀ d ∈ L ++ M ++ H, d < 10 := by
          rw [← hdig]; exact digits_all_lt_10 n
        have h10L : ∀ d ∈ L, d < 10 := fun d hd => h10 d (by simp [hd])
        have h10M : ∀ d ∈ M, d < 10 := fun d hd => h10 d (by simp [hd])
        have h10H : ∀ d ∈ H, d < 10 := fun d hd => h10 d (by simp [hd])
        set dM := M.getLast hM
        by_cases hdM5 : dM < 5
        · -- No overflow: 2 * ofDigits M < 10 ^ M.length
          have hx_lt : Nat.ofDigits 10 M < (dM + 1) * 10 ^ (M.length - 1) :=
            ofDigits_lt_of_last M hM h10M
          have hMpos : 1 ≤ M.length := List.length_pos_iff.mpr hM
          have hpowM : 10 ^ M.length = 10 * 10 ^ (M.length - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hMpos, pow_succ']
          have h2x_lt : 2 * Nat.ofDigits 10 M < 10 ^ M.length := by
            have h1 : 2 * ((dM + 1) * 10 ^ (M.length - 1)) ≤ 10 * 10 ^ (M.length - 1) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ (by omega)
            omega
          have hlen_t : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length :=
            digits_length_le_of_lt h2x_lt
          have h10m : ∀ d ∈ L ++ Nat.digits 10 (2 * Nat.ofDigits 10 M) ++ H, d < 10 := by
            intro d hd
            simp only [List.mem_append] at hd
            rcases hd with (hd | hd) | hd
            · exact h10L d hd
            · exact digits_all_lt_10 _ d hd
            · exact h10H d hd
          have hm_lt := ofDigits_lt_pow (L ++ Nat.digits 10 (2 * Nat.ofDigits 10 M) ++ H) h10m
          have hlen_n : (Nat.digits 10 n).length = L.length + M.length + H.length := by
            rw [hdig, List.length_append, List.length_append]
          have hpow_le : 10 ^ (L ++ Nat.digits 10 (2 * Nat.ofDigits 10 M) ++ H).length ≤
              10 ^ (Nat.digits 10 n).length := by
            apply Nat.pow_le_pow_right (by norm_num)
            simp only [List.length_append]
            omega
          omega
        · -- Overflow: dM >= 5!
          push_neg at hdM5
          have hMpos : 1 ≤ M.length := List.length_pos_iff.mpr hM
          have hEq : L₀ ++ d₀ :: H₀ = (L ++ M) ++ H := by
            rw [← hdig₀, hdig]
          have hdM_mem : dM ∈ L ++ M := by
            simp only [List.mem_append]
            right
            exact List.getLast_mem hM
          have hp_ge : L₀.length < (L ++ M).length := by
            by_contra hle
            push_neg at hle
            rcases split_list_prefix L₀ H₀ d₀ (L ++ M) H hEq hle with ⟨C, hL₀_eq, _⟩
            have : dM ∈ L₀ := by rw [hL₀_eq, List.mem_append]; exact Or.inl hdM_mem
            have := hL₀ dM this
            omega
          by_cases hpeq : (L ++ M).length = L₀.length + 1
          · -- Same leading position: H = H₀ and L ++ M = L₀ ++ [d₀] = M₀!
            have hLM_eq : L ++ M = M₀ := by
              have h1 := congrArg (List.take (L₀.length + 1)) hEq
              have hL_take : (L₀ ++ d₀ :: H₀).take (L₀.length + 1) = M₀ := by
                have : L₀ ++ d₀ :: H₀ = M₀ ++ H₀ := by simp [M₀]
                rw [this]
                have hlenM₀ : M₀.length = L₀.length + 1 := by simp [M₀]
                rw [← hlenM₀, List.take_left]
              have hR_take : ((L ++ M) ++ H).take (L₀.length + 1) = L ++ M := by
                rw [← hpeq, List.take_left]
              rw [hL_take, hR_take] at h1
              exact h1.symm
            have hH_eq : H = H₀ := by
              have h1 := congrArg (List.drop (L₀.length + 1)) hEq
              have hL_drop : (L₀ ++ d₀ :: H₀).drop (L₀.length + 1) = H₀ := by
                have : L₀ ++ d₀ :: H₀ = M₀ ++ H₀ := by simp [M₀]
                rw [this]
                have hlenM₀ : M₀.length = L₀.length + 1 := by simp [M₀]
                rw [← hlenM₀, List.drop_left]
              have hR_drop : ((L ++ M) ++ H).drop (L₀.length + 1) = H := by
                rw [← hpeq, List.drop_left]
              rw [hL_drop, hR_drop] at h1
              exact h1.symm
            have hx_lt : Nat.ofDigits 10 M < 10 ^ M.length := ofDigits_lt_pow M h10M
            have hlen_t : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length + 1 := by
              apply digits_length_le_of_lt
              rw [pow_succ]; omega
            have hx₀_split : x₀ = Nat.ofDigits 10 L + 10 ^ L.length * Nat.ofDigits 10 M := by
              rw [show x₀ = Nat.ofDigits 10 (L ++ M) by rw [hLM_eq]]
              exact ofDigits_append_eq L M
            rw [hS_eq, hx₀_split, hH_eq]
            simp only [ofDigits_append_eq, List.length_append, Nat.ofDigits_digits]
            have hpow_le : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) ≤
                10 ^ (L₀.length + 2) := by
              apply Nat.pow_le_pow_right (by norm_num)
              simp only [List.length_append] at hpeq
              omega
            have hH_le : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) *
                Nat.ofDigits 10 H₀ ≤ 10 ^ (L₀.length + 2) * Nat.ofDigits 10 H₀ :=
              Nat.mul_le_mul_right _ hpow_le
            have hmid : 10 ^ L.length * (2 * Nat.ofDigits 10 M) =
                2 * (10 ^ L.length * Nat.ofDigits 10 M) := by ring
            omega
          · -- Strictly left of d₀: (L ++ M).length ≥ L₀.length + 2!
            have hp_gt : L₀.length + 1 < (L ++ M).length := by omega
            rcases split_list_at_index L₀ H₀ d₀ (L ++ M) H hEq hp_ge with ⟨C, hLM_eq, hH₀_eq⟩
            have hC_ne : C ≠ [] := by
              intro hC0
              subst hC0
              have := congrArg List.length hLM_eq
              simp only [List.length_append, List.length_cons, List.length_nil] at this hp_gt
              omega
            have hC_last : C.getLast hC_ne = dM := by
              have hLM_ne : L ++ M ≠ [] := by simp [hM]
              have h1 : (L ++ M).getLast hLM_ne = dM := List.getLast_append_of_ne_nil hLM_ne hM
              have h2 : (L₀ ++ d₀ :: C).getLast (by simp) = C.getLast hC_ne := by
                rw [List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil _ _)]
                exact List.getLast_cons hC_ne
              rw [← h1, ← h2]
              congr 1
              exact hLM_eq.symm
            have hC_ge : 5 * 10 ^ (C.length - 1) ≤ Nat.ofDigits 10 C := by
              have h := ofDigits_ge_last_mul_pow C hC_ne
              rw [hC_last] at h
              have : 5 * 10 ^ (C.length - 1) ≤ dM * 10 ^ (C.length - 1) :=
                Nat.mul_le_mul_right _ hdM5
              omega
            have hx_lt : Nat.ofDigits 10 M < 10 ^ M.length := ofDigits_lt_pow M h10M
            have hL_lt : Nat.ofDigits 10 L < 10 ^ L.length := ofDigits_lt_pow L h10L
            have hlen_t : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length + 1 := by
              apply digits_length_le_of_lt
              rw [pow_succ]; omega
            have hlen_rel : L.length + M.length = L₀.length + 1 + C.length := by
              have := congrArg List.length hLM_eq
              simp only [List.length_append, List.length_cons] at this
              omega
            have hCpos : 1 ≤ C.length := List.length_pos_iff.mpr hC_ne
            rw [hS_eq, hH₀_eq, ofDigits_append_eq C H]
            simp only [ofDigits_append_eq, List.length_append, Nat.ofDigits_digits]
            have hpow_H_le : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) ≤
                10 ^ (L₀.length + 2) * 10 ^ C.length := by
              rw [← pow_add]
              apply Nat.pow_le_pow_right (by norm_num)
              omega
            have hH_le : 10 ^ (L.length + (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length) *
                Nat.ofDigits 10 H ≤
                10 ^ (L₀.length + 2) * (10 ^ C.length * Nat.ofDigits 10 H) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ hpow_H_le
            have hpow_mid : 10 ^ (L.length + M.length) =
                10 ^ (L₀.length + 2) * 10 ^ (C.length - 1) := by
              rw [← pow_add]
              congr 1
              omega
            have hLHS_lt : Nat.ofDigits 10 L + 10 ^ L.length * (2 * Nat.ofDigits 10 M) ≤
                2 * 10 ^ (L.length + M.length) := by
              have h1 : 2 * Nat.ofDigits 10 M + 2 ≤ 2 * 10 ^ M.length := by omega
              have h2 : 10 ^ L.length * (2 * Nat.ofDigits 10 M + 2) ≤
                  10 ^ L.length * (2 * 10 ^ M.length) := Nat.mul_le_mul_left _ h1
              have h3 : 10 ^ L.length * 10 ^ M.length = 10 ^ (L.length + M.length) :=
                (pow_add 10 _ _).symm
              calc Nat.ofDigits 10 L + 10 ^ L.length * (2 * Nat.ofDigits 10 M)
                  ≤ 10 ^ L.length + 10 ^ L.length * (2 * Nat.ofDigits 10 M) := by omega
                _ ≤ 10 ^ L.length * (2 * Nat.ofDigits 10 M + 2) := by
                      rw [mul_add]; omega
                _ ≤ 10 ^ L.length * (2 * 10 ^ M.length) := h2
                _ = 2 * 10 ^ (L.length + M.length) := by rw [← h3]; ring
            have hRHS_ge : 5 * 10 ^ (L.length + M.length) ≤
                10 ^ (L₀.length + 2) * Nat.ofDigits 10 C := by
              rw [hpow_mid]
              calc 5 * (10 ^ (L₀.length + 2) * 10 ^ (C.length - 1))
                  = 10 ^ (L₀.length + 2) * (5 * 10 ^ (C.length - 1)) := by ring
                _ ≤ 10 ^ (L₀.length + 2) * Nat.ofDigits 10 C := Nat.mul_le_mul_left _ hC_ge
            have hdist : 10 ^ (L₀.length + 2) *
                (Nat.ofDigits 10 C + 10 ^ C.length * Nat.ofDigits 10 H) =
                10 ^ (L₀.length + 2) * Nat.ofDigits 10 C +
                  10 ^ (L₀.length + 2) * (10 ^ C.length * Nat.ofDigits 10 H) := by ring
            rw [hdist]
            omega
      · have hle := half_step_le n L M H hdig hM hlast heven
        have hn_lt : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
        omega
  · exact le_csSup (step_bddAbove n) hmem

private theorem proof_main : ∀ n : ℕ, 0 < n →
    ((∀ d ∈ Nat.digits 10 n, d < 5) → a n = 2 * n) ∧
    (∀ (L H : List ℕ) (d : ℕ), Nat.digits 10 n = L ++ d :: H → (∀ x ∈ L, x < 5) → 5 ≤ d →
      a n = Nat.ofDigits 10 (Nat.digits 10 (2 * Nat.ofDigits 10 (L ++ [d])) ++ H)) := by
  intro n hn
  exact ⟨part1 n hn, fun L H d hdig hL hd => part2 n hn L H d hdig hL hd⟩

end OMA.P_oeis_a323288

theorem OMA.solution : type_of% @OMA.S_oeis_a323288.main :=
  OMA.P_oeis_a323288.proof_main
