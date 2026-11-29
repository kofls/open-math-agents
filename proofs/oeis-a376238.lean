import OMAStatements.S_oeis_a376238

namespace OMA.P_oeis_a376238

open OMA.S_oeis_a376238

/-! ### Basic arithmetic helpers -/

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [tri]
    omega

private lemma skip_strictMono (j : ℕ) {a b : ℕ} (h : a < b) : skip j a < skip j b := by
  unfold skip
  split_ifs <;> omega

private lemma self_le_skip (j x : ℕ) : x ≤ skip j x := by
  unfold skip
  split_ifs <;> omega

private lemma skip_eq_succ {j x : ℕ} (h : j ≤ x) : skip j x = x + 1 := by
  unfold skip
  rw [if_neg (by omega)]

private lemma kept_strictMono (r : ℕ) {a b : ℕ} (h : a < b) : kept r a < kept r b := by
  unfold kept
  have hdiv : a / r ≤ b / r := Nat.div_le_div_right (Nat.le_of_lt h)
  have htri : tri (a / r) ≤ tri (b / r) := tri_mono hdiv
  omega

private lemma kept_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) : kept r a ≤ kept r b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (kept_strictMono r hlt)

private lemma kept_zero (r : ℕ) : kept r 0 = 0 := by
  simp [kept, tri]

private lemma le_kept (r x : ℕ) : x ≤ kept r x := by
  simp only [kept]
  omega

private lemma pred_mul_add (c r : ℕ) (hc : 1 ≤ c) : (c - 1) * r + r = c * r := by
  cases c with
  | zero => omega
  | succ c' =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul]

private lemma mod_lt_of_succ_mod_ne_zero {m r : ℕ} (hr : 0 < r) (hnd : (m + 1) % r ≠ 0) :
    m % r + 1 < r := by
  have hlt := Nat.mod_lt m hr
  by_cases hge : r ≤ m % r + 1
  · exfalso
    have hmr : m % r = r - 1 := by omega
    have hdiv := Nat.div_add_mod m r
    have hmul : m + 1 = r * (m / r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact hnd (by rw [hmul, Nat.mul_mod_right])
  · omega

/-! ### Universal board invariants: monotonicity, bijection, and choice -/

private def BoardMono (b : Board) : Prop :=
  (∀ c s, s < c → b c s < b c (s + 1)) ∧ (∀ c, b c c < b (c + 1) (c + 1))

private lemma boardMono_col_strictMono {b : Board} (hm : BoardMono b) {c s₁ s₂ : ℕ}
    (hs : s₁ < s₂) (h2 : s₂ ≤ c) : b c s₁ < b c s₂ := by
  have hrec : ∀ d, s₁ + 1 + d ≤ c → b c s₁ < b c (s₁ + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      rw [Nat.add_zero]
      exact hm.1 c s₁ (by omega)
    | succ d ihd =>
      intro hd
      have h1 := ihd (by omega)
      have h2' := hm.1 c (s₁ + 1 + d) (by omega)
      exact Nat.lt_trans h1 h2'
  have h := hrec (s₂ - (s₁ + 1)) (by omega)
  rwa [show s₁ + 1 + (s₂ - (s₁ + 1)) = s₂ by omega] at h

private lemma boardMono_diag_strictMono {b : Board} (hm : BoardMono b) {c₁ c₂ : ℕ}
    (h : c₁ < c₂) : b c₁ c₁ < b c₂ c₂ := by
  induction h with
  | refl => exact hm.2 _
  | step _ ih => exact Nat.lt_trans ih (hm.2 _)

private lemma boardMono_diag_mono {b : Board} (hm : BoardMono b) {c₁ c₂ : ℕ}
    (h : c₁ ≤ c₂) : b c₁ c₁ ≤ b c₂ c₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (boardMono_diag_strictMono hm hlt)

private lemma boardMono_advance {b : Board} (hm : BoardMono b) (i : ℕ) :
    BoardMono (advance b i) := by
  constructor
  · intro c s hsc
    unfold advance oldCol oldSlot
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hs1 : s + 1 = c
    · rw [if_pos hs1, if_pos hs1]
      by_cases hci : c = i
      · subst hci
        rw [if_pos rfl, hs1, skip_eq_succ le_rfl]
        exact hm.2 c
      · rw [if_neg hci]
        have hstep := hm.1 c s hsc
        rw [hs1] at hstep
        exact Nat.lt_of_lt_of_le hstep (boardMono_diag_mono hm (self_le_skip i c))
    · rw [if_neg hs1, if_neg hs1]
      by_cases hci : c = i
      · subst hci
        rw [if_pos rfl, if_pos rfl]
        exact hm.1 c (s + 1) (by omega)
      · rw [if_neg hci, if_neg hci]
        exact hm.1 c s hsc
  · intro c
    unfold advance oldCol oldSlot
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
    exact boardMono_diag_strictMono hm (skip_strictMono i (Nat.lt_succ_self c))

private lemma boardMono_initial : BoardMono initial := by
  constructor
  · intro c s _
    simp only [initial]
    omega
  · intro c
    simp only [initial, tri]
    omega

private lemma board_mono (n : ℕ) : BoardMono (board n) := by
  induction n with
  | zero => exact boardMono_initial
  | succ n ih => exact boardMono_advance ih _

private def BoardBij (n : ℕ) (b : Board) : Prop :=
  (∀ c s, s ≤ c → n ≤ b c s) ∧
  (∀ c₁ s₁ c₂ s₂, s₁ ≤ c₁ → s₂ ≤ c₂ → b c₁ s₁ = b c₂ s₂ → c₁ = c₂ ∧ s₁ = s₂) ∧
  (∀ m, n ≤ m → ∃ c s, s ≤ c ∧ b c s = m)

private lemma boardBij_initial : BoardBij 0 initial := by
  refine ⟨fun _ _ _ => Nat.zero_le _, ?_, ?_⟩
  · intro c₁ s₁ c₂ s₂ h1 h2 heq
    simp only [initial] at heq
    have hc : c₁ = c₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : tri (c₁ + 1) ≤ tri c₂ := tri_mono hlt
        simp only [tri] at hle
        omega
      · have hle : tri (c₂ + 1) ≤ tri c₁ := tri_mono hgt
        simp only [tri] at hle
        omega
    subst hc
    exact ⟨rfl, by omega⟩
  · intro m _
    induction m with
    | zero => exact ⟨0, 0, le_rfl, rfl⟩
    | succ m ih =>
      rcases ih (Nat.zero_le m) with ⟨c, s, hsc, hm⟩
      simp only [initial] at hm
      by_cases hlt : s < c
      · exact ⟨c, s + 1, by omega, by simp only [initial]; omega⟩
      · have hse : s = c := by omega
        rw [hse] at hm
        exact ⟨c + 1, 0, Nat.zero_le _, by simp only [initial, tri]; omega⟩

private lemma oldPos_le (i c s : ℕ) (hsc : s ≤ c) : oldSlot i c s ≤ oldCol i c s := by
  unfold oldCol oldSlot
  split_ifs <;> omega

private lemma oldPos_ne_bottom (i c s : ℕ) (_hsc : s ≤ c) :
    ¬ (oldCol i c s = i ∧ oldSlot i c s = 0) := by
  unfold oldCol oldSlot
  by_cases hs : s = c
  · rw [if_pos hs, if_pos hs]
    unfold skip
    split_ifs <;> omega
  · rw [if_neg hs, if_neg hs]
    by_cases hci : c = i
    · rw [if_pos hci]; omega
    · rw [if_neg hci]; omega

private lemma oldPos_inj (i c₁ s₁ c₂ s₂ : ℕ) (h1 : s₁ ≤ c₁) (h2 : s₂ ≤ c₂)
    (hc : oldCol i c₁ s₁ = oldCol i c₂ s₂) (hs : oldSlot i c₁ s₁ = oldSlot i c₂ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  unfold oldCol at hc
  unfold oldSlot at hs
  by_cases h1e : s₁ = c₁ <;> by_cases h2e : s₂ = c₂
  · rw [if_pos h1e, if_pos h2e] at hc hs
    unfold skip at hc
    split_ifs at hc <;> omega
  · rw [if_pos h1e, if_neg h2e] at hc hs
    unfold skip at hc hs
    by_cases hc2 : c₂ = i
    · rw [if_pos hc2] at hs
      split_ifs at hc hs <;> omega
    · rw [if_neg hc2] at hs
      split_ifs at hc hs <;> omega
  · rw [if_neg h1e, if_pos h2e] at hc hs
    unfold skip at hc hs
    by_cases hc1 : c₁ = i
    · rw [if_pos hc1] at hs
      split_ifs at hc hs <;> omega
    · rw [if_neg hc1] at hs
      split_ifs at hc hs <;> omega
  · rw [if_neg h1e, if_neg h2e] at hc hs
    subst hc
    by_cases hc1 : c₁ = i
    · rw [if_pos hc1, if_pos hc1] at hs; exact ⟨rfl, by omega⟩
    · rw [if_neg hc1, if_neg hc1] at hs; exact ⟨rfl, hs⟩

private lemma oldPos_surj (i c' s' : ℕ) (hle : s' ≤ c') (hne : ¬ (c' = i ∧ s' = 0)) :
    ∃ c s, s ≤ c ∧ oldCol i c s = c' ∧ oldSlot i c s = s' := by
  by_cases hdiag : s' = c'
  · rw [hdiag] at hne ⊢
    by_cases hlt : c' < i
    · refine ⟨c', c', le_rfl, ?_, ?_⟩ <;> simp [oldCol, oldSlot, skip, hlt]
    · by_cases heq : c' = i
      · have hpos : 0 < c' := by omega
        refine ⟨c', c' - 1, by omega, ?_, ?_⟩
        · unfold oldCol; rw [if_neg (by omega)]
        · unfold oldSlot; rw [if_neg (by omega), if_pos heq]; omega
      · refine ⟨c' - 1, c' - 1, le_rfl, ?_, ?_⟩
        · unfold oldCol skip; simp [show ¬ c' - 1 < i by omega]; omega
        · unfold oldSlot skip; simp [show ¬ c' - 1 < i by omega]; omega
  · by_cases hci : c' = i
    · have hpos : 0 < s' := by omega
      refine ⟨c', s' - 1, by omega, ?_, ?_⟩
      · unfold oldCol; rw [if_neg (by omega)]
      · unfold oldSlot; rw [if_neg (by omega), if_pos hci]; omega
    · refine ⟨c', s', hle, ?_, ?_⟩
      · unfold oldCol; rw [if_neg hdiag]
      · unfold oldSlot; rw [if_neg hdiag, if_neg hci]

private lemma board_bij_and_choose (n : ℕ) :
    BoardBij n (board n) ∧ board n (game n) 0 = n := by
  induction n with
  | zero =>
    refine ⟨boardBij_initial, ?_⟩
    have hex : ∃ i, board 0 i 0 = 0 := ⟨0, rfl⟩
    unfold game choose
    rw [dif_pos hex]
    exact Nat.find_spec hex
  | succ n ih =>
    rcases ih with ⟨⟨hge, hinj, hsurj⟩, hgame⟩
    have hbij_succ : BoardBij (n + 1) (board (n + 1)) := by
      change BoardBij (n + 1) (advance (board n) (game n))
      refine ⟨?_, ?_, ?_⟩
      · intro c s hsc
        change n + 1 ≤ board n (oldCol (game n) c s) (oldSlot (game n) c s)
        have hle := hge _ _ (oldPos_le (game n) c s hsc)
        have hne : board n (oldCol (game n) c s) (oldSlot (game n) c s) ≠ n := by
          intro heq
          have hpair := hinj _ _ (game n) 0 (oldPos_le (game n) c s hsc) (Nat.zero_le _)
            (heq.trans hgame.symm)
          exact oldPos_ne_bottom (game n) c s hsc hpair
        omega
      · intro c₁ s₁ c₂ s₂ h1 h2 heq
        change board n (oldCol (game n) c₁ s₁) (oldSlot (game n) c₁ s₁) =
          board n (oldCol (game n) c₂ s₂) (oldSlot (game n) c₂ s₂) at heq
        have hpair := hinj _ _ _ _ (oldPos_le (game n) c₁ s₁ h1) (oldPos_le (game n) c₂ s₂ h2) heq
        exact oldPos_inj (game n) c₁ s₁ c₂ s₂ h1 h2 hpair.1 hpair.2
      · intro m hm
        obtain ⟨c', s', hle, heq⟩ := hsurj m (by omega)
        have hne : ¬ (c' = game n ∧ s' = 0) := by
          rintro ⟨rfl, rfl⟩
          omega
        obtain ⟨c, s, hsc, hoc, hos⟩ := oldPos_surj (game n) c' s' hle hne
        exact ⟨c, s, hsc, by change board n (oldCol (game n) c s) (oldSlot (game n) c s) = m; rw [hoc, hos, heq]⟩
    refine ⟨hbij_succ, ?_⟩
    obtain ⟨c, s, hsc, hcs⟩ := hbij_succ.2.2 (n + 1) le_rfl
    have hs0 : s = 0 := by
      by_contra hsne
      have hlt := boardMono_col_strictMono (board_mono (n + 1)) (Nat.pos_of_ne_zero hsne) hsc
      have hge0 := hbij_succ.1 c 0 (Nat.zero_le c)
      omega
    subst hs0
    have hex : ∃ i, board (n + 1) i 0 = n + 1 := ⟨c, hcs⟩
    unfold game choose
    rw [dif_pos hex]
    exact Nat.find_spec hex

private lemma game_eq_of_board_zero {n c : ℕ} (h : board n c 0 = n) : game n = c := by
  have hbij := (board_bij_and_choose n).1
  have hg := (board_bij_and_choose n).2
  exact (hbij.2.1 (game n) 0 c 0 (Nat.zero_le _) (Nat.zero_le _) (hg.trans h.symm)).1

private lemma board_zero_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (c : ℕ) :
    board n₁ c 0 ≤ board n₂ c 0 := by
  induction h with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i k
    refine Nat.le_trans ih ?_
    change board k c 0 ≤ advance (board k) (game k) c 0
    unfold advance oldCol oldSlot
    by_cases hc : 0 = c
    · subst hc
      rw [if_pos rfl, if_pos rfl]
      exact boardMono_diag_mono (board_mono k) (self_le_skip (game k) 0)
    · rw [if_neg hc, if_neg hc]
      by_cases hci : c = game k
      · rw [if_pos hci]
        exact Nat.le_of_lt ((board_mono k).1 c 0 (by omega))
      · rw [if_neg hci]

private lemma game_ne_of_lt_board_zero {n c : ℕ} (h : n < board n c 0) : game n ≠ c := by
  intro heq
  have hg := (board_bij_and_choose n).2
  rw [heq] at hg
  omega

private lemma board_col_eq_of_ne {n c s : ℕ} (hsc : s < c) (hne : game n ≠ c) :
    board (n + 1) c s = board n c s := by
  change advance (board n) (game n) c s = board n c s
  unfold advance oldCol oldSlot
  rw [if_neg (by omega), if_neg (by omega), if_neg (Ne.symm hne)]

private lemma board_col_eq_interval {n₁ n₂ c s : ℕ} (hle : n₁ ≤ n₂) (hsc : s < c)
    (hne : ∀ t, n₁ ≤ t → t < n₂ → game t ≠ c) :
    board n₂ c s = board n₁ c s := by
  induction hle with
  | refl => rfl
  | step hle' ih =>
    rename_i k
    rw [board_col_eq_of_ne hsc (hne k hle' (Nat.lt_succ_self k))]
    exact ih (fun t ht1 ht2 => hne t ht1 (Nat.lt_succ_of_lt ht2))

private lemma board_col_shift_of_eq {n c s : ℕ} (hsc : s < c) (heq : game n = c) :
    board (n + 1) c s = board n c (s + 1) := by
  change advance (board n) (game n) c s = board n c (s + 1)
  unfold advance oldCol oldSlot
  rw [if_neg (by omega), if_neg (by omega), if_pos heq.symm]

/-! ### Layer index maps and skip compositions -/

private def L : ℕ → ℕ → ℕ
  | 0, m => m
  | r + 1, m => L r (kept (r + 1) m)

private lemma layers_eq_L (w : Word) (r m : ℕ) : layers w r m = w (L r m) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    simp only [layers, erase, L]
    exact ih (kept (r + 1) m)

private lemma L_strictMono (r : ℕ) {a b : ℕ} (h : a < b) : L r a < L r b := by
  induction r generalizing a b with
  | zero => exact h
  | succ r ih => exact ih (kept_strictMono (r + 1) h)

private lemma L_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) : L r a ≤ L r b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (L_strictMono r hlt)

private def start (r c : ℕ) : ℕ := c * r + tri (c - 1)

private lemma start_succ (r c : ℕ) : start (r + 1) c = start r c + c := by
  simp only [start, Nat.mul_add, Nat.mul_one]
  omega

private lemma kept_mul (r c : ℕ) (hr : 1 ≤ r) : kept r (c * r) = c * r + tri c := by
  unfold kept
  rw [Nat.mul_div_cancel c (by omega)]

private lemma start_add_eq_kept_mul (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    start r c + c = kept r (c * r) := by
  rw [kept_mul r c hr]
  unfold start
  have htri : tri c = tri (c - 1) + c := by
    cases c with
    | zero => omega
    | succ c' => simp only [tri, Nat.add_sub_cancel]; omega
  omega

private lemma kept_pred_mul (r c u : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) (hu : u < r) :
    kept r ((c - 1) * r + u) = start r c - r + u := by
  unfold kept start
  have hdiv : ((c - 1) * r + u) / r = c - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]
  rw [hdiv]
  have hpm := pred_mul_add c r hc
  omega

private lemma kept_step_not_dvd (r m : ℕ) (hr : 1 ≤ r) (hnd : (m + 1) % r ≠ 0) :
    kept r (m + 1) = kept r m + 1 := by
  unfold kept
  have hmod := mod_lt_of_succ_mod_ne_zero (by omega : 0 < r) hnd
  have hdiv : (m + 1) / r = m / r := by
    have h1 := Nat.div_add_mod m r
    have heq : m + 1 = r * (m / r) + (m % r + 1) := by omega
    rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [hdiv]
  omega

private lemma kept_step_dvd (r q : ℕ) (hr : 1 ≤ r) :
    kept r ((q + 1) * r) = kept r ((q + 1) * r - 1) + 1 + (q + 1) := by
  rw [kept_mul r (q + 1) hr]
  have hmul : (q + 1) * r = q * r + r := Nat.succ_mul q r
  have hpred : (q + 1) * r - 1 = q * r + (r - 1) := by omega
  rw [hpred]
  have hk := kept_pred_mul r (q + 1) (r - 1) hr (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hk
  rw [hk]
  unfold start
  simp only [Nat.add_sub_cancel, tri]
  omega

private def sigma (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => sigma g n (skip (g n) c)

private lemma sigma_diag (n c : ℕ) : board n c c = L 1 (sigma game n c) := by
  induction n generalizing c with
  | zero =>
    change initial c c = L 0 (kept 1 c)
    unfold initial L kept
    rw [Nat.div_one]
    omega
  | succ n ih =>
    change advance (board n) (game n) c c = L 1 (sigma game n (skip (game n) c))
    unfold advance oldCol oldSlot
    rw [if_pos rfl, if_pos rfl]
    exact ih (skip (game n) c)

private lemma sigma_add_eq (g : ℕ → ℕ) (n c : ℕ) (h : ∀ t < n, g t ≤ c) :
    sigma g n c = n + c := by
  induction n generalizing c with
  | zero => simp [sigma]
  | succ n ih =>
    rw [sigma, skip_eq_succ (h n (Nat.lt_succ_self n))]
    rw [ih (c + 1) (fun t ht => Nat.le_trans (h t (Nat.lt_succ_of_lt ht)) (Nat.le_succ c))]
    omega

private lemma sigma_const_steps (g : ℕ → ℕ) (n k d c : ℕ)
    (hconst : ∀ j < k, g (n + j) = d) :
    sigma g (n + k) c = sigma g n (if c < d then c else c + k) := by
  induction k generalizing c with
  | zero =>
    rw [Nat.add_zero]
    split_ifs <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, sigma, hconst k (Nat.lt_succ_self k)]
    rw [ih (skip d c) (fun j hj => hconst j (Nat.lt_succ_of_lt hj))]
    congr 1
    unfold skip
    split_ifs <;> omega

/-! ### Inductive layer theorem -/

private def Runs (r : ℕ) : Prop :=
  ∀ c j, 1 ≤ c → j < c → game (L (r - 1) (start r c + j)) = c

private def Gaps (r : ℕ) : Prop :=
  ∀ m, game (L r m) ≤ m / r

private lemma sigma_commute {r : ℕ} (hr : 1 ≤ r) (hruns : Runs r) (hgaps : Gaps r)
    (m c : ℕ) (hc : c ≤ m / r + r - m % r) :
    sigma (fun t => game (L (r - 1) t)) (kept r m) c =
      kept (r + 1) (sigma (fun t => game (L r t)) m c) := by
  induction m generalizing c with
  | zero =>
    rw [kept_zero, sigma, sigma]
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_add, Nat.sub_zero] at hc
    unfold kept
    rw [Nat.div_eq_of_lt (by omega), tri, Nat.add_zero]
  | succ m ih =>
    by_cases hnd : (m + 1) % r = 0
    · let q := m / r
      have hmodm : m % r = r - 1 := by
        by_contra hne
        have hlt := Nat.mod_lt m (by omega : 0 < r)
        have h1 := Nat.div_add_mod m r
        have hmod1 : m % r + 1 < r := by omega
        have heq : m + 1 = r * q + (m % r + 1) := by dsimp only [q]; omega
        have : (m + 1) % r = m % r + 1 := by
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod1]
        omega
      have hm1 : m + 1 = (q + 1) * r := by
        have h1 := Nat.div_add_mod m r
        have hmul : (q + 1) * r = q * r + r := Nat.succ_mul q r
        have hcomm : q * r = r * q := Nat.mul_comm q r
        dsimp only [q] at hmul hcomm ⊢
        omega
      have hdiv1 : (m + 1) / r = q + 1 := by
        rw [hm1, Nat.mul_div_cancel _ (by omega)]
      by_cases hlt : c < q + 1
      · have hk := kept_step_dvd r q hr
        rw [← hm1, show m + 1 - 1 = m by omega] at hk
        rw [hk]
        have hconst : ∀ j < q + 1, game (L (r - 1) (kept r m + 1 + j)) = q + 1 := by
          intro j hj
          have hstart : kept r m + 1 = start r (q + 1) := by
            have hstart' := start_add_eq_kept_mul r (q + 1) hr (by omega)
            rw [← hm1] at hstart'
            omega
          rw [hstart]
          exact hruns (q + 1) j (by omega) hj
        rw [sigma_const_steps _ (kept r m + 1) (q + 1) (q + 1) c hconst, if_pos hlt]
        rw [sigma, sigma]
        have hgm : game (L (r - 1) (kept r m)) = game (L r m) := by
          cases r with
          | zero => omega
          | succ r' => rfl
        rw [hgm]
        have hc' : skip (game (L r m)) c ≤ m / r + r - m % r := by
          unfold skip
          split_ifs <;> omega
        exact ih (skip (game (L r m)) c) hc'
      · have hge : q + 1 ≤ c := by omega
        have hle_c : c ≤ q + 1 + r := by
          rw [hdiv1, hnd, Nat.sub_zero] at hc
          exact hc
        have hlow_r : ∀ t < m + 1, game (L r t) ≤ c := by
          intro t ht
          have h1 := hgaps t
          have h2 : t / r < q + 1 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          omega
        have hlow_rm1 : ∀ t < kept r (m + 1), game (L (r - 1) t) ≤ c := by
          intro t ht
          rw [hm1, kept_mul r (q + 1) hr] at ht
          have hbound : ∀ d, d ≤ q + 1 → t < d * r + tri d →
              (∃ u < d * r, kept r u = t) ∨
              (∃ d' j, 1 ≤ d' ∧ d' ≤ d ∧ j < d' ∧ start r d' + j = t) := by
            intro d hd htd
            induction d with
            | zero =>
              simp [tri] at htd
            | succ d ihd =>
              by_cases hlt' : t < d * r + tri d
              · rcases ihd (by omega) hlt' with ⟨u, hu, rfl⟩ | ⟨d', j, hd1, hd2, hj, heq⟩
                · left
                  exact ⟨u, Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right r (Nat.le_succ d)), rfl⟩
                · right
                  exact ⟨d', j, hd1, by omega, hj, heq⟩
              · by_cases hrun : start r (d + 1) ≤ t
                · right
                  refine ⟨d + 1, t - start r (d + 1), by omega, le_rfl, ?_, by omega⟩
                  unfold start at *
                  simp only [Nat.add_sub_cancel, tri] at *
                  omega
                · left
                  let u := t - tri d
                  refine ⟨u, ?_, ?_⟩
                  · unfold start at hrun
                    simp only [Nat.add_sub_cancel] at hrun
                    omega
                  · have hu1 : d * r ≤ u := by omega
                    have hu2 : u < (d + 1) * r := by
                      unfold start at hrun
                      simp only [Nat.add_sub_cancel] at hrun
                      omega
                    have hmuld : (d + 1) * r = d * r + r := Nat.succ_mul d r
                    have hk := kept_pred_mul r (d + 1) (u - d * r) hr (by omega) (by omega)
                    simp only [Nat.add_sub_cancel] at hk
                    have hu_eq : d * r + (u - d * r) = u := by omega
                    rw [hu_eq] at hk
                    rw [hk]
                    unfold start
                    simp only [Nat.add_sub_cancel]
                    omega
          rcases hbound (q + 1) le_rfl ht with ⟨u, hu, rfl⟩ | ⟨d, j, hd1, hd2, hj, rfl⟩
          · have hgm : game (L (r - 1) (kept r u)) = game (L r u) := by
              cases r with
              | zero => omega
              | succ r' => rfl
            rw [hgm]
            exact hlow_r u (by omega)
          · rw [hruns d j hd1 hj]
            omega
        rw [sigma_add_eq _ (kept r (m + 1)) c hlow_rm1, sigma_add_eq _ (m + 1) c hlow_r]
        rw [hm1, kept_mul r (q + 1) hr]
        unfold kept
        have hdiv_r1 : ((q + 1) * r + c) / (r + 1) = q + 1 := by
          have hmul_eq : (r + 1) * (q + 1) = (q + 1) * r + (q + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r (q + 1)]
          have hrew : (q + 1) * r + c = (r + 1) * (q + 1) + (c - (q + 1)) := by omega
          rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hdiv_r1]
        omega
    · have hk := kept_step_not_dvd r m hr hnd
      rw [hk, sigma, sigma]
      have hgm : game (L (r - 1) (kept r m)) = game (L r m) := by
        cases r with
        | zero => omega
        | succ r' => rfl
      rw [hgm]
      have hmodlt := mod_lt_of_succ_mod_ne_zero (by omega : 0 < r) hnd
      have h1 := Nat.div_add_mod m r
      have heq : m + 1 = r * (m / r) + (m % r + 1) := by omega
      have hdiv : (m + 1) / r = m / r := by
        rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmodlt, Nat.add_zero]
      have hmod : (m + 1) % r = m % r + 1 := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmodlt]
      rw [hdiv, hmod] at hc
      have hc_succ : c + 1 ≤ m / r + r - m % r := by
        have hstep : m / r + r - (m % r + 1) + 1 = m / r + r - m % r := by
          have hle1 : m % r + 1 ≤ m / r + r := Nat.le_trans (Nat.le_of_lt hmodlt) (Nat.le_add_left r _)
          omega
        exact Nat.le_trans (Nat.add_le_add_right hc 1) (Nat.le_of_eq hstep)
      have hc' : skip (game (L r m)) c ≤ m / r + r - m % r := by
        unfold skip
        split_ifs <;> omega
      exact ih (skip (game (L r m)) c) hc'

private lemma board_diag_eq_L_sigma (r : ℕ) (hr : 1 ≤ r)
    (hinv : ∀ k, 1 ≤ k → k ≤ r → Runs k ∧ Gaps k) (m c : ℕ) (hc : c * r ≤ m) :
    board (L (r - 1) m) c c = L r (sigma (fun t => game (L (r - 1) t)) m c) := by
  induction r generalizing m with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simp only [Nat.add_sub_cancel, L]
      exact sigma_diag m c
    | succ r'' =>
      let k := r'' + 1
      have hk1 : 1 ≤ k := by omega
      have hLk : L (k + 1 - 1) m = L (k - 1) (kept k m) := by
        simp only [Nat.add_sub_cancel]
        rfl
      have h1 : c * k ≤ m :=
        Nat.le_trans (Nat.mul_le_mul_left c (Nat.le_succ k)) hc
      have hkm : c * k ≤ kept k m := Nat.le_trans h1 (le_kept k m)
      have hdiag := ih hk1 (fun j hj1 hj2 => hinv j hj1 (by omega)) (kept k m) hkm
      have hdiv : c ≤ m / k := by
        have := Nat.div_le_div_right (c := k) h1
        rwa [Nat.mul_div_cancel c (by omega)] at this
      have hmod : m % k < k := Nat.mod_lt m (by omega)
      have hcomm := sigma_commute hk1 (hinv k hk1 (by omega)).1 (hinv k hk1 (by omega)).2 m c
        (by omega)
      rw [hLk, hdiag, hcomm]
      rfl

private lemma skipped_gt (k : ℕ) (hinv : ∀ j, 1 ≤ j → j ≤ k → Runs j ∧ Gaps j)
    (m c t : ℕ) (hcm : c * k ≤ m) (ht1 : L k m < t) (ht2 : t < L k (m + 1)) :
    c < game t := by
  induction k generalizing m with
  | zero =>
    simp only [L] at ht1 ht2
    omega
  | succ k ih =>
    have hinv_k : ∀ j, 1 ≤ j → j ≤ k → Runs j ∧ Gaps j := fun j h1 h2 => hinv j h1 (by omega)
    have hruns_k1 : Runs (k + 1) := (hinv (k + 1) (by omega) le_rfl).1
    simp only [L] at ht1 ht2
    let a := kept (k + 1) m
    let b := kept (k + 1) (m + 1)
    have hex_u : ∃ u, a ≤ u ∧ u < b ∧ L k u ≤ t ∧ t < L k (u + 1) := by
      have hab : a < b := kept_strictMono (k + 1) (Nat.lt_succ_self m)
      have hrec : ∀ d, a + d ≤ b → L k a ≤ t → t < L k (a + d) →
          ∃ u, a ≤ u ∧ u < a + d ∧ L k u ≤ t ∧ t < L k (u + 1) := by
        intro d
        induction d with
        | zero =>
          intro _ h1 h2
          rw [Nat.add_zero] at h2
          omega
        | succ d ihd =>
          intro hd h1 h2
          by_cases hlt : t < L k (a + d)
          · rcases ihd (by omega) h1 hlt with ⟨u, hu1, hu2, hu3, hu4⟩
            exact ⟨u, hu1, by omega, hu3, hu4⟩
          · exact ⟨a + d, by omega, by omega, by omega, by rwa [← Nat.add_assoc] at h2⟩
      have h := hrec (b - a) (by omega) (Nat.le_of_lt ht1) (by rwa [show a + (b - a) = b by omega])
      rcases h with ⟨u, hu1, hu2, hu3, hu4⟩
      exact ⟨u, hu1, by omega, hu3, hu4⟩
    rcases hex_u with ⟨u, hua, hub, hu1, hu2⟩
    by_cases heq : L k u = t
    · have ha_lt_u : a < u := by
        by_contra hle
        have : u = a := by omega
        rw [this] at heq
        dsimp only [a] at heq
        omega
      have hdvd : (m + 1) % (k + 1) = 0 := by
        by_contra hnd
        have := kept_step_not_dvd (k + 1) m (by omega) hnd
        omega
      let d := (m + 1) / (k + 1)
      have hm1 : m + 1 = d * (k + 1) := by
        have h3 := Nat.div_add_mod (m + 1) (k + 1)
        rw [hdvd, Nat.add_zero, Nat.mul_comm] at h3
        exact h3.symm
      have hd_gt_c : c < d := by
        have : c * (k + 1) < d * (k + 1) := by omega
        exact Nat.lt_of_mul_lt_mul_right this
      have hd1 : 1 ≤ d := by omega
      have ha_eq : a = start (k + 1) d - 1 := by
        have hstep := kept_step_dvd (k + 1) (d - 1) (by omega)
        have hd_eq : (d - 1 + 1) * (k + 1) = m + 1 := by
          rw [Nat.sub_add_cancel hd1]; exact hm1.symm
        rw [hd_eq, show m + 1 - 1 = m by omega] at hstep
        have hst := start_add_eq_kept_mul (k + 1) d (by omega) hd1
        rw [← hm1] at hst
        change kept (k + 1) m = start (k + 1) d - 1
        omega
      have hb_eq : b = start (k + 1) d + d := by
        change kept (k + 1) (m + 1) = start (k + 1) d + d
        rw [hm1, start_add_eq_kept_mul (k + 1) d (by omega) hd1]
      have hu_form : u = start (k + 1) d + (u - start (k + 1) d) := by omega
      rw [← heq, hu_form]
      have hrun := hruns_k1 d (u - start (k + 1) d) hd1 (by omega)
      simp only [Nat.add_sub_cancel] at hrun
      rw [hrun]
      exact hd_gt_c
    · have hcm' : c * k ≤ u := by
        have h1 : c * k ≤ c * (k + 1) := Nat.mul_le_mul_left c (Nat.le_succ k)
        exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 hcm) (le_kept (k + 1) m)) hua
      exact ih hinv_k u hcm' (by omega) hu2

private lemma inv_step (r : ℕ) (hr : 1 ≤ r) (hinv : ∀ k, 1 ≤ k → k ≤ r → Runs k ∧ Gaps k) :
    Runs (r + 1) ∧ Gaps (r + 1) := by
  have hruns_r : Runs r := (hinv r hr le_rfl).1
  have hgaps_r : Gaps r := (hinv r hr le_rfl).2
  have hfill : ∀ c, 1 ≤ c → ∀ s < c,
      board (L r (c * r)) c s = L r (start (r + 1) c + s) := by
    intro c hc
    have hrec : ∀ j ≤ c, ∀ t < j,
        board (L (r - 1) (start r c + j)) c (c - j + t) = L r (start (r + 1) c + t) := by
      intro j hj
      induction j with
      | zero => intro t ht; omega
      | succ j ihj =>
        intro t ht
        let n_j := L (r - 1) (start r c + j)
        let n_j1 := L (r - 1) (start r c + (j + 1))
        have hgame_nj : game n_j = c := hruns_r c j hc (by omega)
        have hno_between : ∀ u, n_j + 1 ≤ u → u < n_j1 → game u ≠ c := by
          intro u hu1 hu2
          have hgt := skipped_gt (r - 1) (fun k h1 h2 => hinv k h1 (by omega))
            (start r c + j) c u (by
              unfold start
              have h1 : c * (r - 1) ≤ c * r := Nat.mul_le_mul_left c (Nat.sub_le r 1)
              omega) (by omega) hu2
          omega
        have hslot_lt : c - (j + 1) + t < c := by omega
        have hlt_n : n_j < n_j1 := L_strictMono (r - 1) (by omega)
        rw [board_col_eq_interval (Nat.succ_le_of_lt hlt_n) hslot_lt hno_between]
        rw [board_col_shift_of_eq hslot_lt hgame_nj]
        by_cases htj : t < j
        · have hidx : c - (j + 1) + t + 1 = c - j + t := by omega
          rw [hidx]
          exact ihj (by omega) t htj
        · have hteq : t = j := by omega
          rw [hteq]
          have hidx : c - (j + 1) + j + 1 = c := by omega
          rw [hidx]
          have hcm : c * r ≤ start r c + j := by unfold start; omega
          rw [board_diag_eq_L_sigma r hr hinv (start r c + j) c hcm]
          have hlow : ∀ u < start r c + j, game (L (r - 1) u) ≤ c := by
            intro u hu
            by_cases hurun : start r c ≤ u
            · have heq_u : u = start r c + (u - start r c) := by omega
              rw [heq_u, hruns_r c (u - start r c) hc (by omega)]
            · have hlt_st : u < start r c := by omega
              have hbound : ∀ d, d ≤ c → u < start r d →
                  (∃ v < d * r, kept r v = u) ∨
                  (∃ d' j', 1 ≤ d' ∧ d' < d ∧ j' < d' ∧ start r d' + j' = u) := by
                intro d hd hud
                induction d with
                | zero => simp [start, tri] at hud
                | succ d ihd =>
                  cases d with
                  | zero =>
                    have hu_lt : u < r := by simp [start, tri] at hud; exact hud
                    left
                    refine ⟨u, ?_, ?_⟩
                    · rw [Nat.one_mul]; exact hu_lt
                    · unfold kept; rw [Nat.div_eq_of_lt hu_lt, tri, Nat.add_zero]
                  | succ d' =>
                    by_cases hlt' : u < start r (d' + 1)
                    · rcases ihd (by omega) hlt' with ⟨v, hv, rfl⟩ | ⟨d'', j', h1, h2, h3, h4⟩
                      · left
                        exact ⟨v, Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right r (Nat.le_succ _)), rfl⟩
                      · right
                        exact ⟨d'', j', h1, by omega, h3, h4⟩
                    · by_cases hinrun : u < start r (d' + 1) + (d' + 1)
                      · right
                        exact ⟨d' + 1, u - start r (d' + 1), by omega, by omega, by omega, by omega⟩
                      · left
                        have hst1 : start r (d' + 1) = (d' + 1) * r + tri d' := rfl
                        have hst2 : start r (d' + 1 + 1) = (d' + 1) * r + r + tri d' + d' + 1 := by
                          unfold start
                          simp only [Nat.add_sub_cancel, tri]
                          rw [Nat.succ_mul]
                          omega
                        let w := u - (start r (d' + 1) + (d' + 1))
                        have hmuld : (d' + 1 + 1) * r = (d' + 1) * r + r := Nat.succ_mul (d' + 1) r
                        have hw : w < r := by
                          dsimp only [w]
                          rw [hst2] at hud
                          rw [hst1] at hinrun ⊢
                          omega
                        refine ⟨(d' + 1) * r + w, ?_, ?_⟩
                        · rw [hmuld]; omega
                        · have hk := kept_pred_mul r (d' + 1 + 1) w hr (by omega) hw
                          simp only [Nat.add_sub_cancel] at hk
                          rw [hk, hst2]
                          dsimp only [w]
                          rw [hst1] at hinrun ⊢
                          omega
              have hclass : (∃ v < c * r, kept r v = u) ∨
                  (∃ d' j', 1 ≤ d' ∧ d' < c ∧ j' < d' ∧ start r d' + j' = u) :=
                hbound c le_rfl hlt_st
              rcases hclass with ⟨v, hv, rfl⟩ | ⟨d', j', h1, h2, h3, rfl⟩
              · have hgm : game (L (r - 1) (kept r v)) = game (L r v) := by
                  cases r with
                  | zero => omega
                  | succ r' => rfl
                rw [hgm]
                have hgap := hgaps_r v
                have hdiv : v / r < c :=
                  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : v < r * c)
                omega
              · rw [hruns_r d' j' h1 h3]
                omega
          rw [sigma_add_eq _ (start r c + j) c hlow, start_succ]
          congr 1
          omega
    intro s hs
    have h := hrec c le_rfl s hs
    simp only [Nat.sub_self, Nat.zero_add] at h
    have hL : L r (c * r) = L (r - 1) (start r c + c) := by
      rw [start_add_eq_kept_mul r c hr hc]
      cases r with
      | zero => omega
      | succ r' => rfl
    rw [hL]
    exact h
  have hruns_r1 : Runs (r + 1) := by
    intro c j hc hj
    have hfreeze : ∀ s < c, board (L r (start (r + 1) c)) c s = L r (start (r + 1) c + s) := by
      intro s hs
      have hle_m : c * r ≤ start (r + 1) c := by
        unfold start
        have : c * r ≤ c * (r + 1) := Nat.mul_le_mul_left c (Nat.le_succ r)
        omega
      rw [board_col_eq_interval (L_mono r hle_m) hs (fun t ht1 ht2 => by
        have hbz := board_zero_mono ht1 c
        rw [hfill c hc 0 (by omega), Nat.add_zero] at hbz
        exact game_ne_of_lt_board_zero (Nat.lt_of_lt_of_le ht2 hbz))]
      exact hfill c hc s hs
    have hstep_run : ∀ j' ≤ c, ∀ s < c - j',
        board (L r (start (r + 1) c + j')) c s = L r (start (r + 1) c + j' + s) := by
      intro j' hj'
      induction j' with
      | zero =>
        intro s hs
        simpa using hfreeze s (by omega)
      | succ j' ihj =>
        intro s hs
        let n_j := L r (start (r + 1) c + j')
        let n_j1 := L r (start (r + 1) c + (j' + 1))
        have h0 := ihj (by omega) 0 (by omega)
        simp only [Nat.add_zero] at h0
        have hgame_nj : game n_j = c := game_eq_of_board_zero h0
        have hno_between : ∀ u, n_j + 1 ≤ u → u < n_j1 → game u ≠ c := by
          intro u hu1 hu2
          have hgt := skipped_gt r hinv (start (r + 1) c + j') c u (by
            unfold start
            have : c * r ≤ c * (r + 1) := Nat.mul_le_mul_left c (Nat.le_succ r)
            omega) (by omega) hu2
          omega
        have hlt_n : n_j < n_j1 := L_strictMono r (by omega)
        rw [board_col_eq_interval (Nat.succ_le_of_lt hlt_n) (by omega) hno_between]
        rw [board_col_shift_of_eq (by omega) hgame_nj]
        have h1 := ihj (by omega) (s + 1) (by omega)
        rw [h1]
        congr 1
        omega
    have h0 := hstep_run j (by omega) 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [Nat.add_sub_cancel]
    exact game_eq_of_board_zero h0
  have hgaps_r1 : Gaps (r + 1) := by
    intro m
    by_cases hok : game (L (r + 1) m) ≤ m / (r + 1)
    · exact hok
    · exfalso
      let d := game (L (r + 1) m)
      have hd_ge : m / (r + 1) + 1 ≤ d := by dsimp only [d]; omega
      have hd1 : 1 ≤ d := Nat.le_trans (Nat.le_add_left 1 _) hd_ge
      have hlt_start : kept (r + 1) m < start (r + 1) d := by
        unfold kept start
        have h1 : tri (m / (r + 1)) ≤ tri (d - 1) := tri_mono (by
          have : m / (r + 1) + 1 ≤ d := hd_ge
          dsimp only [d] at this ⊢; omega)
        have h2 : m < d * (r + 1) := by
          have hdiv := Nat.div_add_mod m (r + 1)
          have hmod := Nat.mod_lt m (by omega : 0 < r + 1)
          have hmul : (m / (r + 1) + 1) * (r + 1) ≤ d * (r + 1) :=
            Nat.mul_le_mul_right (r + 1) hd_ge
          have hsucc := Nat.succ_mul (m / (r + 1)) (r + 1)
          have hcomm := Nat.mul_comm (m / (r + 1)) (r + 1)
          have hlt1 : m < (m / (r + 1) + 1) * (r + 1) := by
            rw [Nat.succ_mul, Nat.mul_comm (m / (r + 1))]
            omega
          exact Nat.lt_of_lt_of_le hlt1 hmul
        exact Nat.add_lt_add_of_lt_of_le h2 h1
      by_cases hlt_dr : kept (r + 1) m < d * r
      · have hgap := hgaps_r (kept (r + 1) m)
        have hdiv : kept (r + 1) m / r < d :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : kept (r + 1) m < r * d)
        have hL : L (r + 1) m = L r (kept (r + 1) m) := rfl
        have hd_eq : d = game (L r (kept (r + 1) m)) := rfl
        omega
      · have hge_dr : d * r ≤ kept (r + 1) m := by omega
        have hbz := board_zero_mono (L_mono r hge_dr) d
        rw [hfill d hd1 0 (by omega), Nat.add_zero] at hbz
        have hlt_t : L (r + 1) m < L r (start (r + 1) d) := L_strictMono r hlt_start
        have hne := game_ne_of_lt_board_zero (Nat.lt_of_lt_of_le hlt_t hbz)
        exact hne rfl
  exact ⟨hruns_r1, hgaps_r1⟩

private lemma inv_base : Runs 1 ∧ Gaps 1 := by
  have hruns1 : Runs 1 := by
    intro c j hc hj
    simp only [Nat.sub_self, L, start, Nat.mul_one]
    have htri : c + tri (c - 1) = tri c := by
      cases c with
      | zero => omega
      | succ c' => simp only [tri, Nat.add_sub_cancel]; omega
    rw [htri]
    have hstep : ∀ j' ≤ c, ∀ s < c - j', board (tri c + j') c s = tri c + j' + s := by
      intro j' hj'
      induction j' with
      | zero =>
        intro s hs
        rw [Nat.add_zero]
        have hno : ∀ t, 0 ≤ t → t < tri c → game t ≠ c := by
          intro t _ ht
          have hbz := board_zero_mono (Nat.zero_le t) c
          have h0 : board 0 c 0 = tri c := by change tri c + 0 = tri c; omega
          rw [h0] at hbz
          exact game_ne_of_lt_board_zero (Nat.lt_of_lt_of_le ht hbz)
        rw [board_col_eq_interval (Nat.zero_le (tri c)) (by omega) hno]
        rfl
      | succ j' ihj =>
        intro s hs
        have h0 := ihj (by omega) 0 (by omega)
        rw [Nat.add_zero] at h0
        have hgame := game_eq_of_board_zero h0
        rw [show tri c + (j' + 1) = (tri c + j') + 1 by omega,
          board_col_shift_of_eq (by omega) hgame]
        have h1 := ihj (by omega) (s + 1) (by omega)
        omega
    have h0 := hstep j (by omega) 0 (by omega)
    rw [Nat.add_zero] at h0
    exact game_eq_of_board_zero h0
  have hgaps1 : Gaps 1 := by
    intro m
    rw [Nat.div_one]
    by_cases hok : game (L 1 m) ≤ m
    · exact hok
    · exfalso
      let d := game (L 1 m)
      have hd_ge : m + 1 ≤ d := by dsimp only [d]; omega
      have hlt_tri : L 1 m < tri d := by
        simp only [L, kept, Nat.zero_add, Nat.div_one]
        have hle : tri (m + 1) ≤ tri d := tri_mono hd_ge
        have hstep : m + tri m < tri (m + 1) := by simp only [tri]; omega
        exact Nat.lt_of_lt_of_le hstep hle
      have hbz := board_zero_mono (Nat.zero_le (L 1 m)) d
      have h0 : board 0 d 0 = tri d := by change tri d + 0 = tri d; omega
      rw [h0] at hbz
      exact game_ne_of_lt_board_zero (Nat.lt_of_lt_of_le hlt_tri hbz) rfl
  exact ⟨hruns1, hgaps1⟩

private lemma all_inv (r : ℕ) (hr : 1 ≤ r) : Runs r ∧ Gaps r := by
  have hstrong : ∀ N, ∀ k, 1 ≤ k → k ≤ N → Runs k ∧ Gaps k := by
    intro N
    induction N with
    | zero => intro k h1 h2; omega
    | succ N ih =>
      intro k hk1 hk2
      cases N with
      | zero =>
        have : k = 1 := by omega
        subst this
        exact inv_base
      | succ N' =>
        by_cases hlt : k ≤ N' + 1
        · exact ih k hk1 hlt
        · have : k = N' + 2 := by omega
          subst this
          exact inv_step (N' + 1) (by omega) ih
  exact hstrong r r hr le_rfl

private lemma main_proof :
    ∀ r k : ℕ, 1 ≤ r → 2 ≤ k →
      (∀ u < r, entry r (firstOfRun r k - r + u) < k) ∧
      (∀ j < k - 1, entry r (firstOfRun r k + j) = k) := by
  intro r k hr hk
  obtain ⟨hruns, hgaps⟩ := all_inv r hr
  let c := k - 1
  have hc1 : 1 ≤ c := by omega
  have hfor : firstOfRun r k = start r c + 1 := by
    unfold firstOfRun start
    have : k - 2 = c - 1 := by omega
    rw [this]
  constructor
  · intro u hu
    unfold entry
    rw [layers_eq_L, hfor]
    have hsub : start r c + 1 - r + u - 1 = start r c - r + u := by
      unfold start
      have hle : r ≤ c * r := by
        calc r = 1 * r := (Nat.one_mul r).symm
        _ ≤ c * r := Nat.mul_le_mul_right r hc1
      omega
    rw [hsub, ← kept_pred_mul r c u hr hc1 hu]
    have hL : L (r - 1) (kept r ((c - 1) * r + u)) = L r ((c - 1) * r + u) := by
      cases r with
      | zero => omega
      | succ r' => rfl
    rw [hL]
    have hgap := hgaps ((c - 1) * r + u)
    have hdiv : ((c - 1) * r + u) / r = c - 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]
    rw [hdiv] at hgap
    omega
  · intro j hj
    unfold entry
    rw [layers_eq_L, hfor]
    have hidx : start r c + 1 + j - 1 = start r c + j := by omega
    rw [hidx, hruns c j hc1 hj]
    omega

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tri]
    have hL : 2 * (tri n + n + 1) = 2 * tri n + 2 * n + 2 := by omega
    have hR : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * n + 2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
      omega
    omega

private lemma entry_two_eq (n : ℕ) (hn : 1 ≤ n) :
    entry 2 n = entry 1 (n * (n + 1) / 2) := by
  unfold entry
  rw [layers_eq_L, layers_eq_L]
  congr 1
  congr 1
  have h1 : L 1 (n - 1) = (n - 1) + tri (n - 1) := by
    simp only [L, kept, Nat.zero_add, Nat.div_one]
  rw [h1]
  change (n - 1) + tri (n - 1) = n * (n + 1) / 2 - 1
  have htri_eq : tri n = n * (n + 1) / 2 := by
    have h2 := two_mul_tri n
    omega
  rw [← htri_eq]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, tri]
    omega

private lemma main_proof_376238 :
    (∀ n, 1 ≤ n → entry 2 n = entry 1 (n * (n + 1) / 2)) ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
        (∀ u < r, entry r (firstOfRun r k - r + u) < k) ∧
        (∀ j < k - 1, entry r (firstOfRun r k + j) = k) :=
  ⟨entry_two_eq, fun r k hr hk => main_proof r k (by omega) hk⟩

end OMA.P_oeis_a376238

theorem OMA.solution : type_of% @OMA.S_oeis_a376238.main :=
  OMA.P_oeis_a376238.main_proof_376238
