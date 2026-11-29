import OMAStatements.S_oeis_a297440

namespace OMA.P_oeis_a297440

open OMA.S_oeis_a297440

private def val3 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 3 * val3 ds

private lemma val3_append (a b : List ℕ) :
    val3 (a ++ b) = val3 a + 3 ^ a.length * val3 b := by
  induction a with
  | nil => simp [val3]
  | cons d ds ih =>
    simp only [List.cons_append, val3, List.length_cons, ih, Nat.pow_succ]
    have h1 : 3 * (val3 ds + 3 ^ ds.length * val3 b) =
        3 * val3 ds + 3 ^ ds.length * 3 * val3 b := by
      rw [Nat.mul_add]
      congr 1
      ac_rfl
    omega

private lemma val3_lt_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 3) :
    val3 l < 3 ^ l.length := by
  induction l with
  | nil => simp [val3]
  | cons d ds ih =>
    simp only [val3, List.length_cons, Nat.pow_succ]
    have hd : d < 3 := hl d (List.mem_cons_self ..)
    have hds : val3 ds < 3 ^ ds.length := ih (fun x hx => hl x (List.mem_cons_of_mem d hx))
    have : 3 * val3 ds + 3 ≤ 3 ^ ds.length * 3 := by
      have : val3 ds + 1 ≤ 3 ^ ds.length := hds
      have hmul := Nat.mul_le_mul_left 3 this
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 3 (3 ^ ds.length)] at hmul
      exact hmul
    omega

private lemma pow_le_val3 (l : List ℕ) (hne : l ≠ []) (hpos : 0 < l.getLast hne) :
    3 ^ (l.length - 1) ≤ val3 l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    cases ds with
    | nil =>
      simp only [List.getLast_singleton] at hpos
      simp only [val3, List.length_singleton, Nat.sub_self, Nat.pow_zero]
      omega
    | cons d' t =>
      have hne' : d' :: t ≠ [] := List.cons_ne_nil _ _
      have hpos' : 0 < (d' :: t).getLast hne' := by
        simpa [List.getLast_cons hne'] using hpos
      have ih' := ih hne' hpos'
      simp only [val3, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left 3 ih'
      rw [Nat.mul_comm 3 (3 ^ t.length)] at hmul
      omega

private lemma dropLast_append_getLast (l : List ℕ) (hne : l ≠ []) :
    l.dropLast ++ [l.getLast hne] = l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil _ _
      have hgl : (a :: b :: u).getLast hne = (b :: u).getLast hne' := List.getLast_cons hne'
      rw [hgl]
      simp only [List.dropLast_cons_of_ne_nil hne', List.cons_append, ih hne']

private lemma two_mul_pow_le_val3 (l : List ℕ) (hne : l ≠ []) (h2 : l.getLast hne = 2) :
    2 * 3 ^ (l.length - 1) ≤ val3 l := by
  have hdl := (dropLast_append_getLast l hne).symm
  rw [h2] at hdl
  conv_rhs => rw [hdl, val3_append]
  have hlen : l.dropLast.length = l.length - 1 := List.length_dropLast
  rw [hlen]
  have hv2 : val3 [2] = 2 := rfl
  rw [hv2, Nat.mul_comm (3 ^ (l.length - 1)) 2]
  exact Nat.le_add_left _ _

private lemma val3_lt_two_mul_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 3)
    (hne : l ≠ []) (h1 : l.getLast hne = 1) :
    val3 l < 2 * 3 ^ (l.length - 1) := by
  have hdl := (dropLast_append_getLast l hne).symm
  rw [h1] at hdl
  conv_lhs => rw [hdl, val3_append]
  have hlen : l.dropLast.length = l.length - 1 := List.length_dropLast
  have hlt : val3 l.dropLast < 3 ^ l.dropLast.length :=
    val3_lt_pow l.dropLast (fun d hd => hl d (by rw [hdl]; exact List.mem_append_left _ hd))
  rw [hlen] at hlt ⊢
  have hv1 : val3 [1] = 1 := rfl
  rw [hv1, Nat.mul_one]
  omega

private lemma val3_lt_of_append_last_lt (a b c : List ℕ) (d1 d2 : ℕ)
    (hlen : a.length = b.length) (ha : ∀ d ∈ a, d < 3) (hd : d1 < d2) :
    val3 ((a ++ [d1]) ++ c) < val3 ((b ++ [d2]) ++ c) := by
  rw [List.append_assoc a [d1] c, List.append_assoc b [d2] c,
    List.singleton_append, List.singleton_append, val3_append, val3_append, hlen]
  have hva : val3 a < 3 ^ b.length := hlen ▸ val3_lt_pow a ha
  have hvc : val3 (d1 :: c) + 1 ≤ val3 (d2 :: c) := by
    simp only [val3]; omega
  have hmul := Nat.mul_le_mul_left (3 ^ b.length) hvc
  rw [Nat.mul_add, Nat.mul_one] at hmul
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right hva (3 ^ b.length * val3 (d1 :: c)))
    (by
      rw [Nat.add_comm (3 ^ b.length)]
      exact Nat.le_trans hmul (Nat.le_add_left _ (val3 b)))

private lemma digits_three_eq (x : ℕ) (hx : 0 < x) :
    Nat.digits 3 x = (x % 3) :: Nat.digits 3 (x / 3) :=
  Nat.digits_def' (by omega) hx

private lemma digits_three_ne_nil (x : ℕ) (hx : 0 < x) :
    Nat.digits 3 x ≠ [] := by
  rw [digits_three_eq x hx]; exact List.cons_ne_nil _ _

private lemma digits_three_lt (x : ℕ) : ∀ d ∈ Nat.digits 3 x, d < 3 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [Nat.digits_zero]
    · rw [digits_three_eq x hx]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · exact ih (x / 3) (by omega) d hmem

private lemma digits_three_getLast_pos (x : ℕ) (hx : 0 < x) :
    0 < (Nat.digits 3 x).getLast (digits_three_ne_nil x hx) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have heq := digits_three_eq x hx
    rcases Nat.eq_zero_or_pos (x / 3) with hdiv | hdiv
    · have hnil : Nat.digits 3 (x / 3) = [] := by rw [hdiv, Nat.digits_zero]
      have hsing : Nat.digits 3 x = [x % 3] := by rw [heq, hnil]
      simp only [hsing, List.getLast_singleton]
      omega
    · have hne' := digits_three_ne_nil (x / 3) hdiv
      have hih := ih (x / 3) (by omega) hdiv
      have hgl : (Nat.digits 3 x).getLast (digits_three_ne_nil x hx) =
          (Nat.digits 3 (x / 3)).getLast hne' := by
        have h1 : ((x % 3) :: Nat.digits 3 (x / 3)).getLast (List.cons_ne_nil _ _) =
            (Nat.digits 3 (x / 3)).getLast hne' := List.getLast_cons hne'
        simpa [heq] using h1
      rw [hgl]
      exact hih

private lemma val3_digits (x : ℕ) : val3 (Nat.digits 3 x) = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [Nat.digits_zero, val3]
    · rw [digits_three_eq x hx, val3, ih (x / 3) (by omega)]
      omega

private lemma digits_val3 (l : List ℕ) (hl : ∀ d ∈ l, d < 3)
    (hpos : ∀ hne : l ≠ [], 0 < l.getLast hne) :
    Nat.digits 3 (val3 l) = l := by
  induction l with
  | nil => simp [val3, Nat.digits_zero]
  | cons d ds ih =>
    have hd : d < 3 := hl d (List.mem_cons_self ..)
    cases ds with
    | nil =>
      have hdpos : 0 < d := by
        simpa [List.getLast_singleton] using hpos (List.cons_ne_nil _ _)
      simp only [val3, Nat.mul_zero, Nat.add_zero]
      rw [digits_three_eq d hdpos]
      have hmod : d % 3 = d := Nat.mod_eq_of_lt hd
      have hdiv : d / 3 = 0 := Nat.div_eq_of_lt hd
      rw [hmod, hdiv, Nat.digits_zero]
    | cons d' t =>
      have hne' : d' :: t ≠ [] := List.cons_ne_nil _ _
      have hds_lt : ∀ x ∈ d' :: t, x < 3 := fun x hx => hl x (List.mem_cons_of_mem d hx)
      have hds_pos : ∀ h : d' :: t ≠ [], 0 < (d' :: t).getLast h := by
        intro _
        have := hpos (List.cons_ne_nil d (d' :: t))
        simpa [List.getLast_cons hne'] using this
      have hval_pos : 0 < val3 (d' :: t) := by
        have hp := pow_le_val3 (d' :: t) hne' (hds_pos hne')
        have : 0 < 3 ^ ((d' :: t).length - 1) := Nat.pow_pos (by omega)
        omega
      have hv : 0 < val3 (d :: d' :: t) := by change 0 < d + 3 * val3 (d' :: t); omega
      rw [digits_three_eq _ hv]
      have hmod : val3 (d :: d' :: t) % 3 = d := by change (d + 3 * val3 (d' :: t)) % 3 = d; omega
      have hdiv : val3 (d :: d' :: t) / 3 = val3 (d' :: t) := by
        change (d + 3 * val3 (d' :: t)) / 3 = val3 (d' :: t); omega
      rw [hmod, hdiv, ih hds_lt hds_pos]

private lemma val3_pos_of_ne_nil (l : List ℕ) (hne : l ≠ []) (hpos : 0 < l.getLast hne) :
    0 < val3 l := by
  have hp := pow_le_val3 l hne hpos
  have : 0 < 3 ^ (l.length - 1) := Nat.pow_pos (by omega)
  omega

private def listVar (l : List ℕ) : ℕ :=
  (List.zipWith (fun lo hi : ℕ => (hi - lo) + (lo - hi)) l l.tail).sum

private lemma variation_eq_listVar (x : ℕ) : variation x = listVar (Nat.digits 3 x) := rfl

private lemma listVar_nil : listVar [] = 0 := rfl
private lemma listVar_singleton (a : ℕ) : listVar [a] = 0 := rfl
private lemma listVar_cons_cons (a b : ℕ) (t : List ℕ) :
    listVar (a :: b :: t) = ((b - a) + (a - b)) + listVar (b :: t) := by
  simp [listVar]

private lemma listVar_append (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    listVar (a ++ b) = listVar a + ((b.head hb - a.getLast ha) + (a.getLast ha - b.head hb)) + listVar b := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys =>
        simp [listVar_cons_cons, listVar_singleton]
    | cons x' t =>
      have hne' : x' :: t ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne'
      have hgl : (x :: x' :: t).getLast ha = (x' :: t).getLast hne' := List.getLast_cons hne'
      rw [hgl]
      have h1 : (x :: x' :: t) ++ b = x :: x' :: (t ++ b) := rfl
      have h2 : (x' :: t) ++ b = x' :: (t ++ b) := rfl
      rw [h1, listVar_cons_cons, ← h2, hih, listVar_cons_cons]
      omega

private def transSlack : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (2 - ((b - a) + (a - b))) + transSlack (b :: t)

private lemma transSlack_append (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    transSlack (a ++ b) =
      transSlack a + (2 - ((b.head hb - a.getLast ha) + (a.getLast ha - b.head hb))) + transSlack b := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys =>
        simp [transSlack]
    | cons x' t =>
      have hne' : x' :: t ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne'
      have hgl : (x :: x' :: t).getLast ha = (x' :: t).getLast hne' := List.getLast_cons hne'
      rw [hgl]
      have h1 : (x :: x' :: t) ++ b = x :: x' :: (t ++ b) := rfl
      have h2 : (x' :: t) ++ b = x' :: (t ++ b) := rfl
      rw [h1]
      have hts1 : transSlack (x :: x' :: (t ++ b)) =
          (2 - ((x' - x) + (x - x'))) + transSlack (x' :: (t ++ b)) := rfl
      have hts2 : transSlack (x :: x' :: t) =
          (2 - ((x' - x) + (x - x'))) + transSlack (x' :: t) := rfl
      rw [hts1, ← h2, hih, hts2]
      omega

private lemma slack_identity (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2) (hne : l ≠ []) :
    listVar l + transSlack l = 2 * (l.length - 1) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≤ 2 := hl a (List.mem_cons_self ..)
    cases t with
    | nil => simp [listVar_singleton, transSlack]
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil _ _
      have hb : b ≤ 2 := hl b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) hne'
      simp only [listVar_cons_cons, transSlack, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      omega

private lemma transSlack_parity (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2) (hne : l ≠ []) :
    transSlack l % 2 = (l.head hne + l.getLast hne) % 2 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≤ 2 := hl a (List.mem_cons_self ..)
    cases t with
    | nil => simp [transSlack]; omega
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil _ _
      have hb : b ≤ 2 := hl b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) hne'
      have hgl : (a :: b :: u).getLast hne = (b :: u).getLast hne' := List.getLast_cons hne'
      rw [hgl]
      simp only [transSlack, List.head_cons] at hih ⊢
      omega

private def altSuffix2 : ℕ → List ℕ
  | 0 => []
  | m + 1 => (if m % 2 = 0 then 2 else 0) :: altSuffix2 m

private def altSuffix0 : ℕ → List ℕ
  | 0 => []
  | m + 1 => (if m % 2 = 0 then 0 else 2) :: altSuffix0 m

private lemma altSuffix2_length (m : ℕ) : (altSuffix2 m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altSuffix2, ih]

private lemma altSuffix0_length (m : ℕ) : (altSuffix0 m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altSuffix0, ih]

private lemma altSuffix2_lt (m : ℕ) : ∀ d ∈ altSuffix2 m, d < 3 := by
  induction m with
  | zero => simp [altSuffix2]
  | succ m ih =>
    intro d hd
    simp only [altSuffix2, List.mem_cons] at hd
    rcases hd with rfl | hmem
    · split_ifs <;> omega
    · exact ih d hmem

private lemma altSuffix0_lt (m : ℕ) : ∀ d ∈ altSuffix0 m, d < 3 := by
  induction m with
  | zero => simp [altSuffix0]
  | succ m ih =>
    intro d hd
    simp only [altSuffix0, List.mem_cons] at hd
    rcases hd with rfl | hmem
    · split_ifs <;> omega
    · exact ih d hmem

private lemma altSuffix2_ne_nil (m : ℕ) (hm : 0 < m) : altSuffix2 m ≠ [] := by
  cases m with | zero => omega | succ m => simp [altSuffix2]

private lemma altSuffix0_ne_nil (m : ℕ) (hm : 0 < m) : altSuffix0 m ≠ [] := by
  cases m with | zero => omega | succ m => simp [altSuffix0]

private lemma altSuffix2_head (m : ℕ) :
    (altSuffix2 (m + 1)).head (List.cons_ne_nil _ _) = if m % 2 = 0 then 2 else 0 := rfl

private lemma altSuffix0_head (m : ℕ) :
    (altSuffix0 (m + 1)).head (List.cons_ne_nil _ _) = if m % 2 = 0 then 0 else 2 := rfl

private lemma altSuffix2_getLast (m : ℕ) (hm : 0 < m) :
    (altSuffix2 m).getLast (altSuffix2_ne_nil m hm) = 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hne' := altSuffix2_ne_nil (m' + 1) (by omega)
      have hih := ih (by omega)
      change ((if (m' + 1) % 2 = 0 then 2 else 0) :: altSuffix2 (m' + 1)).getLast
        (List.cons_ne_nil _ _) = 2
      rw [List.getLast_cons hne']
      exact hih

private lemma altSuffix0_getLast (m : ℕ) (hm : 0 < m) :
    (altSuffix0 m).getLast (altSuffix0_ne_nil m hm) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hne' := altSuffix0_ne_nil (m' + 1) (by omega)
      have hih := ih (by omega)
      change ((if (m' + 1) % 2 = 0 then 0 else 2) :: altSuffix0 (m' + 1)).getLast
        (List.cons_ne_nil _ _) = 0
      rw [List.getLast_cons hne']
      exact hih

private lemma altSuffix2_transSlack (m : ℕ) : transSlack (altSuffix2 m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change transSlack ((if (m' + 1) % 2 = 0 then 2 else 0) ::
        (if m' % 2 = 0 then 2 else 0) :: altSuffix2 m') = 0
      have hts : transSlack ((if (m' + 1) % 2 = 0 then 2 else 0) ::
        (if m' % 2 = 0 then 2 else 0) :: altSuffix2 m') =
        (2 - (((if m' % 2 = 0 then 2 else 0) - (if (m' + 1) % 2 = 0 then 2 else 0)) +
              ((if (m' + 1) % 2 = 0 then 2 else 0) - (if m' % 2 = 0 then 2 else 0)))) +
        transSlack (altSuffix2 (m' + 1)) := rfl
      rw [hts, ih]
      by_cases h : m' % 2 = 0
      · have h1 : ¬ (m' + 1) % 2 = 0 := by omega
        simp [h, h1]
      · have h1 : (m' + 1) % 2 = 0 := by omega
        simp [h, h1]

private lemma altSuffix0_transSlack (m : ℕ) : transSlack (altSuffix0 m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      change transSlack ((if (m' + 1) % 2 = 0 then 0 else 2) ::
        (if m' % 2 = 0 then 0 else 2) :: altSuffix0 m') = 0
      have hts : transSlack ((if (m' + 1) % 2 = 0 then 0 else 2) ::
        (if m' % 2 = 0 then 0 else 2) :: altSuffix0 m') =
        (2 - (((if m' % 2 = 0 then 0 else 2) - (if (m' + 1) % 2 = 0 then 0 else 2)) +
              ((if (m' + 1) % 2 = 0 then 0 else 2) - (if m' % 2 = 0 then 0 else 2)))) +
        transSlack (altSuffix0 (m' + 1)) := rfl
      rw [hts, ih]
      by_cases h : m' % 2 = 0
      · have h1 : ¬ (m' + 1) % 2 = 0 := by omega
        simp [h, h1]
      · have h1 : (m' + 1) % 2 = 0 := by omega
        simp [h, h1]

private lemma eq_altSuffix2_of_ts0 (u : List ℕ) (hu : ∀ d ∈ u, d ≤ 2)
    (hne : u ≠ []) (hts : transSlack u = 0) (hgl : u.getLast hne = 2) :
    u = altSuffix2 u.length := by
  induction u with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≤ 2 := hu a (List.mem_cons_self ..)
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hgl
      simp [altSuffix2, hgl]
    | cons b u' =>
      have hne' : b :: u' ≠ [] := List.cons_ne_nil _ _
      have hb : b ≤ 2 := hu b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      simp only [transSlack] at hts
      have hgl' : (b :: u').getLast hne' = 2 := by
        simpa [List.getLast_cons hne'] using hgl
      have hih := ih (fun x hx => hu x (List.mem_cons_of_mem a hx)) hne' (by omega) hgl'
      have hlen : (b :: u').length = u'.length + 1 := rfl
      rw [hlen] at hih
      have hb_eq : b = if u'.length % 2 = 0 then 2 else 0 := by
        have := congrArg List.head? hih
        simpa [altSuffix2] using this
      have ha_eq : a = if (u'.length + 1) % 2 = 0 then 2 else 0 := by
        by_cases hp : u'.length % 2 = 0
        · have hp1 : ¬ (u'.length + 1) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hb_eq
          simp only [hp1, ↓reduceIte]
          omega
        · have hp1 : (u'.length + 1) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hb_eq
          simp only [hp1, ↓reduceIte]
          omega
      change a :: b :: u' = (if (u'.length + 1) % 2 = 0 then 2 else 0) :: altSuffix2 (u'.length + 1)
      rw [← hih, ← ha_eq]

private lemma eq_altSuffix0_of_ts0 (u : List ℕ) (hu : ∀ d ∈ u, d ≤ 2)
    (hne : u ≠ []) (hts : transSlack u = 0) (hgl : u.getLast hne = 0) :
    u = altSuffix0 u.length := by
  induction u with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≤ 2 := hu a (List.mem_cons_self ..)
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hgl
      simp [altSuffix0, hgl]
    | cons b u' =>
      have hne' : b :: u' ≠ [] := List.cons_ne_nil _ _
      have hb : b ≤ 2 := hu b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      simp only [transSlack] at hts
      have hgl' : (b :: u').getLast hne' = 0 := by
        simpa [List.getLast_cons hne'] using hgl
      have hih := ih (fun x hx => hu x (List.mem_cons_of_mem a hx)) hne' (by omega) hgl'
      have hlen : (b :: u').length = u'.length + 1 := rfl
      rw [hlen] at hih
      have hb_eq : b = if u'.length % 2 = 0 then 0 else 2 := by
        have := congrArg List.head? hih
        simpa [altSuffix0] using this
      have ha_eq : a = if (u'.length + 1) % 2 = 0 then 0 else 2 := by
        by_cases hp : u'.length % 2 = 0
        · have hp1 : ¬ (u'.length + 1) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hb_eq
          simp only [hp1, ↓reduceIte]
          omega
        · have hp1 : (u'.length + 1) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hb_eq
          simp only [hp1, ↓reduceIte]
          omega
      change a :: b :: u' = (if (u'.length + 1) % 2 = 0 then 0 else 2) :: altSuffix0 (u'.length + 1)
      rw [← hih, ← ha_eq]

private lemma ts0_ne_one_mem (u : List ℕ) (hu : ∀ d ∈ u, d ≤ 2)
    (hlen : 2 ≤ u.length) (hts : transSlack u = 0) :
    ∀ d ∈ u, d ≠ 1 := by
  induction u with
  | nil => simp at hlen
  | cons a t ih =>
    have ha : a ≤ 2 := hu a (List.mem_cons_self ..)
    cases t with
    | nil => simp at hlen
    | cons b u' =>
      have hb : b ≤ 2 := hu b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      simp only [transSlack] at hts
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · cases u' with
        | nil =>
          simp only [List.mem_singleton] at hmem
          omega
        | cons c u'' =>
          exact ih (fun x hx => hu x (List.mem_cons_of_mem a hx)) (by simp) (by omega) d hmem

private lemma transSlack_eq_one_imp (u : List ℕ) (hu : ∀ d ∈ u, d ≤ 2)
    (hlen : 2 ≤ u.length) (hts : transSlack u = 1) :
    u = altSuffix0 (u.length - 1) ++ [1] ∨
    u = altSuffix2 (u.length - 1) ++ [1] ∨
    u = 1 :: altSuffix0 (u.length - 1) ∨
    u = 1 :: altSuffix2 (u.length - 1) := by
  induction u with
  | nil => simp at hlen
  | cons a t ih =>
    have ha : a ≤ 2 := hu a (List.mem_cons_self ..)
    cases t with
    | nil => simp at hlen
    | cons b u' =>
      have hb : b ≤ 2 := hu b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      simp only [transSlack] at hts
      cases u' with
      | nil =>
        simp only [transSlack, Nat.add_zero] at hts
        by_cases ha1 : a = 1
        · subst ha1
          by_cases hb0 : b = 0
          · subst hb0; right; right; left; rfl
          · have hb2 : b = 2 := by omega
            subst hb2; right; right; right; rfl
        · have hb1 : b = 1 := by omega
          subst hb1
          by_cases ha0 : a = 0
          · subst ha0; left; rfl
          · have ha2 : a = 2 := by omega
            subst ha2; right; left; rfl
      | cons c u'' =>
        have hne' : b :: c :: u'' ≠ [] := List.cons_ne_nil _ _
        have hts_bc : transSlack (b :: c :: u'') ≤ 1 := by omega
        by_cases hts0 : transSlack (b :: c :: u'') = 0
        · have hno1 := ts0_ne_one_mem (b :: c :: u'')
            (fun x hx => hu x (List.mem_cons_of_mem a hx)) (by simp) hts0
          have hbne1 : b ≠ 1 := hno1 b (List.mem_cons_self ..)
          have ha1 : a = 1 := by omega
          subst ha1
          have hgl_le : (b :: c :: u'').getLast hne' ≤ 2 :=
            hu _ (List.mem_cons_of_mem 1 (List.getLast_mem hne'))
          have hgl_ne1 : (b :: c :: u'').getLast hne' ≠ 1 := hno1 _ (List.getLast_mem hne')
          by_cases hgl0 : (b :: c :: u'').getLast hne' = 0
          · right; right; left
            have heq := eq_altSuffix0_of_ts0 (b :: c :: u'')
              (fun x hx => hu x (List.mem_cons_of_mem 1 hx)) hne' hts0 hgl0
            have hlen_eq : (1 :: b :: c :: u'').length - 1 = (b :: c :: u'').length := by simp
            rw [hlen_eq]
            exact congrArg (List.cons 1) heq
          · right; right; right
            have hgl2 : (b :: c :: u'').getLast hne' = 2 := by omega
            have heq := eq_altSuffix2_of_ts0 (b :: c :: u'')
              (fun x hx => hu x (List.mem_cons_of_mem 1 hx)) hne' hts0 hgl2
            have hlen_eq : (1 :: b :: c :: u'').length - 1 = (b :: c :: u'').length := by simp
            rw [hlen_eq]
            exact congrArg (List.cons 1) heq
        · have hts1 : transSlack (b :: c :: u'') = 1 := by omega
          have hab2 : (b - a) + (a - b) = 2 := by omega
          have hbne1 : b ≠ 1 := by omega
          have hih := ih (fun x hx => hu x (List.mem_cons_of_mem a hx)) (by simp) hts1
          have hlen_sub : (b :: c :: u'').length - 1 = u''.length + 1 := by simp
          have hlen_sub2 : (a :: b :: c :: u'').length - 1 = u''.length + 2 := by simp
          rw [hlen_sub] at hih
          rw [hlen_sub2]
          rcases hih with h0 | h2 | h10 | h12
          · left
            have hb_eq : b = if u''.length % 2 = 0 then 0 else 2 := by
              have := congrArg List.head? h0
              simpa [altSuffix0] using this
            have ha_eq : a = if (u''.length + 1) % 2 = 0 then 0 else 2 := by
              by_cases hp : u''.length % 2 = 0
              · have hp1 : ¬ (u''.length + 1) % 2 = 0 := by omega
                simp only [hp, ↓reduceIte] at hb_eq
                simp only [hp1, ↓reduceIte]; omega
              · have hp1 : (u''.length + 1) % 2 = 0 := by omega
                simp only [hp, ↓reduceIte] at hb_eq
                simp only [hp1, ↓reduceIte]; omega
            change a :: b :: c :: u'' =
              ((if (u''.length + 1) % 2 = 0 then 0 else 2) :: altSuffix0 (u''.length + 1)) ++ [1]
            rw [List.cons_append, ← h0, ← ha_eq]
          · right; left
            have hb_eq : b = if u''.length % 2 = 0 then 2 else 0 := by
              have := congrArg List.head? h2
              simpa [altSuffix2] using this
            have ha_eq : a = if (u''.length + 1) % 2 = 0 then 2 else 0 := by
              by_cases hp : u''.length % 2 = 0
              · have hp1 : ¬ (u''.length + 1) % 2 = 0 := by omega
                simp only [hp, ↓reduceIte] at hb_eq
                simp only [hp1, ↓reduceIte]; omega
              · have hp1 : (u''.length + 1) % 2 = 0 := by omega
                simp only [hp, ↓reduceIte] at hb_eq
                simp only [hp1, ↓reduceIte]; omega
            change a :: b :: c :: u'' =
              ((if (u''.length + 1) % 2 = 0 then 2 else 0) :: altSuffix2 (u''.length + 1)) ++ [1]
            rw [List.cons_append, ← h2, ← ha_eq]
          · exfalso
            have := congrArg List.head? h10
            simp at this
            exact hbne1 this
          · exfalso
            have := congrArg List.head? h12
            simp at this
            exact hbne1 this

private def P (r y : ℕ) : Prop := 0 < y ∧ variation y = r
private def decP (r y : ℕ) : Bool := decide (0 < y ∧ variation y = r)

private def e0 (m : ℕ) : ℕ := val3 (altSuffix2 (m + 1))
private def e1 (m : ℕ) : ℕ := val3 (1 :: (altSuffix0 m ++ [1]))
private def e2 (m : ℕ) : ℕ := val3 (1 :: (altSuffix2 m ++ [1]))

private def o0 (m : ℕ) : ℕ := val3 (altSuffix0 (m + 1) ++ [1])
private def o1 (m : ℕ) : ℕ := val3 (altSuffix2 (m + 1) ++ [1])
private def o2 (m : ℕ) : ℕ := val3 (1 :: altSuffix2 (m + 1))

private lemma e0_rec (m : ℕ) : e0 (m + 2) = 2 * e0 (m + 1) + 3 * e0 m + 2 := by
  have h1 : e0 (m + 1) = (if (m + 1) % 2 = 0 then 2 else 0) + 3 * e0 m := rfl
  have h2 : e0 (m + 2) = (if (m + 2) % 2 = 0 then 2 else 0) + 3 * e0 (m + 1) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    have hp2 : (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    have hp2 : ¬ (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega

private lemma e1_rec (m : ℕ) : e1 (m + 2) = 2 * e1 (m + 1) + 3 * e1 m + 2 := by
  let q := val3 (altSuffix0 m ++ [1])
  have h0 : e1 m = 1 + 3 * q := rfl
  have h1 : e1 (m + 1) = 1 + 3 * ((if m % 2 = 0 then 0 else 2) + 3 * q) := rfl
  have h2 : e1 (m + 2) = 1 + 3 * ((if (m + 1) % 2 = 0 then 0 else 2) +
      3 * ((if m % 2 = 0 then 0 else 2) + 3 * q)) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    simp only [hp, hp1, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    simp only [hp, hp1, ↓reduceIte] at h1 h2
    omega

private lemma e2_rec (m : ℕ) : e2 (m + 2) = 2 * e2 (m + 1) + 3 * e2 m + 2 := by
  let q := val3 (altSuffix2 m ++ [1])
  have h0 : e2 m = 1 + 3 * q := rfl
  have h1 : e2 (m + 1) = 1 + 3 * ((if m % 2 = 0 then 2 else 0) + 3 * q) := rfl
  have h2 : e2 (m + 2) = 1 + 3 * ((if (m + 1) % 2 = 0 then 2 else 0) +
      3 * ((if m % 2 = 0 then 2 else 0) + 3 * q)) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    simp only [hp, hp1, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    simp only [hp, hp1, ↓reduceIte] at h1 h2
    omega

private lemma o0_rec (m : ℕ) : o0 (m + 2) = 2 * o0 (m + 1) + 3 * o0 m + 2 := by
  have h1 : o0 (m + 1) = (if (m + 1) % 2 = 0 then 0 else 2) + 3 * o0 m := rfl
  have h2 : o0 (m + 2) = (if (m + 2) % 2 = 0 then 0 else 2) + 3 * o0 (m + 1) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    have hp2 : (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    have hp2 : ¬ (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega

private lemma o1_rec (m : ℕ) : o1 (m + 2) = 2 * o1 (m + 1) + 3 * o1 m + 2 := by
  have h1 : o1 (m + 1) = (if (m + 1) % 2 = 0 then 2 else 0) + 3 * o1 m := rfl
  have h2 : o1 (m + 2) = (if (m + 2) % 2 = 0 then 2 else 0) + 3 * o1 (m + 1) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    have hp2 : (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    have hp2 : ¬ (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega

private lemma o2_rec (m : ℕ) : o2 (m + 2) = 2 * o2 (m + 1) + 3 * o2 m + 2 := by
  let q := val3 (altSuffix2 (m + 1))
  have h0 : o2 m = 1 + 3 * q := rfl
  have h1 : o2 (m + 1) = 1 + 3 * ((if (m + 1) % 2 = 0 then 2 else 0) + 3 * q) := rfl
  have h2 : o2 (m + 2) = 1 + 3 * ((if (m + 2) % 2 = 0 then 2 else 0) +
      3 * ((if (m + 1) % 2 = 0 then 2 else 0) + 3 * q)) := rfl
  by_cases hp : m % 2 = 0
  · have hp1 : ¬ (m + 1) % 2 = 0 := by omega
    have hp2 : (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega
  · have hp1 : (m + 1) % 2 = 0 := by omega
    have hp2 : ¬ (m + 2) % 2 = 0 := by omega
    simp only [hp1, hp2, ↓reduceIte] at h1 h2
    omega

private lemma even_small_props (m : ℕ) (hm : 1 ≤ m) :
    P (2 * m) (e0 m) ∧ P (2 * m) (e1 m) ∧ P (2 * m) (e2 m) ∧
    e0 m < e1 m ∧ e1 m < e2 m ∧ e2 m < 2 * 3 ^ (m + 1) := by
  have hne2 := altSuffix2_ne_nil (m + 1) (by omega)
  have hgl2 := altSuffix2_getLast (m + 1) (by omega)
  have hdig0 : Nat.digits 3 (e0 m) = altSuffix2 (m + 1) :=
    digits_val3 _ (altSuffix2_lt _) (fun _ => by rw [hgl2]; omega)
  have hP0 : P (2 * m) (e0 m) := by
    refine ⟨val3_pos_of_ne_nil _ hne2 (by rw [hgl2]; omega), ?_⟩
    rw [variation_eq_listVar, hdig0]
    have hsid := slack_identity (altSuffix2 (m + 1))
      (fun d hd => by have := altSuffix2_lt (m + 1) d hd; omega) hne2
    rw [altSuffix2_transSlack, altSuffix2_length] at hsid
    omega
  have hne_a0 := altSuffix0_ne_nil m hm
  have hne_a2 := altSuffix2_ne_nil m hm
  have hlt1 : ∀ d ∈ 1 :: (altSuffix0 m ++ [1]), d < 3 := by
    intro d hd
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hmem | rfl
    · omega
    · exact altSuffix0_lt m d hmem
    · omega
  have hgl1 : (1 :: (altSuffix0 m ++ [1])).getLast (List.cons_ne_nil _ _) = 1 := by
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hdig1 : Nat.digits 3 (e1 m) = 1 :: (altSuffix0 m ++ [1]) :=
    digits_val3 _ hlt1 (fun _ => by rw [hgl1]; omega)
  have hP1 : P (2 * m) (e1 m) := by
    refine ⟨val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hgl1]; omega), ?_⟩
    rw [variation_eq_listVar, hdig1]
    have hsid := slack_identity (1 :: (altSuffix0 m ++ [1]))
      (fun d hd => by have := hlt1 d hd; omega) (List.cons_ne_nil _ _)
    have hts1 : transSlack (1 :: (altSuffix0 m ++ [1])) = 2 := by
      have h1 : 1 :: (altSuffix0 m ++ [1]) = [1] ++ (altSuffix0 m ++ [1]) := rfl
      rw [h1, transSlack_append [1] _ (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
      rw [transSlack_append (altSuffix0 m) [1] hne_a0 (List.cons_ne_nil _ _)]
      rw [altSuffix0_transSlack, altSuffix0_getLast m hm]
      have hhd : (altSuffix0 m ++ [1]).head
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
          (altSuffix0 m).head hne_a0 := List.head_append_of_ne_nil hne_a0
      rw [hhd]
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hhd2 : (altSuffix0 m).head hne_a0 = if m' % 2 = 0 then 0 else 2 := by
        subst hm'; rfl
      rw [hhd2]
      simp only [transSlack, List.getLast_singleton, List.head_cons]
      split_ifs <;> omega
    rw [hts1] at hsid
    simp only [List.length_cons, List.length_append, altSuffix0_length, List.length_nil] at hsid
    omega
  have hlt2 : ∀ d ∈ 1 :: (altSuffix2 m ++ [1]), d < 3 := by
    intro d hd
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hmem | rfl
    · omega
    · exact altSuffix2_lt m d hmem
    · omega
  have hgl2' : (1 :: (altSuffix2 m ++ [1])).getLast (List.cons_ne_nil _ _) = 1 := by
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hdig2 : Nat.digits 3 (e2 m) = 1 :: (altSuffix2 m ++ [1]) :=
    digits_val3 _ hlt2 (fun _ => by rw [hgl2']; omega)
  have hP2 : P (2 * m) (e2 m) := by
    refine ⟨val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hgl2']; omega), ?_⟩
    rw [variation_eq_listVar, hdig2]
    have hsid := slack_identity (1 :: (altSuffix2 m ++ [1]))
      (fun d hd => by have := hlt2 d hd; omega) (List.cons_ne_nil _ _)
    have hts2 : transSlack (1 :: (altSuffix2 m ++ [1])) = 2 := by
      have h1 : 1 :: (altSuffix2 m ++ [1]) = [1] ++ (altSuffix2 m ++ [1]) := rfl
      rw [h1, transSlack_append [1] _ (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
      rw [transSlack_append (altSuffix2 m) [1] hne_a2 (List.cons_ne_nil _ _)]
      rw [altSuffix2_transSlack, altSuffix2_getLast m hm]
      have hhd : (altSuffix2 m ++ [1]).head
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
          (altSuffix2 m).head hne_a2 := List.head_append_of_ne_nil hne_a2
      rw [hhd]
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hhd2 : (altSuffix2 m).head hne_a2 = if m' % 2 = 0 then 2 else 0 := by
        subst hm'; rfl
      rw [hhd2]
      simp only [transSlack, List.getLast_singleton, List.head_cons]
      split_ifs <;> omega
    rw [hts2] at hsid
    simp only [List.length_cons, List.length_append, altSuffix2_length, List.length_nil] at hsid
    omega
  have h01 : e0 m < e1 m := by
    have ha := val3_lt_pow (altSuffix2 (m + 1)) (altSuffix2_lt (m + 1))
    rw [altSuffix2_length] at ha
    have hb := pow_le_val3 (1 :: (altSuffix0 m ++ [1])) (List.cons_ne_nil _ _) (by rw [hgl1]; omega)
    simp only [List.length_cons, List.length_append, altSuffix0_length, List.length_nil] at hb
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub] at hb
    exact Nat.lt_of_lt_of_le ha hb
  have h12 : e1 m < e2 m := by
    have hdl0 : altSuffix0 m = (altSuffix0 m).dropLast ++ [0] := by
      have h := (dropLast_append_getLast (altSuffix0 m) hne_a0).symm
      rwa [altSuffix0_getLast m hm] at h
    have hdl2 : altSuffix2 m = (altSuffix2 m).dropLast ++ [2] := by
      have h := (dropLast_append_getLast (altSuffix2 m) hne_a2).symm
      rwa [altSuffix2_getLast m hm] at h
    dsimp only [e1, e2]
    have heq1 : 1 :: (altSuffix0 m ++ [1]) = ((1 :: (altSuffix0 m).dropLast) ++ [0]) ++ [1] := by
      conv_lhs => rw [hdl0]
      simp [List.append_assoc]
    have heq2 : 1 :: (altSuffix2 m ++ [1]) = ((1 :: (altSuffix2 m).dropLast) ++ [2]) ++ [1] := by
      conv_lhs => rw [hdl2]
      simp [List.append_assoc]
    rw [heq1, heq2]
    apply val3_lt_of_append_last_lt
    · simp [List.length_dropLast, altSuffix0_length, altSuffix2_length]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · exact altSuffix0_lt m d (by rw [hdl0]; exact List.mem_append_left _ hmem)
    · omega
  have h2b : e2 m < 2 * 3 ^ (m + 1) := by
    have h := val3_lt_two_mul_pow (1 :: (altSuffix2 m ++ [1])) hlt2 (List.cons_ne_nil _ _) hgl2'
    simp only [List.length_cons, List.length_append, altSuffix2_length, List.length_nil] at h
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub] at h
    exact h
  exact ⟨hP0, hP1, hP2, h01, h12, h2b⟩

private lemma even_small_iff (m y : ℕ) (hm : 1 ≤ m) (hy : y < 2 * 3 ^ (m + 1)) :
    P (2 * m) y ↔ y = e0 m ∨ y = e1 m ∨ y = e2 m := by
  have hprops := even_small_props m hm
  constructor
  · intro hPy
    have hne := digits_three_ne_nil y hPy.1
    have hgl := digits_three_getLast_pos y hPy.1
    have hlt : ∀ d ∈ Nat.digits 3 y, d ≤ 2 := fun d hd => by
      have := digits_three_lt y d hd; omega
    have hsid := slack_identity (Nat.digits 3 y) hlt hne
    have hvar : listVar (Nat.digits 3 y) = 2 * m := hPy.2
    have hlen_ge : m + 1 ≤ (Nat.digits 3 y).length := by omega
    have hlen_le : (Nat.digits 3 y).length ≤ m + 2 := by
      by_contra hgt
      have hge := pow_le_val3 (Nat.digits 3 y) hne hgl
      rw [val3_digits] at hge
      have hpow : 3 ^ (m + 2) ≤ 3 ^ ((Nat.digits 3 y).length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h23 : 2 * 3 ^ (m + 1) ≤ 3 ^ (m + 2) := by
        rw [Nat.pow_succ]
        have hmul := Nat.mul_le_mul_left (3 ^ (m + 1)) (show 2 ≤ 3 by omega)
        rwa [Nat.mul_comm (3 ^ (m + 1)) 2] at hmul
      omega
    rcases Nat.eq_or_lt_of_le hlen_ge with hlen1 | hlen2
    · have hts0 : transSlack (Nat.digits 3 y) = 0 := by omega
      have hno1 := ts0_ne_one_mem (Nat.digits 3 y) hlt (by omega) hts0
      have hgl_le : (Nat.digits 3 y).getLast hne ≤ 2 := hlt _ (List.getLast_mem hne)
      have hgl_ne1 : (Nat.digits 3 y).getLast hne ≠ 1 := hno1 _ (List.getLast_mem hne)
      have hgl2 : (Nat.digits 3 y).getLast hne = 2 := by omega
      have heq := eq_altSuffix2_of_ts0 (Nat.digits 3 y) hlt hne hts0 hgl2
      rw [← hlen1] at heq
      left
      rw [← val3_digits y, heq]; rfl
    · have hlen_eq : (Nat.digits 3 y).length = m + 2 := by omega
      have hts2 : transSlack (Nat.digits 3 y) = 2 := by omega
      have hgl_le : (Nat.digits 3 y).getLast hne ≤ 2 := hlt _ (List.getLast_mem hne)
      have hgl1 : (Nat.digits 3 y).getLast hne = 1 := by
        by_contra hne1
        have hgl2 : (Nat.digits 3 y).getLast hne = 2 := by omega
        have hge := two_mul_pow_le_val3 (Nat.digits 3 y) hne hgl2
        rw [val3_digits, hlen_eq] at hge
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub] at hge
        omega
      let l := Nat.digits 3 y
      have hts2' : transSlack l = 2 := hts2
      have hl_eq : l = l.dropLast ++ [1] := by
        have h := (dropLast_append_getLast l hne).symm
        rwa [hgl1] at h
      have hv_len : l.dropLast.length = m + 1 := by
        rw [List.length_dropLast]; dsimp only [l]; omega
      have hv_ne : l.dropLast ≠ [] := by
        intro h; rw [h] at hv_len; simp at hv_len
      have hv_lt : ∀ d ∈ l.dropLast, d ≤ 2 := fun d hd =>
        hlt d (by change d ∈ l; rw [hl_eq]; exact List.mem_append_left _ hd)
      have hts_l : transSlack l = transSlack l.dropLast +
          (2 - ((1 - l.dropLast.getLast hv_ne) + (l.dropLast.getLast hv_ne - 1))) := by
        conv_lhs => rw [hl_eq]
        rw [transSlack_append l.dropLast [1] hv_ne (List.cons_ne_nil _ _)]
        simp [transSlack]
      have hv_gl_le : l.dropLast.getLast hv_ne ≤ 2 := hv_lt _ (List.getLast_mem hv_ne)
      have hv_gl_ne1 : l.dropLast.getLast hv_ne ≠ 1 := by
        intro h1
        rw [h1] at hts_l
        have hts_v0 : transSlack l.dropLast = 0 := by omega
        exact ts0_ne_one_mem l.dropLast hv_lt (by omega) hts_v0 _ (List.getLast_mem hv_ne) h1
      have hts_v1 : transSlack l.dropLast = 1 := by omega
      have hclass := transSlack_eq_one_imp l.dropLast hv_lt (by omega) hts_v1
      rw [hv_len] at hclass
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hclass
      rcases hclass with h0 | h2 | h10 | h12
      · exfalso
        have hgl_v : l.dropLast.getLast hv_ne = 1 := by
          have h1 : (altSuffix0 m ++ [1]).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = 1 := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          simpa [h0] using h1
        exact hv_gl_ne1 hgl_v
      · exfalso
        have hgl_v : l.dropLast.getLast hv_ne = 1 := by
          have h1 : (altSuffix2 m ++ [1]).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = 1 := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          simpa [h2] using h1
        exact hv_gl_ne1 hgl_v
      · right; left
        rw [← val3_digits y]
        change val3 l = e1 m
        rw [hl_eq, h10]; rfl
      · right; right
        rw [← val3_digits y]
        change val3 l = e2 m
        rw [hl_eq, h12]; rfl
  · rintro (rfl | rfl | rfl)
    · exact hprops.1
    · exact hprops.2.1
    · exact hprops.2.2.1

private lemma odd_small_props (m : ℕ) (hm : 1 ≤ m) :
    P (2 * m + 1) (o0 m) ∧ P (2 * m + 1) (o1 m) ∧ P (2 * m + 1) (o2 m) ∧
    o0 m < o1 m ∧ o1 m < o2 m ∧ o2 m < 3 ^ (m + 2) := by
  have hne_a0 := altSuffix0_ne_nil (m + 1) (by omega)
  have hne_a2 := altSuffix2_ne_nil (m + 1) (by omega)
  have hlt0 : ∀ d ∈ altSuffix0 (m + 1) ++ [1], d < 3 := by
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hmem | rfl
    · exact altSuffix0_lt _ d hmem
    · omega
  have hgl0 : (altSuffix0 (m + 1) ++ [1]).getLast
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = 1 := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hdig0 : Nat.digits 3 (o0 m) = altSuffix0 (m + 1) ++ [1] :=
    digits_val3 _ hlt0 (fun _ => by rw [hgl0]; omega)
  have hP0 : P (2 * m + 1) (o0 m) := by
    refine ⟨val3_pos_of_ne_nil _ _ (by rw [hgl0]; omega), ?_⟩
    rw [variation_eq_listVar, hdig0]
    have hsid := slack_identity (altSuffix0 (m + 1) ++ [1])
      (fun d hd => by have := hlt0 d hd; omega)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    rw [transSlack_append (altSuffix0 (m + 1)) [1] hne_a0 (List.cons_ne_nil _ _),
      altSuffix0_transSlack, altSuffix0_getLast (m + 1) (by omega)] at hsid
    simp only [transSlack, List.head_cons, List.length_append, altSuffix0_length,
      List.length_cons, List.length_nil] at hsid
    omega
  have hlt1 : ∀ d ∈ altSuffix2 (m + 1) ++ [1], d < 3 := by
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hmem | rfl
    · exact altSuffix2_lt _ d hmem
    · omega
  have hgl1 : (altSuffix2 (m + 1) ++ [1]).getLast
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = 1 := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hdig1 : Nat.digits 3 (o1 m) = altSuffix2 (m + 1) ++ [1] :=
    digits_val3 _ hlt1 (fun _ => by rw [hgl1]; omega)
  have hP1 : P (2 * m + 1) (o1 m) := by
    refine ⟨val3_pos_of_ne_nil _ _ (by rw [hgl1]; omega), ?_⟩
    rw [variation_eq_listVar, hdig1]
    have hsid := slack_identity (altSuffix2 (m + 1) ++ [1])
      (fun d hd => by have := hlt1 d hd; omega)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    rw [transSlack_append (altSuffix2 (m + 1)) [1] hne_a2 (List.cons_ne_nil _ _),
      altSuffix2_transSlack, altSuffix2_getLast (m + 1) (by omega)] at hsid
    simp only [transSlack, List.head_cons, List.length_append, altSuffix2_length,
      List.length_cons, List.length_nil] at hsid
    omega
  have hlt2 : ∀ d ∈ 1 :: altSuffix2 (m + 1), d < 3 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · omega
    · exact altSuffix2_lt _ d hmem
  have hgl2 : (1 :: altSuffix2 (m + 1)).getLast (List.cons_ne_nil _ _) = 2 := by
    rw [List.getLast_cons hne_a2, altSuffix2_getLast (m + 1) (by omega)]
  have hdig2 : Nat.digits 3 (o2 m) = 1 :: altSuffix2 (m + 1) :=
    digits_val3 _ hlt2 (fun _ => by rw [hgl2]; omega)
  have hP2 : P (2 * m + 1) (o2 m) := by
    refine ⟨val3_pos_of_ne_nil _ _ (by rw [hgl2]; omega), ?_⟩
    rw [variation_eq_listVar, hdig2]
    have hsid := slack_identity (1 :: altSuffix2 (m + 1))
      (fun d hd => by have := hlt2 d hd; omega) (List.cons_ne_nil _ _)
    have hts2 : transSlack (1 :: altSuffix2 (m + 1)) = 1 := by
      have h1 : 1 :: altSuffix2 (m + 1) = [1] ++ altSuffix2 (m + 1) := rfl
      rw [h1, transSlack_append [1] _ (List.cons_ne_nil _ _) hne_a2,
        altSuffix2_transSlack, altSuffix2_head m]
      simp only [transSlack, List.getLast_singleton]
      split_ifs <;> omega
    rw [hts2] at hsid
    simp only [List.length_cons, altSuffix2_length] at hsid
    omega
  have h01 : o0 m < o1 m := by
    have hdl0 : altSuffix0 (m + 1) = (altSuffix0 (m + 1)).dropLast ++ [0] := by
      have h := (dropLast_append_getLast (altSuffix0 (m + 1)) hne_a0).symm
      rwa [altSuffix0_getLast (m + 1) (by omega)] at h
    have hdl2 : altSuffix2 (m + 1) = (altSuffix2 (m + 1)).dropLast ++ [2] := by
      have h := (dropLast_append_getLast (altSuffix2 (m + 1)) hne_a2).symm
      rwa [altSuffix2_getLast (m + 1) (by omega)] at h
    dsimp only [o0, o1]
    rw [hdl0, hdl2]
    apply val3_lt_of_append_last_lt
    · simp [List.length_dropLast, altSuffix0_length, altSuffix2_length]
    · intro d hd
      exact altSuffix0_lt (m + 1) d (by rw [hdl0]; exact List.mem_append_left _ hd)
    · omega
  have h12 : o1 m < o2 m := by
    have h1 := val3_lt_two_mul_pow (altSuffix2 (m + 1) ++ [1]) hlt1
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hgl1
    have h2 := two_mul_pow_le_val3 (1 :: altSuffix2 (m + 1)) (List.cons_ne_nil _ _) hgl2
    simp only [List.length_append, List.length_cons, List.length_nil, altSuffix2_length] at h1 h2
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub] at h1 h2
    exact Nat.lt_of_lt_of_le h1 h2
  have h2b : o2 m < 3 ^ (m + 2) := by
    have h := val3_lt_pow (1 :: altSuffix2 (m + 1)) hlt2
    simp only [List.length_cons, altSuffix2_length] at h
    exact h
  exact ⟨hP0, hP1, hP2, h01, h12, h2b⟩

private lemma odd_small_iff (m y : ℕ) (hm : 1 ≤ m) (hy : y < 3 ^ (m + 2)) :
    P (2 * m + 1) y ↔ y = o0 m ∨ y = o1 m ∨ y = o2 m := by
  have hprops := odd_small_props m hm
  constructor
  · intro hPy
    have hne := digits_three_ne_nil y hPy.1
    have hgl := digits_three_getLast_pos y hPy.1
    have hlt : ∀ d ∈ Nat.digits 3 y, d ≤ 2 := fun d hd => by
      have := digits_three_lt y d hd; omega
    have hsid := slack_identity (Nat.digits 3 y) hlt hne
    have hvar : listVar (Nat.digits 3 y) = 2 * m + 1 := hPy.2
    have hlen_ge : m + 2 ≤ (Nat.digits 3 y).length := by omega
    have hlen_le : (Nat.digits 3 y).length ≤ m + 2 := by
      by_contra hgt
      have hge := pow_le_val3 (Nat.digits 3 y) hne hgl
      rw [val3_digits] at hge
      have hpow : 3 ^ (m + 2) ≤ 3 ^ ((Nat.digits 3 y).length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlen_eq : (Nat.digits 3 y).length = m + 2 := by omega
    have hts1 : transSlack (Nat.digits 3 y) = 1 := by omega
    have hclass := transSlack_eq_one_imp (Nat.digits 3 y) hlt (by omega) hts1
    rw [hlen_eq] at hclass
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at hclass
    rcases hclass with h0 | h2 | h10 | h12
    · left; rw [← val3_digits y, h0]; rfl
    · right; left; rw [← val3_digits y, h2]; rfl
    · exfalso
      have hgl0 : (1 :: altSuffix0 (m + 1)).getLast (List.cons_ne_nil _ _) = 0 := by
        rw [List.getLast_cons (altSuffix0_ne_nil (m + 1) (by omega)),
          altSuffix0_getLast (m + 1) (by omega)]
      have : (Nat.digits 3 y).getLast hne = 0 := by simpa [h10] using hgl0
      omega
    · right; right; rw [← val3_digits y, h12]; rfl
  · rintro (rfl | rfl | rfl)
    · exact hprops.1
    · exact hprops.2.1
    · exact hprops.2.2.1

private def stepTot (x : ℕ) : ℕ := 3 * x + (2 - x % 3)

private lemma digits_stepTot (x : ℕ) (hx : 0 < x) :
    Nat.digits 3 (stepTot x) = (2 - x % 3) :: Nat.digits 3 x := by
  have hpos : 0 < stepTot x := by unfold stepTot; omega
  rw [digits_three_eq (stepTot x) hpos]
  have hm : stepTot x % 3 = 2 - x % 3 := by unfold stepTot; omega
  have hd : stepTot x / 3 = x := by unfold stepTot; omega
  rw [hm, hd]

private lemma variation_stepTot (x : ℕ) (hx : 0 < x) (hne1 : x % 3 ≠ 1) :
    variation (stepTot x) = variation x + 2 := by
  rw [variation_eq_listVar, digits_stepTot x hx, variation_eq_listVar, digits_three_eq x hx,
    listVar_cons_cons]
  omega

private lemma stepTot_mod (x : ℕ) (hne1 : x % 3 ≠ 1) :
    stepTot x % 3 = 2 - x % 3 ∧ stepTot x % 3 ≠ 1 := by
  unfold stepTot; omega

private lemma stepTot_twice_rec (x : ℕ) (hne1 : x % 3 ≠ 1) :
    stepTot (stepTot x) = 2 * stepTot x + 3 * x + 2 := by
  unfold stepTot; omega

private lemma stepTot_strictMono {x y : ℕ} (hxy : x < y) :
    stepTot x < stepTot y := by
  unfold stepTot; omega

private def alt20 : ℕ → List ℕ
  | 0 => []
  | m + 1 => 0 :: 2 :: alt20 m

private lemma alt20_length (m : ℕ) : (alt20 m).length = 2 * m := by
  induction m with | zero => rfl | succ m ih => simp [alt20, ih]; omega

private lemma alt20_lt (m : ℕ) : ∀ d ∈ alt20 m, d < 3 := by
  induction m with
  | zero => simp [alt20]
  | succ m ih =>
    intro d hd
    simp only [alt20, List.mem_cons] at hd
    rcases hd with rfl | rfl | hmem
    · omega
    · omega
    · exact ih d hmem

private lemma alt20_ne_nil (m : ℕ) (hm : 0 < m) : alt20 m ≠ [] := by
  cases m with | zero => omega | succ m => simp [alt20]

private lemma alt20_head (m : ℕ) (hm : 0 < m) : (alt20 m).head (alt20_ne_nil m hm) = 0 := by
  cases m with | zero => omega | succ m => rfl

private lemma alt20_getLast (m : ℕ) (hm : 0 < m) : (alt20 m).getLast (alt20_ne_nil m hm) = 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hne' := alt20_ne_nil (m' + 1) (by omega)
      have hih := ih (by omega)
      change (0 :: 2 :: alt20 (m' + 1)).getLast (List.cons_ne_nil _ _) = 2
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne']
      exact hih

private lemma alt20_append (a b : ℕ) : alt20 (a + b) = alt20 a ++ alt20 b := by
  induction a with
  | zero => simp [alt20]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, alt20, alt20, ih]; rfl

private lemma alt20_transSlack (m : ℕ) : transSlack (alt20 m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hih : transSlack (0 :: 2 :: alt20 m') = 0 := ih
      change transSlack (0 :: 2 :: 0 :: 2 :: alt20 m') = 0
      simp only [transSlack] at hih ⊢
      omega

private lemma altSuffix2_split_alt20 (n j : ℕ) (h : 2 * j + 1 ≤ n) :
    altSuffix2 n = altSuffix2 (n - 2 * j) ++ alt20 j := by
  cases j with
  | zero => simp [alt20]
  | succ j' =>
    have hne1 := altSuffix2_ne_nil (n - 2 * (j' + 1)) (by omega)
    have hne2 := alt20_ne_nil (j' + 1) (by omega)
    have hne : altSuffix2 (n - 2 * (j' + 1)) ++ alt20 (j' + 1) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hne2
    have h1 : altSuffix2 (n - 2 * (j' + 1)) ++ alt20 (j' + 1) =
        altSuffix2 (altSuffix2 (n - 2 * (j' + 1)) ++ alt20 (j' + 1)).length := by
      apply eq_altSuffix2_of_ts0 _ _ hne
      · rw [transSlack_append _ _ hne1 hne2, altSuffix2_transSlack, alt20_transSlack,
          altSuffix2_getLast _ (by omega), alt20_head (j' + 1) (by omega)]
      · rw [List.getLast_append_of_ne_nil _ hne2, alt20_getLast (j' + 1) (by omega)]
      · intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · have := altSuffix2_lt _ d h1; omega
        · have := alt20_lt _ d h2; omega
    have hlen : (altSuffix2 (n - 2 * (j' + 1)) ++ alt20 (j' + 1)).length = n := by
      simp only [List.length_append, altSuffix2_length, alt20_length]; omega
    rw [hlen] at h1
    exact h1.symm

private lemma altSuffix0_split_alt20 (n j : ℕ) (h : 2 * j + 2 ≤ n) :
    altSuffix0 n = altSuffix2 (n - 2 * j - 1) ++ alt20 j ++ [0] := by
  cases j with
  | zero =>
    have hne1 := altSuffix2_ne_nil (n - 2 * 0 - 1) (by omega)
    have hne : altSuffix2 (n - 2 * 0 - 1) ++ alt20 0 ++ [0] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have h1 : altSuffix2 (n - 2 * 0 - 1) ++ alt20 0 ++ [0] =
        altSuffix0 (altSuffix2 (n - 2 * 0 - 1) ++ alt20 0 ++ [0]).length := by
      apply eq_altSuffix0_of_ts0 _ _ hne
      · simp only [alt20, List.append_nil]
        rw [transSlack_append _ _ hne1 (List.cons_ne_nil _ _),
          altSuffix2_transSlack, altSuffix2_getLast _ (by omega)]
        simp [transSlack]
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · intro d hd
        simp only [alt20, List.append_nil, List.mem_append, List.not_mem_nil,
          List.mem_cons, or_false] at hd
        rcases hd with h1 | rfl
        · have := altSuffix2_lt _ d h1; omega
        · omega
    have hlen : (altSuffix2 (n - 2 * 0 - 1) ++ alt20 0 ++ [0]).length = n := by
      simp only [List.length_append, altSuffix2_length, alt20_length,
        List.length_cons, List.length_nil]
      omega
    rw [hlen] at h1
    exact h1.symm
  | succ j' =>
    have hne1 := altSuffix2_ne_nil (n - 2 * (j' + 1) - 1) (by omega)
    have hne2 := alt20_ne_nil (j' + 1) (by omega)
    have hne12 : altSuffix2 (n - 2 * (j' + 1) - 1) ++ alt20 (j' + 1) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hne2
    have hne : altSuffix2 (n - 2 * (j' + 1) - 1) ++ alt20 (j' + 1) ++ [0] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have h1 : altSuffix2 (n - 2 * (j' + 1) - 1) ++ alt20 (j' + 1) ++ [0] =
        altSuffix0 (altSuffix2 (n - 2 * (j' + 1) - 1) ++ alt20 (j' + 1) ++ [0]).length := by
      apply eq_altSuffix0_of_ts0 _ _ hne
      · rw [transSlack_append _ _ hne12 (List.cons_ne_nil _ _),
          transSlack_append _ _ hne1 hne2,
          List.getLast_append_of_ne_nil _ hne2,
          altSuffix2_transSlack, alt20_transSlack,
          altSuffix2_getLast _ (by omega), alt20_head (j' + 1) (by omega),
          alt20_getLast (j' + 1) (by omega)]
        simp [transSlack]
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · intro d hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with (h1 | h2) | rfl
        · have := altSuffix2_lt _ d h1; omega
        · have := alt20_lt _ d h2; omega
        · omega
    have hlen : (altSuffix2 (n - 2 * (j' + 1) - 1) ++ alt20 (j' + 1) ++ [0]).length = n := by
      simp only [List.length_append, altSuffix2_length, alt20_length,
        List.length_cons, List.length_nil]
      omega
    rw [hlen] at h1
    exact h1.symm

private def witnessEven (m j : ℕ) : List ℕ :=
  altSuffix2 (m + 2 - 2 * j) ++ [0] ++ alt20 j

private def witnessOdd (m j : ℕ) : List ℕ :=
  altSuffix2 (m + 1 - 2 * j) ++ [0] ++ alt20 j ++ [0, 1]

private lemma witnessEven_props (m j : ℕ) (hj : 1 ≤ j) (hjm : 2 * j + 2 ≤ m) :
    (witnessEven m j).length = m + 3 ∧
    (∀ d ∈ witnessEven m j, d < 3) ∧
    (witnessEven m j).getLast (List.append_ne_nil_of_right_ne_nil _ (alt20_ne_nil j hj)) = 2 ∧
    transSlack (witnessEven m j) = 2 ∧
    ∃ u : ℕ, P (2 * m) u ∧ 2 * 3 ^ (m + 1) ≤ u ∧ u % 3 ≠ 1 ∧ val3 (witnessEven m j) = stepTot u := by
  have hne1 := altSuffix2_ne_nil (m + 2 - 2 * j) (by omega)
  have hne2 := alt20_ne_nil j hj
  have hlen : (witnessEven m j).length = m + 3 := by
    simp only [witnessEven, List.length_append, altSuffix2_length, alt20_length,
      List.length_cons, List.length_nil]
    omega
  have hlt : ∀ d ∈ witnessEven m j, d < 3 := by
    intro d hd
    simp only [witnessEven, List.mem_append, List.mem_singleton] at hd
    rcases hd with (h1 | rfl) | h2
    · exact altSuffix2_lt _ d h1
    · omega
    · exact alt20_lt _ d h2
  have hgl : (witnessEven m j).getLast (List.append_ne_nil_of_right_ne_nil _ hne2) = 2 := by
    dsimp only [witnessEven]
    rw [List.getLast_append_of_ne_nil _ hne2, alt20_getLast j hj]
  have hts : transSlack (witnessEven m j) = 2 := by
    dsimp only [witnessEven]
    rw [transSlack_append _ _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hne2]
    rw [transSlack_append _ _ hne1 (List.cons_ne_nil _ _)]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rw [altSuffix2_transSlack, alt20_transSlack, altSuffix2_getLast _ (by omega), alt20_head j hj]
    simp [transSlack]
  obtain ⟨s, hs⟩ : ∃ s, m + 2 - 2 * j = s + 2 := ⟨m - 2 * j, by omega⟩
  have hsplit_head : ∃ a b t, witnessEven m j = a :: b :: t ∧ (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧
      (b :: t).getLast (List.cons_ne_nil _ _) = 2 ∧ (b :: t).length = m + 2 := by
    dsimp only [witnessEven]
    rw [hs]
    have ha : altSuffix2 (s + 2) =
        (if (s + 1) % 2 = 0 then 2 else 0) :: (if s % 2 = 0 then 2 else 0) :: altSuffix2 s := rfl
    rw [ha]
    refine ⟨if (s + 1) % 2 = 0 then 2 else 0, if s % 2 = 0 then 2 else 0,
      altSuffix2 s ++ [0] ++ alt20 j, rfl, ?_, ?_, ?_⟩
    · by_cases hp : s % 2 = 0
      · have hp1 : ¬ (s + 1) % 2 = 0 := by omega
        simp [hp, hp1]
      · have hp1 : (s + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    · have heq : (if s % 2 = 0 then 2 else 0) :: (altSuffix2 s ++ [0] ++ alt20 j) =
          ((if s % 2 = 0 then 2 else 0) :: altSuffix2 s ++ [0]) ++ alt20 j := by
        simp [List.append_assoc]
      have h1 : (((if s % 2 = 0 then 2 else 0) :: altSuffix2 s ++ [0]) ++ alt20 j).getLast
          (List.append_ne_nil_of_right_ne_nil _ hne2) = 2 := by
        rw [List.getLast_append_of_ne_nil _ hne2, alt20_getLast j hj]
      simpa [heq] using h1
    · simp only [List.length_cons, List.length_append, altSuffix2_length, alt20_length,
        List.length_nil]
      omega
  obtain ⟨a, b, t, hab_eq, hab_pair, hbt_gl, hbt_len⟩ := hsplit_head
  refine ⟨hlen, hlt, hgl, hts, val3 (b :: t), ?_, ?_, ?_, ?_⟩
  · have hu_pos : 0 < val3 (b :: t) := val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
    have hu_mod : val3 (b :: t) % 3 = b := by change (b + 3 * val3 t) % 3 = b; omega
    have hu_ne1 : val3 (b :: t) % 3 ≠ 1 := by rw [hu_mod]; rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hstep_eq : val3 (witnessEven m j) = stepTot (val3 (b :: t)) := by
      rw [hab_eq]
      change a + 3 * val3 (b :: t) = 3 * val3 (b :: t) + (2 - val3 (b :: t) % 3)
      rw [hu_mod]
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hdig_w : Nat.digits 3 (val3 (witnessEven m j)) = witnessEven m j :=
      digits_val3 _ hlt (fun _ => by rw [hgl]; omega)
    have hvar_w : variation (val3 (witnessEven m j)) = 2 * m + 2 := by
      rw [variation_eq_listVar, hdig_w]
      have hsid := slack_identity (witnessEven m j) (fun d hd => by have := hlt d hd; omega)
        (List.append_ne_nil_of_right_ne_nil _ hne2)
      rw [hlen, hts] at hsid; omega
    have hvs := variation_stepTot (val3 (b :: t)) hu_pos hu_ne1
    rw [← hstep_eq, hvar_w] at hvs
    exact ⟨hu_pos, by omega⟩
  · have hge := two_mul_pow_le_val3 (b :: t) (List.cons_ne_nil _ _) hbt_gl
    rw [hbt_len] at hge
    have hsub : m + 2 - 1 = m + 1 := by omega
    rwa [hsub] at hge
  · change (b + 3 * val3 t) % 3 ≠ 1
    rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [hab_eq]
    have hu_mod : val3 (b :: t) % 3 = b := by change (b + 3 * val3 t) % 3 = b; omega
    change a + 3 * val3 (b :: t) = 3 * val3 (b :: t) + (2 - val3 (b :: t) % 3)
    rw [hu_mod]
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma witnessOdd_props (m j : ℕ) (hj : 1 ≤ j) (hjm : 2 * j + 2 ≤ m) :
    (witnessOdd m j).length = m + 4 ∧
    (∀ d ∈ witnessOdd m j, d < 3) ∧
    (witnessOdd m j).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = 1 ∧
    transSlack (witnessOdd m j) = 3 ∧
    ∃ u : ℕ, P (2 * m + 1) u ∧ 3 ^ (m + 2) ≤ u ∧ u % 3 ≠ 1 ∧ val3 (witnessOdd m j) = stepTot u := by
  have hne1 := altSuffix2_ne_nil (m + 1 - 2 * j) (by omega)
  have hne2 := alt20_ne_nil j hj
  have hne01 : ([0, 1] : List ℕ) ≠ [] := List.cons_ne_nil _ _
  have hlen : (witnessOdd m j).length = m + 4 := by
    simp only [witnessOdd, List.length_append, altSuffix2_length, alt20_length,
      List.length_cons, List.length_nil]
    omega
  have hlt : ∀ d ∈ witnessOdd m j, d < 3 := by
    intro d hd
    simp only [witnessOdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ((h1 | rfl) | h2) | (rfl | rfl)
    · exact altSuffix2_lt _ d h1
    · omega
    · exact alt20_lt _ d h2
    · omega
    · omega
  have hgl : (witnessOdd m j).getLast (List.append_ne_nil_of_right_ne_nil _ hne01) = 1 := by
    dsimp only [witnessOdd]
    rw [List.getLast_append_of_ne_nil _ hne01]; rfl
  have hts : transSlack (witnessOdd m j) = 3 := by
    dsimp only [witnessOdd]
    rw [transSlack_append _ _ (List.append_ne_nil_of_right_ne_nil _ hne2) hne01]
    rw [transSlack_append _ _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hne2]
    rw [transSlack_append _ _ hne1 (List.cons_ne_nil _ _)]
    rw [List.getLast_append_of_ne_nil _ hne2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rw [altSuffix2_transSlack, alt20_transSlack, altSuffix2_getLast _ (by omega),
      alt20_head j hj, alt20_getLast j hj]
    have hts01 : transSlack [0, 1] = 1 := rfl
    rw [hts01]
    simp [transSlack]
  obtain ⟨s, hs⟩ : ∃ s, m + 1 - 2 * j = s + 2 := ⟨m - 1 - 2 * j, by omega⟩
  have hsplit_head : ∃ a b t, witnessOdd m j = a :: b :: t ∧ (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧
      (b :: t).getLast (List.cons_ne_nil _ _) = 1 ∧ (b :: t).length = m + 3 := by
    dsimp only [witnessOdd]
    rw [hs]
    have ha : altSuffix2 (s + 2) =
        (if (s + 1) % 2 = 0 then 2 else 0) :: (if s % 2 = 0 then 2 else 0) :: altSuffix2 s := rfl
    rw [ha]
    refine ⟨if (s + 1) % 2 = 0 then 2 else 0, if s % 2 = 0 then 2 else 0,
      altSuffix2 s ++ [0] ++ alt20 j ++ [0, 1], rfl, ?_, ?_, ?_⟩
    · by_cases hp : s % 2 = 0
      · have hp1 : ¬ (s + 1) % 2 = 0 := by omega
        simp [hp, hp1]
      · have hp1 : (s + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    · have heq : (if s % 2 = 0 then 2 else 0) :: (altSuffix2 s ++ [0] ++ alt20 j ++ [0, 1]) =
          ((if s % 2 = 0 then 2 else 0) :: altSuffix2 s ++ [0] ++ alt20 j) ++ [0, 1] := by
        simp [List.append_assoc]
      have h1 : (((if s % 2 = 0 then 2 else 0) :: altSuffix2 s ++ [0] ++ alt20 j) ++ [0, 1]).getLast
          (List.append_ne_nil_of_right_ne_nil _ hne01) = 1 := by
        rw [List.getLast_append_of_ne_nil _ hne01]; rfl
      simpa [heq] using h1
    · simp only [List.length_cons, List.length_append, altSuffix2_length, alt20_length,
        List.length_nil]
      omega
  obtain ⟨a, b, t, hab_eq, hab_pair, hbt_gl, hbt_len⟩ := hsplit_head
  refine ⟨hlen, hlt, hgl, hts, val3 (b :: t), ?_, ?_, ?_, ?_⟩
  · have hu_pos : 0 < val3 (b :: t) := val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
    have hu_mod : val3 (b :: t) % 3 = b := by change (b + 3 * val3 t) % 3 = b; omega
    have hu_ne1 : val3 (b :: t) % 3 ≠ 1 := by rw [hu_mod]; rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hstep_eq : val3 (witnessOdd m j) = stepTot (val3 (b :: t)) := by
      rw [hab_eq]
      change a + 3 * val3 (b :: t) = 3 * val3 (b :: t) + (2 - val3 (b :: t) % 3)
      rw [hu_mod]
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hdig_w : Nat.digits 3 (val3 (witnessOdd m j)) = witnessOdd m j :=
      digits_val3 _ hlt (fun _ => by rw [hgl]; omega)
    have hvar_w : variation (val3 (witnessOdd m j)) = 2 * m + 3 := by
      rw [variation_eq_listVar, hdig_w]
      have hsid := slack_identity (witnessOdd m j) (fun d hd => by have := hlt d hd; omega)
        (List.append_ne_nil_of_right_ne_nil _ hne01)
      rw [hlen, hts] at hsid; omega
    have hvs := variation_stepTot (val3 (b :: t)) hu_pos hu_ne1
    rw [← hstep_eq, hvar_w] at hvs
    exact ⟨hu_pos, by omega⟩
  · have hge := pow_le_val3 (b :: t) (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
    rw [hbt_len] at hge
    have hsub : m + 3 - 1 = m + 2 := by omega
    rwa [hsub] at hge
  · change (b + 3 * val3 t) % 3 ≠ 1
    rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [hab_eq]
    have hu_mod : val3 (b :: t) % 3 = b := by change (b + 3 * val3 t) % 3 = b; omega
    change a + 3 * val3 (b :: t) = 3 * val3 (b :: t) + (2 - val3 (b :: t) % 3)
    rw [hu_mod]
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma witnessEven_strictMono (m j1 j2 : ℕ) (hj1 : 1 ≤ j1) (hj12 : j1 < j2)
    (hj2m : 2 * j2 + 2 ≤ m) :
    val3 (witnessEven m j1) < val3 (witnessEven m j2) := by
  have hsplit : alt20 j2 = alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1 := by
    have h1 : j2 = (j2 - j1 - 1) + 1 + j1 := by omega
    conv_lhs => rw [h1, alt20_append, alt20_append]
    rfl
  dsimp only [witnessEven]
  rw [hsplit]
  have heq2 : altSuffix2 (m + 2 - 2 * j2) ++ [0] ++ (alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1) =
      ((altSuffix2 (m + 2 - 2 * j2) ++ [0] ++ alt20 (j2 - j1 - 1) ++ [0]) ++ [2]) ++ alt20 j1 := by
    simp [List.append_assoc]
  rw [heq2]
  apply val3_lt_of_append_last_lt
  · simp only [List.length_append, altSuffix2_length, alt20_length, List.length_cons, List.length_nil]
    omega
  · exact altSuffix2_lt _
  · omega

private lemma witnessOdd_strictMono (m j1 j2 : ℕ) (hj1 : 1 ≤ j1) (hj12 : j1 < j2)
    (hj2m : 2 * j2 + 2 ≤ m) :
    val3 (witnessOdd m j1) < val3 (witnessOdd m j2) := by
  have hsplit : alt20 j2 = alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1 := by
    have h1 : j2 = (j2 - j1 - 1) + 1 + j1 := by omega
    conv_lhs => rw [h1, alt20_append, alt20_append]
    rfl
  dsimp only [witnessOdd]
  rw [hsplit]
  have heq1 : altSuffix2 (m + 1 - 2 * j1) ++ [0] ++ alt20 j1 ++ [0, 1] =
      (altSuffix2 (m + 1 - 2 * j1) ++ [0]) ++ (alt20 j1 ++ [0, 1]) := by
    simp [List.append_assoc]
  have heq2 : altSuffix2 (m + 1 - 2 * j2) ++ [0] ++ (alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1) ++ [0, 1] =
      ((altSuffix2 (m + 1 - 2 * j2) ++ [0] ++ alt20 (j2 - j1 - 1) ++ [0]) ++ [2]) ++ (alt20 j1 ++ [0, 1]) := by
    simp [List.append_assoc]
  rw [heq1, heq2]
  apply val3_lt_of_append_last_lt
  · simp only [List.length_append, altSuffix2_length, alt20_length, List.length_cons, List.length_nil]
    omega
  · exact altSuffix2_lt _
  · omega

private lemma non_step_even_gt_witness (m j z : ℕ) (hj : 1 ≤ j) (hjm : 2 * j + 2 ≤ m)
    (hz : P (2 * m + 2) z) (hzge : 2 * 3 ^ (m + 2) ≤ z)
    (hnot : ∀ u, P (2 * m) u → 2 * 3 ^ (m + 1) ≤ u → u % 3 ≠ 1 → z ≠ stepTot u) :
    val3 (witnessEven m j) < z := by
  have hwprops := witnessEven_props m j hj hjm
  have hne := digits_three_ne_nil z hz.1
  have hgl := digits_three_getLast_pos z hz.1
  have hzlt : ∀ d ∈ Nat.digits 3 z, d ≤ 2 := fun d hd => by
    have := digits_three_lt z d hd; omega
  have hsid := slack_identity (Nat.digits 3 z) hzlt hne
  have hvar : listVar (Nat.digits 3 z) = 2 * m + 2 := hz.2
  have hlen_ge : m + 3 ≤ (Nat.digits 3 z).length := by
    by_contra hlt
    have hlt_pow := val3_lt_pow (Nat.digits 3 z) (digits_three_lt z)
    rw [val3_digits] at hlt_pow
    have hpow : 3 ^ (Nat.digits 3 z).length ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases Nat.lt_or_eq_of_le hlen_ge with hlen_gt | hlen_eq
  · have hw_lt : val3 (witnessEven m j) < 3 ^ (m + 3) := by
      have := val3_lt_pow (witnessEven m j) hwprops.2.1
      rwa [hwprops.1] at this
    have hz_ge := pow_le_val3 (Nat.digits 3 z) hne hgl
    rw [val3_digits] at hz_ge
    have hpow : 3 ^ (m + 3) ≤ 3 ^ ((Nat.digits 3 z).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hlen_eq' : (Nat.digits 3 z).length = m + 3 := hlen_eq.symm
    have hts2 : transSlack (Nat.digits 3 z) = 2 := by omega
    have hgl_le : (Nat.digits 3 z).getLast hne ≤ 2 := hzlt _ (List.getLast_mem hne)
    have hgl2 : (Nat.digits 3 z).getLast hne = 2 := by
      by_contra hne2
      have hgl1 : (Nat.digits 3 z).getLast hne = 1 := by omega
      have hlt2 := val3_lt_two_mul_pow (Nat.digits 3 z) (digits_three_lt z) hne hgl1
      rw [val3_digits, hlen_eq'] at hlt2
      have hsub : m + 3 - 1 = m + 2 := by omega
      rw [hsub] at hlt2
      omega
    rcases hdig : Nat.digits 3 z with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · rw [hdig] at hlen_eq'; simp at hlen_eq'
    · rw [hdig] at hlen_eq'; simp at hlen_eq'
    · rw [hdig] at hlen_eq'; simp at hlen_eq'
    · have ha : a ≤ 2 := hzlt a (by rw [hdig]; simp)
      have hb : b ≤ 2 := hzlt b (by rw [hdig]; simp)
      have hc : c ≤ 2 := hzlt c (by rw [hdig]; simp)
      have hpar := transSlack_parity (Nat.digits 3 z) hzlt hne
      rw [hts2, hgl2] at hpar
      have hhd_a : (Nat.digits 3 z).head hne = a := by simp [hdig]
      rw [hhd_a] at hpar
      have ha_ne1 : a ≠ 1 := by omega
      have hab_ne2 : (b - a) + (a - b) ≠ 2 := by
        intro hab2
        have hbt_gl : (b :: c :: t).getLast (List.cons_ne_nil _ _) = 2 := by
          have h1 : (a :: b :: c :: t).getLast (List.cons_ne_nil _ _) =
              (b :: c :: t).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
          simpa [hdig, h1] using hgl2
        have hu_pos : 0 < val3 (b :: c :: t) :=
          val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
        have hu_mod : val3 (b :: c :: t) % 3 = b := by change (b + 3 * val3 (c :: t)) % 3 = b; omega
        have hu_ne1 : val3 (b :: c :: t) % 3 ≠ 1 := by rw [hu_mod]; omega
        have hz_eq : z = stepTot (val3 (b :: c :: t)) := by
          have hv := val3_digits z
          rw [hdig] at hv
          change a + 3 * val3 (b :: c :: t) = z at hv
          unfold stepTot
          rw [hu_mod]; omega
        have hvs := variation_stepTot (val3 (b :: c :: t)) hu_pos hu_ne1
        rw [← hz_eq] at hvs
        have hzvar' : variation z = 2 * m + 2 := hz.2
        have hu_ge : 2 * 3 ^ (m + 1) ≤ val3 (b :: c :: t) := by
          have h := two_mul_pow_le_val3 (b :: c :: t) (List.cons_ne_nil _ _) hbt_gl
          have hblen : (b :: c :: t).length = m + 2 := by
            rw [hdig] at hlen_eq'; simp only [List.length_cons] at hlen_eq' ⊢; omega
          rw [hblen] at h
          have hsub : m + 2 - 1 = m + 1 := by omega
          rwa [hsub] at h
        exact hnot (val3 (b :: c :: t)) ⟨hu_pos, by omega⟩ hu_ge hu_ne1 hz_eq
      have hts_ct : transSlack (c :: t) = 0 := by
        rw [hdig] at hts2
        simp only [transSlack] at hts2
        omega
      have hct_gl : (c :: t).getLast (List.cons_ne_nil _ _) = 2 := by
        have h1 : (a :: b :: c :: t).getLast (List.cons_ne_nil _ _) =
            (c :: t).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
        simpa [hdig, h1] using hgl2
      have hct_eq := eq_altSuffix2_of_ts0 (c :: t)
        (fun x hx => hzlt x (by rw [hdig]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
        (List.cons_ne_nil _ _) hts_ct hct_gl
      have hct_len : (c :: t).length = m + 1 := by
        rw [hdig] at hlen_eq'; simp only [List.length_cons] at hlen_eq' ⊢; omega
      rw [hct_len] at hct_eq
      have hsplit2 := altSuffix2_split_alt20 (m + 1) j (by omega)
      have hdl : altSuffix2 (m + 1 - 2 * j) = (altSuffix2 (m + 1 - 2 * j)).dropLast ++ [2] := by
        have h := (dropLast_append_getLast (altSuffix2 (m + 1 - 2 * j))
          (altSuffix2_ne_nil _ (by omega))).symm
        rwa [altSuffix2_getLast _ (by omega)] at h
      rw [← val3_digits z, hdig, hct_eq, hsplit2, hdl]
      dsimp only [witnessEven]
      have heq2 : a :: b :: (((altSuffix2 (m + 1 - 2 * j)).dropLast ++ [2]) ++ alt20 j) =
          ((a :: b :: (altSuffix2 (m + 1 - 2 * j)).dropLast) ++ [2]) ++ alt20 j := by
        simp [List.append_assoc]
      rw [heq2]
      apply val3_lt_of_append_last_lt
      · simp only [List.length_cons, List.length_dropLast, altSuffix2_length]; omega
      · exact altSuffix2_lt _
      · omega

private lemma non_step_odd_gt_witness (m j z : ℕ) (hj : 1 ≤ j) (hjm : 2 * j + 2 ≤ m)
    (hz : P (2 * m + 3) z) (hzge : 3 ^ (m + 3) ≤ z)
    (hnot : ∀ u, P (2 * m + 1) u → 3 ^ (m + 2) ≤ u → u % 3 ≠ 1 → z ≠ stepTot u) :
    val3 (witnessOdd m j) < z := by
  have hwprops := witnessOdd_props m j hj hjm
  have hne := digits_three_ne_nil z hz.1
  have hgl := digits_three_getLast_pos z hz.1
  have hzlt : ∀ d ∈ Nat.digits 3 z, d ≤ 2 := fun d hd => by
    have := digits_three_lt z d hd; omega
  have hsid := slack_identity (Nat.digits 3 z) hzlt hne
  have hvar : listVar (Nat.digits 3 z) = 2 * m + 3 := hz.2
  have hlen_ge : m + 4 ≤ (Nat.digits 3 z).length := by
    by_contra hlt
    have hlt_pow := val3_lt_pow (Nat.digits 3 z) (digits_three_lt z)
    rw [val3_digits] at hlt_pow
    have hpow : 3 ^ (Nat.digits 3 z).length ≤ 3 ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases Nat.lt_or_eq_of_le hlen_ge with hlen_gt | hlen_eq
  · have hw_lt : val3 (witnessOdd m j) < 3 ^ (m + 4) := by
      have := val3_lt_pow (witnessOdd m j) hwprops.2.1
      rwa [hwprops.1] at this
    have hz_ge := pow_le_val3 (Nat.digits 3 z) hne hgl
    rw [val3_digits] at hz_ge
    have hpow : 3 ^ (m + 4) ≤ 3 ^ ((Nat.digits 3 z).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hlen_eq' : (Nat.digits 3 z).length = m + 4 := hlen_eq.symm
    have hts3 : transSlack (Nat.digits 3 z) = 3 := by omega
    have hgl_le : (Nat.digits 3 z).getLast hne ≤ 2 := hzlt _ (List.getLast_mem hne)
    by_cases hgl2 : (Nat.digits 3 z).getLast hne = 2
    · have hw_lt : val3 (witnessOdd m j) < 2 * 3 ^ (m + 3) := by
        have h := val3_lt_two_mul_pow (witnessOdd m j) hwprops.2.1
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hwprops.2.2.1
        rw [hwprops.1] at h
        have hsub : m + 4 - 1 = m + 3 := by omega
        rwa [hsub] at h
      have hz_ge := two_mul_pow_le_val3 (Nat.digits 3 z) hne hgl2
      rw [val3_digits, hlen_eq'] at hz_ge
      have hsub : m + 4 - 1 = m + 3 := by omega
      rw [hsub] at hz_ge
      omega
    · have hgl1 : (Nat.digits 3 z).getLast hne = 1 := by omega
      rcases hdig : Nat.digits 3 z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      · rw [hdig] at hlen_eq'; simp at hlen_eq'
      · rw [hdig] at hlen_eq'; simp at hlen_eq'
      · rw [hdig] at hlen_eq'; simp at hlen_eq'
      · rw [hdig] at hlen_eq'; simp at hlen_eq'
      · have ha : a ≤ 2 := hzlt a (by rw [hdig]; simp)
        have hb : b ≤ 2 := hzlt b (by rw [hdig]; simp)
        have hc : c ≤ 2 := hzlt c (by rw [hdig]; simp)
        have hpar := transSlack_parity (Nat.digits 3 z) hzlt hne
        rw [hts3, hgl1] at hpar
        have hhd_a : (Nat.digits 3 z).head hne = a := by simp [hdig]
        rw [hhd_a] at hpar
        have ha_ne1 : a ≠ 1 := by omega
        have hab_ne2 : (b - a) + (a - b) ≠ 2 := by
          intro hab2
          have hbt_gl : (b :: c :: d :: t).getLast (List.cons_ne_nil _ _) = 1 := by
            have h1 : (a :: b :: c :: d :: t).getLast (List.cons_ne_nil _ _) =
                (b :: c :: d :: t).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
            simpa [hdig, h1] using hgl1
          have hu_pos : 0 < val3 (b :: c :: d :: t) :=
            val3_pos_of_ne_nil _ (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
          have hu_mod : val3 (b :: c :: d :: t) % 3 = b := by
            change (b + 3 * val3 (c :: d :: t)) % 3 = b; omega
          have hu_ne1 : val3 (b :: c :: d :: t) % 3 ≠ 1 := by rw [hu_mod]; omega
          have hz_eq : z = stepTot (val3 (b :: c :: d :: t)) := by
            have hv := val3_digits z
            rw [hdig] at hv
            change a + 3 * val3 (b :: c :: d :: t) = z at hv
            unfold stepTot
            rw [hu_mod]; omega
          have hvs := variation_stepTot (val3 (b :: c :: d :: t)) hu_pos hu_ne1
          rw [← hz_eq] at hvs
          have hzvar' : variation z = 2 * m + 3 := hz.2
          have hu_ge : 3 ^ (m + 2) ≤ val3 (b :: c :: d :: t) := by
            have h := pow_le_val3 (b :: c :: d :: t) (List.cons_ne_nil _ _) (by rw [hbt_gl]; omega)
            have hblen : (b :: c :: d :: t).length = m + 3 := by
              rw [hdig] at hlen_eq'; simp only [List.length_cons] at hlen_eq' ⊢; omega
            rw [hblen] at h
            have hsub : m + 3 - 1 = m + 2 := by omega
            rwa [hsub] at h
          exact hnot (val3 (b :: c :: d :: t)) ⟨hu_pos, by omega⟩ hu_ge hu_ne1 hz_eq
        have hts_ct_le : transSlack (c :: d :: t) ≤ 1 := by
          have hts_eq : transSlack (a :: b :: c :: d :: t) =
              (2 - ((b - a) + (a - b))) + (2 - ((c - b) + (b - c))) + transSlack (c :: d :: t) := by
            change (2 - ((b - a) + (a - b))) +
              ((2 - ((c - b) + (b - c))) + transSlack (c :: d :: t)) = _
            omega
          rw [hdig, hts_eq] at hts3
          omega
        have hct_gl : (c :: d :: t).getLast (List.cons_ne_nil _ _) = 1 := by
          have h1 : (a :: b :: c :: d :: t).getLast (List.cons_ne_nil _ _) =
              (c :: d :: t).getLast (List.cons_ne_nil _ _) := by
            rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
          simpa [hdig, h1] using hgl1
        have hct_lt : ∀ x ∈ c :: d :: t, x ≤ 2 := fun x hx =>
          hzlt x (by rw [hdig]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
        have hts_ct_ne0 : transSlack (c :: d :: t) ≠ 0 := fun h0 =>
          ts0_ne_one_mem (c :: d :: t) hct_lt (by simp) h0 _ (List.getLast_mem (List.cons_ne_nil _ _)) hct_gl
        have hts_ct1 : transSlack (c :: d :: t) = 1 := by omega
        have hclass := transSlack_eq_one_imp (c :: d :: t) hct_lt (by simp) hts_ct1
        have hct_len : (c :: d :: t).length - 1 = m + 1 := by
          rw [hdig] at hlen_eq'; simp only [List.length_cons] at hlen_eq' ⊢; omega
        rw [hct_len] at hclass
        rcases hclass with h0 | h2 | h10 | h12
        · have hsplit0 := altSuffix0_split_alt20 (m + 1) j (by omega)
          have hdl : altSuffix2 (m + 1 - 2 * j - 1) =
              (altSuffix2 (m + 1 - 2 * j - 1)).dropLast ++ [2] := by
            have h := (dropLast_append_getLast (altSuffix2 (m + 1 - 2 * j - 1))
              (altSuffix2_ne_nil _ (by omega))).symm
            rwa [altSuffix2_getLast _ (by omega)] at h
          rw [← val3_digits z, hdig, h0, hsplit0, hdl]
          dsimp only [witnessOdd]
          have heq1 : altSuffix2 (m + 1 - 2 * j) ++ [0] ++ alt20 j ++ [0, 1] =
              (altSuffix2 (m + 1 - 2 * j) ++ [0]) ++ (alt20 j ++ [0, 1]) := by
            simp [List.append_assoc]
          have heq2 : a :: b :: ((((altSuffix2 (m + 1 - 2 * j - 1)).dropLast ++ [2]) ++ alt20 j ++ [0]) ++ [1]) =
              ((a :: b :: (altSuffix2 (m + 1 - 2 * j - 1)).dropLast) ++ [2]) ++ (alt20 j ++ [0, 1]) := by
            simp [List.append_assoc]
          rw [heq1, heq2]
          apply val3_lt_of_append_last_lt
          · simp only [List.length_cons, List.length_dropLast, altSuffix2_length]; omega
          · exact altSuffix2_lt _
          · omega
        · have hdl : altSuffix2 (m + 1) = (altSuffix2 (m + 1)).dropLast ++ [2] := by
            have h := (dropLast_append_getLast (altSuffix2 (m + 1))
              (altSuffix2_ne_nil _ (by omega))).symm
            rwa [altSuffix2_getLast _ (by omega)] at h
          rw [← val3_digits z, hdig, h2, hdl]
          dsimp only [witnessOdd]
          have heq1 : altSuffix2 (m + 1 - 2 * j) ++ [0] ++ alt20 j ++ [0, 1] =
              ((altSuffix2 (m + 1 - 2 * j) ++ [0] ++ alt20 j) ++ [0]) ++ [1] := by
            simp [List.append_assoc]
          have heq2 : a :: b :: (((altSuffix2 (m + 1)).dropLast ++ [2]) ++ [1]) =
              ((a :: b :: (altSuffix2 (m + 1)).dropLast) ++ [2]) ++ [1] := by
            simp [List.append_assoc]
          rw [heq1, heq2]
          apply val3_lt_of_append_last_lt
          · simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_dropLast, altSuffix2_length, alt20_length]
            omega
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | rfl) | h2
            · exact altSuffix2_lt _ x h1
            · omega
            · exact alt20_lt _ x h2
          · omega
        · exfalso
          have hgl0 : (1 :: altSuffix0 (m + 1)).getLast (List.cons_ne_nil _ _) = 0 := by
            rw [List.getLast_cons (altSuffix0_ne_nil (m + 1) (by omega)),
              altSuffix0_getLast (m + 1) (by omega)]
          have : (c :: d :: t).getLast (List.cons_ne_nil _ _) = 0 := by simpa [h10] using hgl0
          omega
        · exfalso
          have hgl2' : (1 :: altSuffix2 (m + 1)).getLast (List.cons_ne_nil _ _) = 2 := by
            rw [List.getLast_cons (altSuffix2_ne_nil (m + 1) (by omega)),
              altSuffix2_getLast (m + 1) (by omega)]
          have : (c :: d :: t).getLast (List.cons_ne_nil _ _) = 2 := by simpa [h12] using hgl2'
          omega

private lemma range'_append_one (s n : ℕ) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    conv_lhs => rw [List.range']
    conv_rhs => rw [List.range']
    rw [ih (s + 1), List.cons_append]
    have : s + 1 + n = s + (n + 1) := by omega
    rw [this]

private lemma range_split (x B : ℕ) (h : x < B) :
    List.range B = List.range x ++ (x :: List.range' (x + 1) (B - (x + 1))) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · rw [List.range_succ, ih hlt]
      have hsub : B + 1 - (x + 1) = (B - (x + 1)) + 1 := by omega
      rw [hsub, range'_append_one]
      have hadd : x + 1 + (B - (x + 1)) = B := by omega
      rw [hadd, List.append_assoc, List.cons_append]
    · rw [List.range_succ]
      have hsub : x + 1 - (x + 1) = 0 := by omega
      rw [hsub, List.range']

private lemma range_split_le (A B : ℕ) (h : A ≤ B) :
    List.range B = List.range A ++ List.range' A (B - A) := by
  induction B with
  | zero =>
    have : A = 0 := by omega
    subst this; rfl
  | succ B ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hle : A ≤ B := by omega
      rw [List.range_succ, ih hle]
      have hsub : B + 1 - A = (B - A) + 1 := by omega
      rw [hsub, range'_append_one]
      have hadd : A + (B - A) = B := by omega
      rw [hadd, List.append_assoc]
    · simp [List.range']

private lemma filter_range_length_ge_of_inj {B n : ℕ} (f : ℕ → ℕ) (p : ℕ → Bool)
    (hf_mono : ∀ i j, i < j → j < n → f i < f j)
    (hf_lt : ∀ i, i < n → f i < B)
    (hf_p : ∀ i, i < n → p (f i) = true) :
    n ≤ ((List.range B).filter p).length := by
  induction n generalizing B with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hf_last_lt : f n < B := hf_lt n (Nat.lt_succ_self n)
    have hsplit := range_split (f n) B hf_last_lt
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons, hf_p n (Nat.lt_succ_self n)]
    simp only [↓reduceIte, List.length_cons]
    have hih := ih (B := f n) (fun i j hij hjn => hf_mono i j hij (by omega))
      (fun i hi => hf_mono i n hi (Nat.lt_succ_self n))
      (fun i hi => hf_p i (by omega))
    omega

private lemma filter_range_three {B a b c : ℕ} (p : ℕ → Bool)
    (hab : a < b) (hbc : b < c) (hcB : c < B)
    (hiff : ∀ y, y < B → (p y = true ↔ y = a ∨ y = b ∨ y = c)) :
    ((List.range B).filter p).length = 3 := by
  have hsub : ∀ z, z ∈ (List.range B).filter p ↔ z ∈ [a, b, c] := by
    intro z
    simp only [List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hzlt, hzp⟩; exact (hiff z hzlt).mp hzp
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, (hiff z (by omega)).mpr (Or.inl rfl)⟩
      · exact ⟨by omega, (hiff z (by omega)).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hcB, (hiff z hcB).mpr (Or.inr (Or.inr rfl))⟩
  have hnd1 : ((List.range B).filter p).Nodup := List.Pairwise.filter _ List.nodup_range
  have hnd2 : ([a, b, c] : List ℕ).Nodup := by simp; omega
  have h1 := List.Nodup.length_le_of_subset hnd1 (fun z hz => (hsub z).mp hz)
  have h2 := List.Nodup.length_le_of_subset hnd2 (fun z hz => (hsub z).mpr hz)
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

private lemma isEntry_small_three {B r a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hcB : c < B)
    (hiff : ∀ y, y < B → (P r y ↔ y = a ∨ y = b ∨ y = c)) :
    IsEntry r 0 a ∧ IsEntry r 1 b ∧ IsEntry r 2 c := by
  have hPa := (hiff a (by omega)).mpr (Or.inl rfl)
  have hPb := (hiff b (by omega)).mpr (Or.inr (Or.inl rfl))
  have hPc := (hiff c hcB).mpr (Or.inr (Or.inr rfl))
  have hcnt0 : ((List.range a).filter (decP r)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y hy
    have hylt : y < a := List.mem_range.mp hy
    simp only [decP, decide_eq_true_eq]
    intro hPy
    rcases (hiff y (by omega)).mp hPy with rfl | rfl | rfl <;> omega
  have hcnt1 : ((List.range b).filter (decP r)).length = 1 := by
    have hsub : ∀ z, z ∈ (List.range b).filter (decP r) ↔ z ∈ [a] := by
      intro z
      simp only [List.mem_filter, List.mem_range, decP, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨hzlt, hPz⟩
        rcases (hiff z (by omega)).mp hPz with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      · rintro rfl; exact ⟨hab, hPa⟩
    have hnd1 : ((List.range b).filter (decP r)).Nodup := List.Pairwise.filter _ List.nodup_range
    have hnd2 : ([a] : List ℕ).Nodup := by simp
    have h1 := List.Nodup.length_le_of_subset hnd1 (fun z hz => (hsub z).mp hz)
    have h2 := List.Nodup.length_le_of_subset hnd2 (fun z hz => (hsub z).mpr hz)
    simp only [List.length_cons, List.length_nil] at h1 h2; omega
  have hcnt2 : ((List.range c).filter (decP r)).length = 2 := by
    have hsub : ∀ z, z ∈ (List.range c).filter (decP r) ↔ z ∈ [a, b] := by
      intro z
      simp only [List.mem_filter, List.mem_range, decP, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hzlt, hPz⟩
        rcases (hiff z (by omega)).mp hPz with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, hPa⟩
        · exact ⟨hbc, hPb⟩
    have hnd1 : ((List.range c).filter (decP r)).Nodup := List.Pairwise.filter _ List.nodup_range
    have hnd2 : ([a, b] : List ℕ).Nodup := by simp; omega
    have h1 := List.Nodup.length_le_of_subset hnd1 (fun z hz => (hsub z).mp hz)
    have h2 := List.Nodup.length_le_of_subset hnd2 (fun z hz => (hsub z).mpr hz)
    simp only [List.length_cons, List.length_nil] at h1 h2; omega
  exact ⟨⟨hPa.1, hPa.2, hcnt0⟩, ⟨hPb.1, hPb.2, hcnt1⟩, ⟨hPc.1, hPc.2, hcnt2⟩⟩

private lemma filter_range'_map_eq {A B x y : ℕ} {r : ℕ}
    (hAx : A ≤ x) (hBy : B ≤ y)
    (hstep_in : ∀ u, A ≤ u → u < x → P r u → u % 3 ≠ 1 ∧ B ≤ stepTot u ∧ stepTot u < y)
    (hsurj : ∀ z, B ≤ z → z < y → P (r + 2) z → ∃ u, A ≤ u ∧ u < x ∧ P r u ∧ z = stepTot u) :
    ((List.range' B (y - B)).filter (decP (r + 2))).length =
    ((List.range' A (x - A)).filter (decP r)).length := by
  have hsub : ∀ z, z ∈ (List.range' B (y - B)).filter (decP (r + 2)) ↔
      z ∈ ((List.range' A (x - A)).filter (decP r)).map stepTot := by
    intro z
    simp only [List.mem_filter, List.mem_range'_1, decP, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨⟨hzge, hzlt⟩, hPz⟩
      obtain ⟨u, huge, hult, hPu, rfl⟩ := hsurj z hzge (by omega) hPz
      exact ⟨u, ⟨⟨huge, by omega⟩, hPu⟩, rfl⟩
    · rintro ⟨u, ⟨⟨huge, hult⟩, hPu⟩, rfl⟩
      obtain ⟨hne1, hgeB, hlty⟩ := hstep_in u huge (by omega) hPu
      refine ⟨⟨hgeB, by omega⟩, by unfold stepTot; omega, ?_⟩
      rw [variation_stepTot u hPu.1 hne1, hPu.2]
  have hnd_r' : ∀ s n, (List.range' s n).Nodup := fun s n =>
    (List.pairwise_lt_range').imp (fun h => Nat.ne_of_lt h)
  have hnd1 : ((List.range' B (y - B)).filter (decP (r + 2))).Nodup :=
    List.Pairwise.filter _ (hnd_r' B (y - B))
  have hnd2 : (((List.range' A (x - A)).filter (decP r)).map stepTot).Nodup :=
    List.Pairwise.map stepTot
      (fun a b h => by
        intro heq
        rcases Nat.lt_or_gt_of_ne h with hlt | hgt
        · exact Nat.ne_of_lt (stepTot_strictMono hlt) heq
        · exact Nat.ne_of_gt (stepTot_strictMono hgt) heq)
      (List.Pairwise.filter _ (hnd_r' A (x - A)))
  have h1 := List.Nodup.length_le_of_subset hnd1 (fun z hz => (hsub z).mp hz)
  have h2 := List.Nodup.length_le_of_subset hnd2 (fun z hz => (hsub z).mpr hz)
  rw [List.length_map] at h1 h2
  omega

private lemma isEntry_step_even (m k x : ℕ) (hk : 3 ≤ k) (hm : 2 * k + 6 ≤ m)
    (hx : IsEntry (2 * m) k x) :
    x % 3 ≠ 1 ∧ IsEntry (2 * m + 2) k (stepTot x) := by
  have hev := even_small_props m (by omega)
  have hev2 := even_small_props (m + 1) (by omega)
  have hcnt_small : ((List.range (2 * 3 ^ (m + 1))).filter (decP (2 * m))).length = 3 :=
    filter_range_three (decP (2 * m)) hev.2.2.2.1 hev.2.2.2.2.1 hev.2.2.2.2.2
      (fun y hy => by simp only [decP, decide_eq_true_eq]; exact even_small_iff m y (by omega) hy)
  have hcnt_small2 : ((List.range (2 * 3 ^ (m + 2))).filter (decP (2 * m + 2))).length = 3 :=
    filter_range_three (decP (2 * m + 2)) hev2.2.2.2.1 hev2.2.2.2.2.1 hev2.2.2.2.2.2
      (fun y hy => by
        simp only [decP, decide_eq_true_eq]
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [← this]; exact even_small_iff (m + 1) y (by omega) hy)
  have hx_ge : 2 * 3 ^ (m + 1) ≤ x := by
    by_contra hlt
    have hsplit := range_split_le x (2 * 3 ^ (m + 1)) (by omega)
    have hlen : ((List.range x).filter (decP (2 * m))).length = k := hx.2.2
    rw [hsplit, List.filter_append, List.length_append] at hcnt_small
    have hpx : decP (2 * m) x = true := by simp only [decP, decide_eq_true_eq]; exact ⟨hx.1, hx.2.1⟩
    have hmem : x ∈ (List.range' x (2 * 3 ^ (m + 1) - x)).filter (decP (2 * m)) := by
      simp [List.mem_filter, List.mem_range', hpx]; omega
    have hpos : 0 < ((List.range' x (2 * 3 ^ (m + 1) - x)).filter (decP (2 * m))).length :=
      List.length_pos_of_mem hmem
    omega
  have hx_lt_pow : x < 3 ^ (m + 2) := by
    by_contra hge
    let f : ℕ → ℕ := fun i => val3 (witnessEven m (i + 1)) / 3
    have hf_spec : ∀ i, i < k + 1 → ∃ u, P (2 * m) u ∧ 2 * 3 ^ (m + 1) ≤ u ∧
        u % 3 ≠ 1 ∧ val3 (witnessEven m (i + 1)) = stepTot u := fun i hi =>
      (witnessEven_props m (i + 1) (by omega) (by omega)).2.2.2.2
    have hf_eq : ∀ i, i < k + 1 → P (2 * m) (f i) ∧ stepTot (f i) = val3 (witnessEven m (i + 1)) := by
      intro i hi
      obtain ⟨u, hPu, _, _, hwu⟩ := hf_spec i hi
      have hfu : f i = u := by dsimp only [f]; rw [hwu]; unfold stepTot; omega
      rw [hfu]; exact ⟨hPu, hwu.symm⟩
    have hf_mono : ∀ i j, i < j → j < k + 1 → f i < f j := by
      intro i j hij hjk
      have h1 := (hf_eq i (by omega)).2
      have h2 := (hf_eq j hjk).2
      have hlt := witnessEven_strictMono m (i + 1) (j + 1) (by omega) (by omega) (by omega)
      unfold stepTot at h1 h2; omega
    have hf_lt : ∀ i, i < k + 1 → f i < x := by
      intro i hi
      have h1 := (hf_eq i hi).2
      have hw := witnessEven_props m (i + 1) (by omega) (by omega)
      have hwlt : val3 (witnessEven m (i + 1)) < 3 ^ (m + 3) := by
        have := val3_lt_pow (witnessEven m (i + 1)) hw.2.1; rwa [hw.1] at this
      have h3 : 3 ^ (m + 3) = 3 ^ (m + 2) * 3 := Nat.pow_succ 3 (m + 2)
      unfold stepTot at h1; omega
    have hge_cnt := filter_range_length_ge_of_inj f (decP (2 * m)) hf_mono hf_lt
      (fun i hi => by simp only [decP, decide_eq_true_eq]; exact (hf_eq i hi).1)
    have hlen : ((List.range x).filter (decP (2 * m))).length = k := hx.2.2
    omega
  have hu_ne1 : ∀ u, 2 * 3 ^ (m + 1) ≤ u → u < 3 ^ (m + 2) → P (2 * m) u → u % 3 ≠ 1 := by
    intro u huge hult hPu
    have hne := digits_three_ne_nil u hPu.1
    have hgl := digits_three_getLast_pos u hPu.1
    have hlt : ∀ d ∈ Nat.digits 3 u, d ≤ 2 := fun d hd => by
      have := digits_three_lt u d hd; omega
    have hlen_eq : (Nat.digits 3 u).length = m + 2 := by
      have h1 : m + 2 ≤ (Nat.digits 3 u).length := by
        by_contra hlt'
        have hp := val3_lt_pow (Nat.digits 3 u) (digits_three_lt u)
        rw [val3_digits] at hp
        have hpow : 3 ^ (Nat.digits 3 u).length ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : (Nat.digits 3 u).length ≤ m + 2 := by
        by_contra hgt'
        have hp := pow_le_val3 (Nat.digits 3 u) hne hgl
        rw [val3_digits] at hp
        have hpow : 3 ^ (m + 2) ≤ 3 ^ ((Nat.digits 3 u).length - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have hgl2 : (Nat.digits 3 u).getLast hne = 2 := by
      have hgl_le : (Nat.digits 3 u).getLast hne ≤ 2 := hlt _ (List.getLast_mem hne)
      by_contra hne2
      have hgl1 : (Nat.digits 3 u).getLast hne = 1 := by omega
      have h := val3_lt_two_mul_pow (Nat.digits 3 u) (digits_three_lt u) hne hgl1
      rw [val3_digits, hlen_eq] at h
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at h; omega
    have hsid := slack_identity (Nat.digits 3 u) hlt hne
    have hvar : listVar (Nat.digits 3 u) = 2 * m := hPu.2
    have hts2 : transSlack (Nat.digits 3 u) = 2 := by omega
    have hpar := transSlack_parity (Nat.digits 3 u) hlt hne
    rw [hts2, hgl2] at hpar
    have hhd : (Nat.digits 3 u).head hne = u % 3 := by
      have heq := digits_three_eq u hPu.1
      simpa [heq]
    rw [hhd] at hpar
    omega
  have hx_ne1 : x % 3 ≠ 1 := hu_ne1 x hx_ge hx_lt_pow ⟨hx.1, hx.2.1⟩
  refine ⟨hx_ne1, by unfold stepTot; omega, ?_, ?_⟩
  · rw [variation_stepTot x hx.1 hx_ne1, hx.2.1]
  · change ((List.range (stepTot x)).filter (decP (2 * m + 2))).length = k
    have hstep_ge : 2 * 3 ^ (m + 2) ≤ stepTot x := by
      have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := Nat.pow_succ 3 (m + 1)
      unfold stepTot; omega
    rw [range_split_le (2 * 3 ^ (m + 2)) (stepTot x) hstep_ge,
      List.filter_append, List.length_append, hcnt_small2]
    have hxl : ((List.range x).filter (decP (2 * m))).length = k := hx.2.2
    rw [range_split_le (2 * 3 ^ (m + 1)) x hx_ge,
      List.filter_append, List.length_append, hcnt_small] at hxl
    have heq_tail := filter_range'_map_eq (r := 2 * m) hx_ge hstep_ge
      (fun u huge hult hPu => by
        have hne1 := hu_ne1 u huge (by omega) hPu
        have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := Nat.pow_succ 3 (m + 1)
        refine ⟨hne1, ?_, stepTot_strictMono hult⟩
        unfold stepTot; omega)
      (fun z hzge hzlt hPz => by
        by_contra hnone
        have hnot : ∀ u, P (2 * m) u → 2 * 3 ^ (m + 1) ≤ u → u % 3 ≠ 1 → z ≠ stepTot u := by
          intro u hPu huge _ hzu
          apply hnone
          have hult : u < x := by rw [hzu] at hzlt; unfold stepTot at hzlt; omega
          exact ⟨u, huge, hult, hPu, hzu⟩
        let f : ℕ → ℕ := fun i => val3 (witnessEven m (i + 1)) / 3
        have hf_eq : ∀ i, i < k + 1 → P (2 * m) (f i) ∧ stepTot (f i) = val3 (witnessEven m (i + 1)) := by
          intro i hi
          obtain ⟨u, hPu, _, _, hwu⟩ := (witnessEven_props m (i + 1) (by omega) (by omega)).2.2.2.2
          have hfu : f i = u := by dsimp only [f]; rw [hwu]; unfold stepTot; omega
          rw [hfu]; exact ⟨hPu, hwu.symm⟩
        have hf_mono : ∀ i j, i < j → j < k + 1 → f i < f j := by
          intro i j hij hjk
          have h1 := (hf_eq i (by omega)).2
          have h2 := (hf_eq j hjk).2
          have hlt := witnessEven_strictMono m (i + 1) (j + 1) (by omega) (by omega) (by omega)
          unfold stepTot at h1 h2; omega
        have hf_lt : ∀ i, i < k + 1 → f i < x := by
          intro i hi
          have h1 := (hf_eq i hi).2
          have hlt := non_step_even_gt_witness m (i + 1) z (by omega) (by omega) hPz hzge hnot
          unfold stepTot at h1 hzlt; omega
        have hge_cnt := filter_range_length_ge_of_inj f (decP (2 * m)) hf_mono hf_lt
          (fun i hi => by simp only [decP, decide_eq_true_eq]; exact (hf_eq i hi).1)
        have hlen : ((List.range x).filter (decP (2 * m))).length = k := hx.2.2
        omega)
    rw [heq_tail]; omega

private lemma isEntry_step_odd (m k x : ℕ) (hk : 3 ≤ k) (hm : 2 * k + 6 ≤ m)
    (hx : IsEntry (2 * m + 1) k x) :
    x % 3 ≠ 1 ∧ IsEntry (2 * m + 3) k (stepTot x) := by
  have hodd := odd_small_props m (by omega)
  have hodd2 := odd_small_props (m + 1) (by omega)
  have hcnt_small : ((List.range (3 ^ (m + 2))).filter (decP (2 * m + 1))).length = 3 :=
    filter_range_three (decP (2 * m + 1)) hodd.2.2.2.1 hodd.2.2.2.2.1 hodd.2.2.2.2.2
      (fun y hy => by simp only [decP, decide_eq_true_eq]; exact odd_small_iff m y (by omega) hy)
  have hcnt_small2 : ((List.range (3 ^ (m + 3))).filter (decP (2 * m + 3))).length = 3 :=
    filter_range_three (decP (2 * m + 3)) hodd2.2.2.2.1 hodd2.2.2.2.2.1 hodd2.2.2.2.2.2
      (fun y hy => by
        simp only [decP, decide_eq_true_eq]
        have : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        rw [← this]; exact odd_small_iff (m + 1) y (by omega) hy)
  have hx_ge : 3 ^ (m + 2) ≤ x := by
    by_contra hlt
    have hsplit := range_split_le x (3 ^ (m + 2)) (by omega)
    have hlen : ((List.range x).filter (decP (2 * m + 1))).length = k := hx.2.2
    rw [hsplit, List.filter_append, List.length_append] at hcnt_small
    have hpx : decP (2 * m + 1) x = true := by simp only [decP, decide_eq_true_eq]; exact ⟨hx.1, hx.2.1⟩
    have hmem : x ∈ (List.range' x (3 ^ (m + 2) - x)).filter (decP (2 * m + 1)) := by
      simp [List.mem_filter, List.mem_range', hpx]; omega
    have hpos : 0 < ((List.range' x (3 ^ (m + 2) - x)).filter (decP (2 * m + 1))).length :=
      List.length_pos_of_mem hmem
    omega
  have hx_lt_two : x < 2 * 3 ^ (m + 2) := by
    by_contra hge
    let f : ℕ → ℕ := fun i => val3 (witnessOdd m (i + 1)) / 3
    have hf_eq : ∀ i, i < k + 1 → P (2 * m + 1) (f i) ∧ stepTot (f i) = val3 (witnessOdd m (i + 1)) := by
      intro i hi
      obtain ⟨u, hPu, _, _, hwu⟩ := (witnessOdd_props m (i + 1) (by omega) (by omega)).2.2.2.2
      have hfu : f i = u := by dsimp only [f]; rw [hwu]; unfold stepTot; omega
      rw [hfu]; exact ⟨hPu, hwu.symm⟩
    have hf_mono : ∀ i j, i < j → j < k + 1 → f i < f j := by
      intro i j hij hjk
      have h1 := (hf_eq i (by omega)).2
      have h2 := (hf_eq j hjk).2
      have hlt := witnessOdd_strictMono m (i + 1) (j + 1) (by omega) (by omega) (by omega)
      unfold stepTot at h1 h2; omega
    have hf_lt : ∀ i, i < k + 1 → f i < x := by
      intro i hi
      have h1 := (hf_eq i hi).2
      have hw := witnessOdd_props m (i + 1) (by omega) (by omega)
      have hwlt : val3 (witnessOdd m (i + 1)) < 2 * 3 ^ (m + 3) := by
        have h := val3_lt_two_mul_pow (witnessOdd m (i + 1)) hw.2.1
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hw.2.2.1
        rw [hw.1] at h
        have hsub : m + 4 - 1 = m + 3 := by omega
        rwa [hsub] at h
      have h3 : 3 ^ (m + 3) = 3 ^ (m + 2) * 3 := Nat.pow_succ 3 (m + 2)
      unfold stepTot at h1; omega
    have hge_cnt := filter_range_length_ge_of_inj f (decP (2 * m + 1)) hf_mono hf_lt
      (fun i hi => by simp only [decP, decide_eq_true_eq]; exact (hf_eq i hi).1)
    have hlen : ((List.range x).filter (decP (2 * m + 1))).length = k := hx.2.2
    omega
  have hu_ne1 : ∀ u, 3 ^ (m + 2) ≤ u → u < 2 * 3 ^ (m + 2) → P (2 * m + 1) u → u % 3 ≠ 1 := by
    intro u huge hult hPu
    have hne := digits_three_ne_nil u hPu.1
    have hgl := digits_three_getLast_pos u hPu.1
    have hlt : ∀ d ∈ Nat.digits 3 u, d ≤ 2 := fun d hd => by
      have := digits_three_lt u d hd; omega
    have hlen_eq : (Nat.digits 3 u).length = m + 3 := by
      have h1 : m + 3 ≤ (Nat.digits 3 u).length := by
        by_contra hlt'
        have hp := val3_lt_pow (Nat.digits 3 u) (digits_three_lt u)
        rw [val3_digits] at hp
        have hpow : 3 ^ (Nat.digits 3 u).length ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : (Nat.digits 3 u).length ≤ m + 3 := by
        by_contra hgt'
        have hp := pow_le_val3 (Nat.digits 3 u) hne hgl
        rw [val3_digits] at hp
        have hpow : 3 ^ (m + 3) ≤ 3 ^ ((Nat.digits 3 u).length - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h23 : 2 * 3 ^ (m + 2) ≤ 3 ^ (m + 3) := by
          rw [Nat.pow_succ]
          have hmul := Nat.mul_le_mul_left (3 ^ (m + 2)) (show 2 ≤ 3 by omega)
          rwa [Nat.mul_comm (3 ^ (m + 2)) 2] at hmul
        omega
      omega
    have hgl1 : (Nat.digits 3 u).getLast hne = 1 := by
      have hgl_le : (Nat.digits 3 u).getLast hne ≤ 2 := hlt _ (List.getLast_mem hne)
      by_contra hne1
      have hgl2 : (Nat.digits 3 u).getLast hne = 2 := by omega
      have h := two_mul_pow_le_val3 (Nat.digits 3 u) hne hgl2
      rw [val3_digits, hlen_eq] at h
      have hsub : m + 3 - 1 = m + 2 := by omega
      rw [hsub] at h; omega
    have hsid := slack_identity (Nat.digits 3 u) hlt hne
    have hvar : listVar (Nat.digits 3 u) = 2 * m + 1 := hPu.2
    have hts3 : transSlack (Nat.digits 3 u) = 3 := by omega
    have hpar := transSlack_parity (Nat.digits 3 u) hlt hne
    rw [hts3, hgl1] at hpar
    have hhd : (Nat.digits 3 u).head hne = u % 3 := by
      have heq := digits_three_eq u hPu.1
      simpa [heq]
    rw [hhd] at hpar
    omega
  have hx_ne1 : x % 3 ≠ 1 := hu_ne1 x hx_ge hx_lt_two ⟨hx.1, hx.2.1⟩
  refine ⟨hx_ne1, by unfold stepTot; omega, ?_, ?_⟩
  · rw [variation_stepTot x hx.1 hx_ne1, hx.2.1]
  · change ((List.range (stepTot x)).filter (decP (2 * m + 3))).length = k
    have hstep_ge : 3 ^ (m + 3) ≤ stepTot x := by
      have hpow : 3 ^ (m + 3) = 3 ^ (m + 2) * 3 := Nat.pow_succ 3 (m + 2)
      unfold stepTot; omega
    rw [range_split_le (3 ^ (m + 3)) (stepTot x) hstep_ge,
      List.filter_append, List.length_append, hcnt_small2]
    have hxl : ((List.range x).filter (decP (2 * m + 1))).length = k := hx.2.2
    rw [range_split_le (3 ^ (m + 2)) x hx_ge,
      List.filter_append, List.length_append, hcnt_small] at hxl
    have heq_tail := filter_range'_map_eq (r := 2 * m + 1) hx_ge hstep_ge
      (fun u huge hult hPu => by
        have hne1 := hu_ne1 u huge (by omega) hPu
        have hpow : 3 ^ (m + 3) = 3 ^ (m + 2) * 3 := Nat.pow_succ 3 (m + 2)
        refine ⟨hne1, ?_, stepTot_strictMono hult⟩
        unfold stepTot; omega)
      (fun z hzge hzlt hPz => by
        by_contra hnone
        have hnot : ∀ u, P (2 * m + 1) u → 3 ^ (m + 2) ≤ u → u % 3 ≠ 1 → z ≠ stepTot u := by
          intro u hPu huge _ hzu
          apply hnone
          have hult : u < x := by rw [hzu] at hzlt; unfold stepTot at hzlt; omega
          exact ⟨u, huge, hult, hPu, hzu⟩
        let f : ℕ → ℕ := fun i => val3 (witnessOdd m (i + 1)) / 3
        have hf_eq : ∀ i, i < k + 1 → P (2 * m + 1) (f i) ∧ stepTot (f i) = val3 (witnessOdd m (i + 1)) := by
          intro i hi
          obtain ⟨u, hPu, _, _, hwu⟩ := (witnessOdd_props m (i + 1) (by omega) (by omega)).2.2.2.2
          have hfu : f i = u := by dsimp only [f]; rw [hwu]; unfold stepTot; omega
          rw [hfu]; exact ⟨hPu, hwu.symm⟩
        have hf_mono : ∀ i j, i < j → j < k + 1 → f i < f j := by
          intro i j hij hjk
          have h1 := (hf_eq i (by omega)).2
          have h2 := (hf_eq j hjk).2
          have hlt := witnessOdd_strictMono m (i + 1) (j + 1) (by omega) (by omega) (by omega)
          unfold stepTot at h1 h2; omega
        have hf_lt : ∀ i, i < k + 1 → f i < x := by
          intro i hi
          have h1 := (hf_eq i hi).2
          have hlt := non_step_odd_gt_witness m (i + 1) z (by omega) (by omega) hPz hzge hnot
          unfold stepTot at h1 hzlt; omega
        have hge_cnt := filter_range_length_ge_of_inj f (decP (2 * m + 1)) hf_mono hf_lt
          (fun i hi => by simp only [decP, decide_eq_true_eq]; exact (hf_eq i hi).1)
        have hlen : ((List.range x).filter (decP (2 * m + 1))).length = k := hx.2.2
        omega)
    rw [heq_tail]; omega

private lemma isEntry_unique {r k x y : ℕ} (hx : IsEntry r k x) (hy : IsEntry r k y) :
    x = y := by
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx (Ne.symm hne) (by omega)
  have hsplit := range_split x y hlt
  have hyk : ((List.range y).filter (decP r)).length = k := hy.2.2
  have hxk : ((List.range x).filter (decP r)).length = k := hx.2.2
  rw [hsplit, List.filter_append, List.length_append, List.filter_cons] at hyk
  have hpx : decP r x = true := by
    simp only [decP, decide_eq_true_eq]; exact ⟨hx.1, hx.2.1⟩
  rw [hpx] at hyk
  simp only [↓reduceIte, List.length_cons] at hyk
  omega

private lemma variation_dup_lsd (x : ℕ) (hx : 0 < x) :
    variation (3 * x + x % 3) = variation x := by
  have h1 : 0 < 3 * x + x % 3 := by omega
  rw [variation_eq_listVar, digits_three_eq _ h1, variation_eq_listVar]
  have hm : (3 * x + x % 3) % 3 = x % 3 := by omega
  have hd : (3 * x + x % 3) / 3 = x := by omega
  rw [hm, hd, digits_three_eq x hx, listVar_cons_cons]
  omega

private def repDup : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, n + 1 => let y := repDup x n; 3 * y + y % 3

private lemma repDup_pos (x n : ℕ) (hx : 0 < x) : 0 < repDup x n := by
  induction n with
  | zero => exact hx
  | succ n ih => dsimp only [repDup]; omega

private lemma repDup_variation (x n : ℕ) (hx : 0 < x) :
    variation (repDup x n) = variation x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [repDup]
    rw [variation_dup_lsd _ (repDup_pos x n hx), ih]

private lemma repDup_strictMono (x : ℕ) (hx : 0 < x) :
    ∀ i j, i < j → repDup x i < repDup x j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : repDup x j < repDup x (j + 1) := by
      have hp := repDup_pos x j hx
      dsimp only [repDup]; omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact Nat.lt_trans (ih hlt) hstep
    · exact hstep

private lemma exists_in_row (r : ℕ) : ∃ x, P r x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, by omega, ?_⟩
    rw [variation_eq_listVar, digits_three_eq 1 (by omega)]
    simp [Nat.digits_zero, listVar_singleton]
  · by_cases he : r % 2 = 0
    · have hm : 1 ≤ r / 2 := by omega
      have hP := (even_small_props (r / 2) hm).1
      have h2 : 2 * (r / 2) = r := by omega
      rw [h2] at hP
      exact ⟨e0 (r / 2), hP⟩
    · by_cases h1 : r = 1
      · subst h1
        refine ⟨5, by omega, ?_⟩
        rw [variation_eq_listVar, digits_three_eq 5 (by omega)]
        have : 5 / 3 = 1 := rfl
        rw [this, digits_three_eq 1 (by omega)]
        simp [Nat.digits_zero, listVar_cons_cons, listVar_singleton]
      · have hm : 1 ≤ r / 2 := by omega
        have hP := (odd_small_props (r / 2) hm).1
        have h2 : 2 * (r / 2) + 1 = r := by omega
        rw [h2] at hP
        exact ⟨o0 (r / 2), hP⟩

private lemma exists_isEntry (r k : ℕ) : ∃ x, IsEntry r k x := by
  obtain ⟨x0, hx0⟩ := exists_in_row r
  let B := repDup x0 (k + 1)
  have hge : k + 1 ≤ ((List.range B).filter (decP r)).length :=
    filter_range_length_ge_of_inj (repDup x0) (decP r)
      (fun i j hij _ => repDup_strictMono x0 hx0.1 i j hij)
      (fun i hi => repDup_strictMono x0 hx0.1 i (k + 1) hi)
      (fun i _ => by
        simp only [decP, decide_eq_true_eq]
        exact ⟨repDup_pos x0 i hx0.1, by rw [repDup_variation x0 i hx0.1, hx0.2]⟩)
  let L := (List.range B).filter (decP r)
  have hk_lt : k < L.length := by dsimp only [L]; omega
  let x := L[k]'hk_lt
  have hx_mem : x ∈ L := List.getElem_mem hk_lt
  have hx_p : P r x := by
    have := (List.mem_filter.mp hx_mem).2
    simpa [P, decP, decide_eq_true_eq] using this
  have hx_lt_B : x < B := List.mem_range.mp (List.mem_filter.mp hx_mem).1
  have htake : (List.range x).filter (decP r) = L.take k := by
    have hsplit := range_split x B hx_lt_B
    have hL_eq : L = (List.range x).filter (decP r) ++
        (x :: (List.range' (x + 1) (B - (x + 1))).filter (decP r)) := by
      dsimp only [L]
      rw [hsplit, List.filter_append, List.filter_cons]
      have : decP r x = true := by simp only [decP, decide_eq_true_eq]; exact hx_p
      simp [this]
    have hlen_eq : ((List.range x).filter (decP r)).length = k := by
      let m := ((List.range x).filter (decP r)).length
      have hm_lt : m < L.length := by rw [hL_eq]; simp [m]
      have hxm : L[m]'hm_lt = x := by
        simp only [hL_eq, m]
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
      have hsorted : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      have hpw := List.pairwise_iff_getElem.mp hsorted
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hpw m k hm_lt hk_lt hlt
        change L[m]'hm_lt < x at this
        rw [hxm] at this
        omega
      · have := hpw k m hk_lt hm_lt hgt
        change x < L[m]'hm_lt at this
        rw [hxm] at this
        omega
    rw [hL_eq, ← hlen_eq, List.take_left]
  refine ⟨x, hx_p.1, hx_p.2, ?_⟩
  change ((List.range x).filter (decP r)).length = k
  rw [htake, List.length_take]
  omega

private theorem main_proof :
    ∀ k : ℕ, ∃ c : ℕ → ℕ, (∀ r : ℕ, IsEntry r k (c r)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c (n + 5) + 2 * c (n + 2) + 3 * c n =
          c (n + 4) + 2 * c (n + 3) + 3 * c (n + 1) := by
  intro k
  choose c hc using fun r => exists_isEntry r k
  have hrec4 : ∃ N : ℕ, ∀ r : ℕ, N ≤ r → c (r + 4) = 2 * c (r + 2) + 3 * c r + 2 := by
    by_cases hk3 : k < 3
    · refine ⟨2, fun r hr => ?_⟩
      by_cases he : r % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
        have hm : 1 ≤ m := by omega
        have he0 := even_small_props m hm
        have he1 := even_small_props (m + 1) (by omega)
        have he2 := even_small_props (m + 2) (by omega)
        have his0 := isEntry_small_three he0.2.2.2.1 he0.2.2.2.2.1 he0.2.2.2.2.2
          (even_small_iff m · hm)
        have his1 := isEntry_small_three he1.2.2.2.1 he1.2.2.2.2.1 he1.2.2.2.2.2
          (even_small_iff (m + 1) · (by omega))
        have his2 := isEntry_small_three he2.2.2.2.1 he2.2.2.2.2.1 he2.2.2.2.2.2
          (even_small_iff (m + 2) · (by omega))
        have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
        have h2m4 : 2 * m + 4 = 2 * (m + 2) := by omega
        rw [h2m2, h2m4]
        rcases k with _ | _ | _ | _
        · rw [isEntry_unique (hc (2 * m)) his0.1,
            isEntry_unique (hc (2 * (m + 1))) his1.1,
            isEntry_unique (hc (2 * (m + 2))) his2.1]
          exact e0_rec m
        · rw [isEntry_unique (hc (2 * m)) his0.2.1,
            isEntry_unique (hc (2 * (m + 1))) his1.2.1,
            isEntry_unique (hc (2 * (m + 2))) his2.2.1]
          exact e1_rec m
        · rw [isEntry_unique (hc (2 * m)) his0.2.2,
            isEntry_unique (hc (2 * (m + 1))) his1.2.2,
            isEntry_unique (hc (2 * (m + 2))) his2.2.2]
          exact e2_rec m
        · omega
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
        have hm : 1 ≤ m := by omega
        have ho0 := odd_small_props m hm
        have ho1 := odd_small_props (m + 1) (by omega)
        have ho2 := odd_small_props (m + 2) (by omega)
        have his0 := isEntry_small_three ho0.2.2.2.1 ho0.2.2.2.2.1 ho0.2.2.2.2.2
          (odd_small_iff m · hm)
        have his1 := isEntry_small_three ho1.2.2.2.1 ho1.2.2.2.2.1 ho1.2.2.2.2.2
          (odd_small_iff (m + 1) · (by omega))
        have his2 := isEntry_small_three ho2.2.2.2.1 ho2.2.2.2.2.1 ho2.2.2.2.2.2
          (odd_small_iff (m + 2) · (by omega))
        have h2m3 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
        have h2m5 : 2 * m + 1 + 4 = 2 * (m + 2) + 1 := by omega
        rw [h2m3, h2m5]
        rcases k with _ | _ | _ | _
        · rw [isEntry_unique (hc (2 * m + 1)) his0.1,
            isEntry_unique (hc (2 * (m + 1) + 1)) his1.1,
            isEntry_unique (hc (2 * (m + 2) + 1)) his2.1]
          exact o0_rec m
        · rw [isEntry_unique (hc (2 * m + 1)) his0.2.1,
            isEntry_unique (hc (2 * (m + 1) + 1)) his1.2.1,
            isEntry_unique (hc (2 * (m + 2) + 1)) his2.2.1]
          exact o1_rec m
        · rw [isEntry_unique (hc (2 * m + 1)) his0.2.2,
            isEntry_unique (hc (2 * (m + 1) + 1)) his1.2.2,
            isEntry_unique (hc (2 * (m + 2) + 1)) his2.2.2]
          exact o2_rec m
        · omega
    · refine ⟨4 * k + 14, fun r hr => ?_⟩
      by_cases he : r % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
        have hs1 := isEntry_step_even m k (c (2 * m)) (by omega) (by omega) (hc (2 * m))
        have heq1 : c (2 * m + 2) = stepTot (c (2 * m)) :=
          isEntry_unique (hc (2 * m + 2)) hs1.2
        have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
        have hs2 := isEntry_step_even (m + 1) k (c (2 * (m + 1))) (by omega) (by omega) (hc (2 * (m + 1)))
        have h2m4 : 2 * m + 4 = 2 * (m + 1) + 2 := by omega
        have heq2 : c (2 * m + 4) = stepTot (c (2 * m + 2)) := by
          rw [h2m4, h2m2]; exact isEntry_unique (hc (2 * (m + 1) + 2)) hs2.2
        rw [heq2, heq1, stepTot_twice_rec (c (2 * m)) hs1.1]
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
        have hs1 := isEntry_step_odd m k (c (2 * m + 1)) (by omega) (by omega) (hc (2 * m + 1))
        have h2m3 : 2 * m + 1 + 2 = 2 * m + 3 := by omega
        have heq1 : c (2 * m + 1 + 2) = stepTot (c (2 * m + 1)) := by
          rw [h2m3]; exact isEntry_unique (hc (2 * m + 3)) hs1.2
        have h2m3' : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
        have hs2 := isEntry_step_odd (m + 1) k (c (2 * (m + 1) + 1)) (by omega) (by omega)
          (hc (2 * (m + 1) + 1))
        have h2m5 : 2 * m + 1 + 4 = 2 * (m + 1) + 3 := by omega
        have heq2 : c (2 * m + 1 + 4) = stepTot (c (2 * m + 1 + 2)) := by
          rw [h2m5, h2m3']; exact isEntry_unique (hc (2 * (m + 1) + 3)) hs2.2
        rw [heq2, heq1, stepTot_twice_rec (c (2 * m + 1)) hs1.1]
  obtain ⟨N, hN⟩ := hrec4
  refine ⟨c, hc, N, fun n hn => ?_⟩
  have h0 := hN n hn
  have h1 := hN (n + 1) (by omega)
  have ha : n + 1 + 4 = n + 5 := by omega
  have hb : n + 1 + 2 = n + 3 := by omega
  rw [ha, hb] at h1
  omega

end OMA.P_oeis_a297440

theorem OMA.solution : type_of% @OMA.S_oeis_a297440.main := OMA.P_oeis_a297440.main_proof
