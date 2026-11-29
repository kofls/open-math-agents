import OMAStatements.S_oeis_a297442

namespace OMA.P_oeis_a297442

open OMA.S_oeis_a297442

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

private lemma val3_pos_of_ne_nil (l : List ℕ) (hne : l ≠ []) (hpos : 0 < l.getLast hne) :
    0 < val3 l := by
  have hp := pow_le_val3 l hne hpos
  have : 0 < 3 ^ (l.length - 1) := Nat.pow_pos (by omega)
  omega

private def listVar (l : List ℕ) : ℕ :=
  (List.zipWith (fun lo hi : ℕ => lo - hi) l l.tail).sum

private lemma variation_eq_listVar (x : ℕ) : variation x = listVar (Nat.digits 3 x) := rfl

private lemma listVar_nil : listVar [] = 0 := rfl
private lemma listVar_singleton (a : ℕ) : listVar [a] = 0 := rfl
private lemma listVar_cons_cons (a b : ℕ) (t : List ℕ) :
    listVar (a :: b :: t) = (a - b) + listVar (b :: t) := by
  simp [listVar]

private lemma listVar_append (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    listVar (a ++ b) = listVar a + (a.getLast ha - b.head hb) + listVar b := by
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

private lemma digits_mul9_add2 (x : ℕ) (hx : 0 < x) :
    Nat.digits 3 (9 * x + 2) = 2 :: 0 :: Nat.digits 3 x := by
  have h1 : 0 < 9 * x + 2 := by omega
  rw [digits_three_eq (9 * x + 2) h1]
  have hm1 : (9 * x + 2) % 3 = 2 := by omega
  have hd1 : (9 * x + 2) / 3 = 3 * x := by omega
  rw [hm1, hd1]
  have h2 : 0 < 3 * x := by omega
  rw [digits_three_eq (3 * x) h2]
  have hm2 : (3 * x) % 3 = 0 := by omega
  have hd2 : (3 * x) / 3 = x := by omega
  rw [hm2, hd2]

private lemma variation_mul9_add2 (x : ℕ) (hx : 0 < x) :
    variation (9 * x + 2) = variation x + 2 := by
  rw [variation_eq_listVar, digits_mul9_add2 x hx, variation_eq_listVar]
  have hne := digits_three_ne_nil x hx
  rcases List.exists_cons_of_ne_nil hne with ⟨d, t, hdt⟩
  have hd : d < 3 := digits_three_lt x d (by rw [hdt]; exact List.mem_cons_self ..)
  rw [hdt, listVar_cons_cons, listVar_cons_cons]
  omega

private def transSlack : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (2 - ((a - b) + (b - a))) + transSlack (b :: t)

private lemma transSlack_append (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    transSlack (a ++ b) = transSlack a + (2 - ((a.getLast ha - b.head hb) + (b.head hb - a.getLast ha))) + transSlack b := by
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
          (2 - ((x - x') + (x' - x))) + transSlack (x' :: (t ++ b)) := rfl
      have hts2 : transSlack (x :: x' :: t) =
          (2 - ((x - x') + (x' - x))) + transSlack (x' :: t) := rfl
      rw [hts1, ← h2, hih, hts2]
      omega

private lemma slack_identity (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2) (hne : l ≠ []) :
    2 * listVar l + (2 - l.head hne) + transSlack l + l.getLast hne = 2 * l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≤ 2 := hl a (List.mem_cons_self ..)
    cases t with
    | nil =>
      simp only [listVar_singleton, List.head_cons, transSlack, List.getLast_singleton,
        List.length_singleton]
      omega
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil _ _
      have hb : b ≤ 2 := hl b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) hne'
      simp only [listVar_cons_cons, List.head_cons, transSlack, List.getLast_cons hne',
        List.length_cons] at hih ⊢
      omega

private lemma listVar_lt_length (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2) (hne : l ≠ [])
    (hpos : 0 < l.getLast hne) :
    listVar l + 1 ≤ l.length := by
  have h := slack_identity l hl hne
  omega

private def altSuffix0 : ℕ → List ℕ
  | 0 => []
  | m + 1 => (if m % 2 = 0 then 0 else 2) :: altSuffix0 m

private lemma altSuffix0_length (m : ℕ) : (altSuffix0 m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altSuffix0, ih]

private lemma eq_altSuffix0_of_transSlack_zero (u : List ℕ) (hu : ∀ d ∈ u, d ≤ 2)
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

private lemma listVar_add1_eq_len_starts_20 (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2)
    (hlen : 3 ≤ l.length) (hpos : 0 < l.getLast (by intro h; simp [h] at hlen))
    (hvar : listVar l + 1 = l.length) :
    ∃ t, l = 2 :: 0 :: t := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hne : a :: b :: c :: t ≠ [] := List.cons_ne_nil _ _
    have hsid := slack_identity (a :: b :: c :: t) hl hne
    have ha : a ≤ 2 := hl a (by simp)
    have hb : b ≤ 2 := hl b (by simp)
    have hc : c ≤ 2 := hl c (by simp)
    simp only [List.head_cons, transSlack] at hsid
    have ha2 : a = 2 := by omega
    have hb0 : b = 0 := by omega
    subst ha2; subst hb0
    exact ⟨c :: t, rfl⟩

private lemma non_phi_structure (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 2)
    (hlen : 4 ≤ l.length) (hpos : 0 < l.getLast (by intro h; simp [h] at hlen))
    (hvar : listVar l + 2 = l.length) (hnot : ∀ t, l ≠ 2 :: 0 :: t) :
    (∃ p, l = p ++ [2] ∧ p.length + 1 = l.length) ∨
    (∃ p, l = p ++ [2, 1] ∧ p.length + 2 = l.length) ∨
    (∃ a b : ℕ, l = a :: b :: (altSuffix0 (l.length - 3) ++ [1])) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hne : a :: b :: c :: d :: t ≠ [] := List.cons_ne_nil _ _
    have hnec : c :: d :: t ≠ [] := List.cons_ne_nil _ _
    have hsid := slack_identity (a :: b :: c :: d :: t) hl hne
    have ha : a ≤ 2 := hl a (by simp)
    have hb : b ≤ 2 := hl b (by simp)
    have hc : c ≤ 2 := hl c (by simp)
    have hgl_eq : (a :: b :: c :: d :: t).getLast hne = (c :: d :: t).getLast hnec := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hnec]
    have hnotab : ¬ (a = 2 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩
      exact hnot (c :: d :: t) rfl
    have hcost : 2 ≤ (2 - a) + (2 - ((a - b) + (b - a))) + (2 - ((b - c) + (c - b))) := by omega
    have hts_eq : transSlack (a :: b :: c :: d :: t) =
        (2 - ((a - b) + (b - a))) + (2 - ((b - c) + (c - b))) + transSlack (c :: d :: t) := by
      simp only [transSlack]; omega
    rw [hgl_eq, hts_eq] at hsid
    simp only [List.head_cons] at hsid
    have hgl_le : (c :: d :: t).getLast hnec ≤ 2 := hl _ (by
      have := List.getLast_mem hnec
      exact List.mem_cons_of_mem a (List.mem_cons_of_mem b this))
    have hgl_pos : 0 < (c :: d :: t).getLast hnec := by rwa [← hgl_eq]
    have hrem : transSlack (c :: d :: t) + ((c :: d :: t).getLast hnec - 1) ≤ 1 := by omega
    by_cases hgl2 : (c :: d :: t).getLast hnec = 2
    · left
      have hdl : a :: b :: c :: d :: t = (a :: b :: c :: d :: t).dropLast ++ [2] := by
        have h1 := (dropLast_append_getLast (a :: b :: c :: d :: t) hne).symm
        rwa [hgl_eq, hgl2] at h1
      refine ⟨(a :: b :: c :: d :: t).dropLast, hdl, ?_⟩
      simp
    · have hgl1 : (c :: d :: t).getLast hnec = 1 := by omega
      have hts1 : transSlack (c :: d :: t) ≤ 1 := by omega
      let u := c :: d :: t
      have hu_eq : u = u.dropLast ++ [1] := by
        have h1 := (dropLast_append_getLast u hnec).symm
        rwa [hgl1] at h1
      have hv_ne : u.dropLast ≠ [] := by
        intro h
        have := congrArg List.length hu_eq
        rw [h] at this
        simp [u] at this
      have hv_lt : ∀ x ∈ u.dropLast, x ≤ 2 := by
        intro x hx
        have : x ∈ u := by rw [hu_eq]; exact List.mem_append_left _ hx
        exact hl x (List.mem_cons_of_mem a (List.mem_cons_of_mem b this))
      have hts_u : transSlack u = transSlack u.dropLast +
          (2 - ((u.dropLast.getLast hv_ne - 1) + (1 - u.dropLast.getLast hv_ne))) := by
        conv_lhs => rw [hu_eq]
        rw [transSlack_append u.dropLast [1] hv_ne (List.cons_ne_nil _ _)]
        simp [transSlack]
      have hts1' : transSlack u ≤ 1 := hts1
      have hlast_le : u.dropLast.getLast hv_ne ≤ 2 := hv_lt _ (List.getLast_mem hv_ne)
      have hge1 : 1 ≤ 2 - ((u.dropLast.getLast hv_ne - 1) + (1 - u.dropLast.getLast hv_ne)) := by
        have := hlast_le; omega
      have hts_v : transSlack u.dropLast = 0 := by omega
      have hlast_ne1 : u.dropLast.getLast hv_ne ≠ 1 := by
        intro h1
        rw [h1] at hts_u
        omega
      by_cases hlast2 : u.dropLast.getLast hv_ne = 2
      · right; left
        have hv_eq : u.dropLast = u.dropLast.dropLast ++ [2] := by
          have h1 := (dropLast_append_getLast u.dropLast hv_ne).symm
          rwa [hlast2] at h1
        have hl_eq : a :: b :: u = (a :: b :: u.dropLast.dropLast) ++ [2, 1] := by
          conv_lhs => rw [hu_eq, hv_eq]
          simp [List.append_assoc]
        refine ⟨a :: b :: u.dropLast.dropLast, hl_eq, ?_⟩
        change (a :: b :: u.dropLast.dropLast).length + 2 = (a :: b :: u).length
        have hlen_eq := congrArg List.length hl_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq ⊢
        omega
      · right; right
        have hlast0 : u.dropLast.getLast hv_ne = 0 := by omega
        have hv_alt := eq_altSuffix0_of_transSlack_zero u.dropLast hv_lt hv_ne hts_v hlast0
        have hv_len : u.dropLast.length = (a :: b :: u).length - 3 := by
          simp [u]
        rw [hv_len] at hv_alt
        refine ⟨a, b, ?_⟩
        change a :: b :: u = a :: b :: (altSuffix0 ((a :: b :: u).length - 3) ++ [1])
        rw [← hv_alt, ← hu_eq]

private def alt20 : ℕ → List ℕ
  | 0 => []
  | m + 1 => 0 :: 2 :: alt20 m

private def alt02 : ℕ → List ℕ
  | 0 => []
  | m + 1 => 2 :: 0 :: alt02 m

private lemma alt20_length (m : ℕ) : (alt20 m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alt20, ih]; omega

private lemma alt02_length (m : ℕ) : (alt02 m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alt02, ih]; omega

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

private lemma alt02_lt (m : ℕ) : ∀ d ∈ alt02 m, d < 3 := by
  induction m with
  | zero => simp [alt02]
  | succ m ih =>
    intro d hd
    simp only [alt02, List.mem_cons] at hd
    rcases hd with rfl | rfl | hmem
    · omega
    · omega
    · exact ih d hmem

private lemma alt20_ne_nil (m : ℕ) (hm : 0 < m) : alt20 m ≠ [] := by
  cases m with
  | zero => omega
  | succ m => simp [alt20]

private lemma alt02_ne_nil (m : ℕ) (hm : 0 < m) : alt02 m ≠ [] := by
  cases m with
  | zero => omega
  | succ m => simp [alt02]

private lemma alt20_head (m : ℕ) (hm : 0 < m) : (alt20 m).head (alt20_ne_nil m hm) = 0 := by
  cases m with
  | zero => omega
  | succ m => rfl

private lemma alt02_head (m : ℕ) (hm : 0 < m) : (alt02 m).head (alt02_ne_nil m hm) = 2 := by
  cases m with
  | zero => omega
  | succ m => rfl

private lemma alt20_getLast (m : ℕ) (hm : 0 < m) :
    (alt20 m).getLast (alt20_ne_nil m hm) = 2 := by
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

private lemma alt02_getLast (m : ℕ) (hm : 0 < m) :
    (alt02 m).getLast (alt02_ne_nil m hm) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hne' := alt02_ne_nil (m' + 1) (by omega)
      have hih := ih (by omega)
      change (2 :: 0 :: alt02 (m' + 1)).getLast (List.cons_ne_nil _ _) = 0
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne']
      exact hih

private lemma alt20_append (a b : ℕ) : alt20 (a + b) = alt20 a ++ alt20 b := by
  induction a with
  | zero => simp [alt20]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, alt20, alt20, ih]
    rfl

private lemma alt02_append (a b : ℕ) : alt02 (a + b) = alt02 a ++ alt02 b := by
  induction a with
  | zero => simp [alt02]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, alt02, alt02, ih]
    rfl

private lemma alt02_listVar (m : ℕ) : listVar (alt02 m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hih := ih
      simp only [alt02] at hih ⊢
      rw [listVar_cons_cons, listVar_cons_cons]
      omega

private lemma alt20_listVar (m : ℕ) (hm : 0 < m) : listVar (alt20 m) = 2 * (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      have hih := ih (by omega)
      simp only [alt20] at hih ⊢
      rw [listVar_cons_cons, listVar_cons_cons]
      omega

private lemma altSuffix0_odd (m : ℕ) : altSuffix0 (2 * m + 1) = alt20 m ++ [0] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    rw [h1, altSuffix0, h2, altSuffix0]
    have hm1 : (2 * m + 2) % 2 = 0 := by omega
    have hm2 : ¬ (2 * m + 1) % 2 = 0 := by omega
    simp only [hm1, hm2, ↓reduceIte, ih, alt20, List.cons_append]

private lemma altSuffix0_even_succ (m : ℕ) : altSuffix0 (2 * m + 2) = 2 :: (alt20 m ++ [0]) := by
  have h1 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [h1, altSuffix0]
  have hm : ¬ (2 * m + 1) % 2 = 0 := by omega
  simp only [hm, ↓reduceIte, altSuffix0_odd]

private def witnessDigits (r j : ℕ) : List ℕ :=
  if r % 2 = 0 then
    alt02 (r / 2 + 1 - j) ++ alt20 j ++ [0, 1]
  else
    alt02 (r / 2 + 1 - j) ++ [1] ++ alt20 j ++ [0, 1]

private lemma witnessDigits_length (r j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ r / 2) :
    (witnessDigits r j).length = r + 4 := by
  unfold witnessDigits
  split_ifs with h
  · simp only [List.length_append, alt02_length, alt20_length, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, alt02_length, alt20_length, List.length_cons, List.length_nil]; omega

private lemma witnessDigits_lt (r j : ℕ) : ∀ d ∈ witnessDigits r j, d < 3 := by
  unfold witnessDigits
  split_ifs
  · intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (h1 | h2) | (rfl | rfl)
    · exact alt02_lt _ d h1
    · exact alt20_lt _ d h2
    · omega
    · omega
  · intro d hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ((h1 | rfl) | h2) | (rfl | rfl)
    · exact alt02_lt _ d h1
    · omega
    · exact alt20_lt _ d h2
    · omega
    · omega

private lemma witnessDigits_ne_nil (r j : ℕ) : witnessDigits r j ≠ [] := by
  unfold witnessDigits
  split_ifs <;> simp

private lemma witnessDigits_getLast (r j : ℕ) :
    (witnessDigits r j).getLast (witnessDigits_ne_nil r j) = 1 := by
  unfold witnessDigits
  split_ifs
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

private lemma witnessDigits_listVar (r j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ r / 2) :
    listVar (witnessDigits r j) = r + 2 := by
  have hne1 := alt02_ne_nil (r / 2 + 1 - j) (by omega)
  have hne2 := alt20_ne_nil j hj
  have hne01 : ([0, 1] : List ℕ) ≠ [] := List.cons_ne_nil _ _
  have hlv01 : listVar [0, 1] = 0 := rfl
  unfold witnessDigits
  split_ifs with h
  · rw [listVar_append _ _ (List.append_ne_nil_of_right_ne_nil _ hne2) hne01]
    rw [listVar_append _ _ hne1 hne2]
    rw [List.getLast_append_of_ne_nil _ hne2]
    rw [alt02_listVar, alt20_listVar j hj, alt02_getLast _ (by omega),
      alt20_head j hj, alt20_getLast j hj, hlv01]
    simp only [List.head_cons]
    omega
  · rw [listVar_append _ _ (List.append_ne_nil_of_right_ne_nil _ hne2) hne01]
    rw [listVar_append _ _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hne2]
    rw [listVar_append _ _ hne1 (List.cons_ne_nil _ _)]
    rw [List.getLast_append_of_ne_nil _ hne2]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rw [alt02_listVar, alt20_listVar j hj, alt02_getLast _ (by omega),
      alt20_head j hj, alt20_getLast j hj, hlv01, listVar_singleton]
    simp only [List.head_cons, List.getLast_singleton]
    omega

private lemma witnessDigits_starts_20 (r j : ℕ) (hjm : j + 1 ≤ r / 2) :
    ∃ t, witnessDigits r j = 2 :: 0 :: t ∧ t ≠ [] := by
  obtain ⟨m', hm'⟩ : ∃ m', r / 2 + 1 - j = m' + 1 := ⟨r / 2 - j, by omega⟩
  unfold witnessDigits
  split_ifs
  · rw [hm', alt02]
    refine ⟨alt02 m' ++ alt20 j ++ [0, 1], rfl, by simp⟩
  · rw [hm', alt02]
    refine ⟨alt02 m' ++ [1] ++ alt20 j ++ [0, 1], rfl, by simp⟩

private lemma witness_strictMono (r j1 j2 : ℕ) (hj1 : 1 ≤ j1) (hj12 : j1 < j2)
    (hj2m : j2 ≤ r / 2) :
    val3 (witnessDigits r j1) < val3 (witnessDigits r j2) := by
  have hsplit : alt20 j2 = alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1 := by
    have h1 : j2 = (j2 - j1 - 1) + 1 + j1 := by omega
    conv_lhs => rw [h1, alt20_append, alt20_append]
    rfl
  unfold witnessDigits
  split_ifs
  · have hsplit1 : alt02 (r / 2 + 1 - j1) = alt02 (r / 2 - j1) ++ [2, 0] := by
      have h1 : r / 2 + 1 - j1 = (r / 2 - j1) + 1 := by omega
      conv_lhs => rw [h1, alt02_append]
      rfl
    rw [hsplit1, hsplit]
    have heq1 : (alt02 (r / 2 - j1) ++ [2, 0]) ++ alt20 j1 ++ [0, 1] =
        ((alt02 (r / 2 - j1) ++ [2]) ++ [0]) ++ (alt20 j1 ++ [0, 1]) := by
      simp [List.append_assoc]
    have heq2 : alt02 (r / 2 + 1 - j2) ++ (alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1) ++ [0, 1] =
        ((alt02 (r / 2 + 1 - j2) ++ alt20 (j2 - j1 - 1) ++ [0]) ++ [2]) ++ (alt20 j1 ++ [0, 1]) := by
      simp [List.append_assoc]
    rw [heq1, heq2]
    apply val3_lt_of_append_last_lt
    · simp only [List.length_append, alt02_length, alt20_length, List.length_singleton]; omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with h1 | rfl
      · exact alt02_lt _ d h1
      · omega
    · omega
  · rw [hsplit]
    have heq1 : alt02 (r / 2 + 1 - j1) ++ [1] ++ alt20 j1 ++ [0, 1] =
        (alt02 (r / 2 + 1 - j1) ++ [1]) ++ (alt20 j1 ++ [0, 1]) := by
      simp [List.append_assoc]
    have heq2 : alt02 (r / 2 + 1 - j2) ++ [1] ++ (alt20 (j2 - j1 - 1) ++ [0, 2] ++ alt20 j1) ++ [0, 1] =
        ((alt02 (r / 2 + 1 - j2) ++ [1] ++ alt20 (j2 - j1 - 1) ++ [0]) ++ [2]) ++ (alt20 j1 ++ [0, 1]) := by
      simp [List.append_assoc]
    rw [heq1, heq2]
    apply val3_lt_of_append_last_lt
    · simp only [List.length_append, alt02_length, alt20_length, List.length_singleton]; omega
    · exact alt02_lt _
    · omega

private lemma witness_lt_non_phi (r j : ℕ) (l : List ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ r / 2)
    (hlen : l.length = r + 4)
    (hstruct :
      (∃ p, l = p ++ [2] ∧ p.length + 1 = l.length) ∨
      (∃ p, l = p ++ [2, 1] ∧ p.length + 2 = l.length) ∨
      (∃ a b : ℕ, l = a :: b :: (altSuffix0 (l.length - 3) ++ [1]))) :
    val3 (witnessDigits r j) < val3 l := by
  have hwlen := witnessDigits_length r j hj (by omega)
  have hwlt := witnessDigits_lt r j
  rcases hstruct with ⟨p, rfl, hp⟩ | ⟨p, rfl, hp⟩ | ⟨a, b, hl_eq⟩
  · have hdl : witnessDigits r j = (witnessDigits r j).dropLast ++ [1] := by
      have h1 := (dropLast_append_getLast (witnessDigits r j) (witnessDigits_ne_nil r j)).symm
      rwa [witnessDigits_getLast] at h1
    rw [hdl]
    have h1 : (witnessDigits r j).dropLast ++ [1] = ((witnessDigits r j).dropLast ++ [1]) ++ [] := by simp
    have h2 : p ++ [2] = (p ++ [2]) ++ [] := by simp
    rw [h1, h2]
    apply val3_lt_of_append_last_lt
    · simp [hwlen]; omega
    · intro d hd
      exact hwlt d (by rw [hdl]; exact List.mem_append_left _ hd)
    · omega
  · have hsplitw : ∃ q, witnessDigits r j = q ++ [0, 1] ∧ q.length + 2 = (witnessDigits r j).length := by
      unfold witnessDigits
      split_ifs
      · refine ⟨alt02 (r / 2 + 1 - j) ++ alt20 j, rfl, ?_⟩
        simp; omega
      · refine ⟨alt02 (r / 2 + 1 - j) ++ [1] ++ alt20 j, rfl, ?_⟩
        simp; omega
    obtain ⟨q, hq, hqlen⟩ := hsplitw
    rw [hq]
    have h1 : q ++ [0, 1] = (q ++ [0]) ++ [1] := by simp [List.append_assoc]
    have h2 : p ++ [2, 1] = (p ++ [2]) ++ [1] := by simp [List.append_assoc]
    rw [h1, h2]
    apply val3_lt_of_append_last_lt
    · omega
    · intro d hd
      exact hwlt d (by rw [hq]; exact List.mem_append_left _ hd)
    · omega
  · rw [hlen] at hl_eq
    have hsub3 : r + 4 - 3 = r + 1 := by omega
    rw [hsub3] at hl_eq
    rw [hl_eq]
    unfold witnessDigits
    split_ifs with h
    · have hodd : r + 1 = 2 * (r / 2) + 1 := by omega
      rw [hodd, altSuffix0_odd]
      have hsplit : alt20 (r / 2) = alt20 (r / 2 - j - 1) ++ [0, 2] ++ alt20 j := by
        have h1 : r / 2 = (r / 2 - j - 1) + 1 + j := by omega
        conv_lhs => rw [h1, alt20_append, alt20_append]
        rfl
      have hsplit1 : alt02 (r / 2 + 1 - j) = alt02 (r / 2 - j) ++ [2, 0] := by
        have h1 : r / 2 + 1 - j = (r / 2 - j) + 1 := by omega
        conv_lhs => rw [h1, alt02_append]
        rfl
      rw [hsplit1, hsplit]
      have heq1 : (alt02 (r / 2 - j) ++ [2, 0]) ++ alt20 j ++ [0, 1] =
          ((alt02 (r / 2 - j) ++ [2]) ++ [0]) ++ (alt20 j ++ [0, 1]) := by
        simp [List.append_assoc]
      have heq2 : a :: b :: ((alt20 (r / 2 - j - 1) ++ [0, 2] ++ alt20 j ++ [0]) ++ [1]) =
          ((a :: b :: alt20 (r / 2 - j - 1) ++ [0]) ++ [2]) ++ (alt20 j ++ [0, 1]) := by
        simp [List.append_assoc]
      rw [heq1, heq2]
      apply val3_lt_of_append_last_lt
      · simp only [List.length_append, List.length_cons, List.length_nil, alt02_length, alt20_length,
          List.length_singleton]; omega
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | rfl
        · exact alt02_lt _ d h1
        · omega
      · omega
    · have heven : r + 1 = 2 * (r / 2) + 2 := by omega
      rw [heven, altSuffix0_even_succ]
      have hsplit : alt20 (r / 2) = alt20 (r / 2 - j - 1) ++ [0, 2] ++ alt20 j := by
        have h1 : r / 2 = (r / 2 - j - 1) + 1 + j := by omega
        conv_lhs => rw [h1, alt20_append, alt20_append]
        rfl
      rw [hsplit]
      have heq1 : alt02 (r / 2 + 1 - j) ++ [1] ++ alt20 j ++ [0, 1] =
          (alt02 (r / 2 + 1 - j) ++ [1]) ++ (alt20 j ++ [0, 1]) := by
        simp [List.append_assoc]
      have heq2 : a :: b :: ((2 :: (alt20 (r / 2 - j - 1) ++ [0, 2] ++ alt20 j ++ [0])) ++ [1]) =
          ((a :: b :: 2 :: alt20 (r / 2 - j - 1) ++ [0]) ++ [2]) ++ (alt20 j ++ [0, 1]) := by
        simp [List.append_assoc]
      rw [heq1, heq2]
      apply val3_lt_of_append_last_lt
      · simp only [List.length_append, List.length_cons, List.length_nil, alt02_length, alt20_length,
          List.length_singleton]; omega
      · exact alt02_lt _
      · omega

private def P (r y : ℕ) : Prop := 0 < y ∧ variation y = r

private def decP (r y : ℕ) : Bool := decide (0 < y ∧ variation y = r)

private lemma witness_is_phi (r j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ r / 2) :
    ∃ u : ℕ, P r u ∧ val3 (witnessDigits r j) = 9 * u + 2 := by
  obtain ⟨t, ht, htne⟩ := witnessDigits_starts_20 r j hjm
  have hlt := witnessDigits_lt r j
  have hgl := witnessDigits_getLast r j
  have hdig : Nat.digits 3 (val3 (witnessDigits r j)) = witnessDigits r j :=
    digits_val3 _ hlt (fun _ => by rw [hgl]; omega)
  have hvar : variation (val3 (witnessDigits r j)) = r + 2 := by
    rw [variation_eq_listVar, hdig, witnessDigits_listVar r j hj (by omega)]
  have ht_gl : t.getLast htne = 1 := by
    have h1 : (2 :: 0 :: t).getLast (List.cons_ne_nil _ _) = t.getLast htne := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons htne]
    simpa [ht] using h1.symm.trans (by simpa [ht] using hgl)
  refine ⟨val3 t, ?_, ?_⟩
  · have hu_pos : 0 < val3 t := val3_pos_of_ne_nil t htne (by rw [ht_gl]; omega)
    have hval_eq : val3 (witnessDigits r j) = 9 * val3 t + 2 := by
      rw [ht, val3, val3]; omega
    have hvar2 := variation_mul9_add2 (val3 t) hu_pos
    rw [← hval_eq] at hvar2
    exact ⟨hu_pos, by omega⟩
  · rw [ht, val3, val3]; omega

private lemma non_phi_gt_witness (r j z : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) (hjm : j + 1 ≤ r / 2)
    (hz : P (r + 2) z) (hnot : ∀ u, P r u → z ≠ 9 * u + 2) :
    val3 (witnessDigits r j) < z := by
  have hzpos : 0 < z := hz.1
  have hzvar : listVar (Nat.digits 3 z) = r + 2 := hz.2
  have hzlt : ∀ d ∈ Nat.digits 3 z, d ≤ 2 := fun d hd => by
    have := digits_three_lt z d hd; omega
  have hzne := digits_three_ne_nil z hzpos
  have hzgl := digits_three_getLast_pos z hzpos
  have hlen_ge : r + 3 ≤ (Nat.digits 3 z).length := by
    have := listVar_lt_length (Nat.digits 3 z) hzlt hzne hzgl; omega
  have hnot20 : ∀ t, Nat.digits 3 z ≠ 2 :: 0 :: t := by
    intro t ht
    have hne_t : t ≠ [] := by
      intro hnil
      have := congrArg List.length ht
      rw [hnil] at this
      simp at this
      omega
    have ht_gl : 0 < t.getLast hne_t := by
      have h2 : (2 :: 0 :: t).getLast (List.cons_ne_nil _ _) = t.getLast hne_t := by
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne_t]
      simpa [ht, h2] using hzgl
    have hu_pos : 0 < val3 t := val3_pos_of_ne_nil t hne_t ht_gl
    have hz_eq : z = 9 * val3 t + 2 := by
      have := val3_digits z
      rw [ht, val3, val3] at this
      omega
    have hvar2 := variation_mul9_add2 (val3 t) hu_pos
    rw [← hz_eq] at hvar2
    have hzvar' : variation z = r + 2 := hz.2
    exact hnot (val3 t) ⟨hu_pos, by omega⟩ hz_eq
  rcases Nat.lt_or_eq_of_le hlen_ge with hlen_gt | hlen_eq
  · rcases Nat.lt_or_eq_of_le (show r + 4 ≤ (Nat.digits 3 z).length by omega) with hlen_ge5 | hlen_eq4
    · have hw_lt : val3 (witnessDigits r j) < 3 ^ (r + 4) := by
        have := val3_lt_pow (witnessDigits r j) (witnessDigits_lt r j)
        rwa [witnessDigits_length r j hj (by omega)] at this
      have hz_ge : 3 ^ ((Nat.digits 3 z).length - 1) ≤ z := by
        have := pow_le_val3 (Nat.digits 3 z) hzne hzgl
        rwa [val3_digits] at this
      have hpow : 3 ^ (r + 4) ≤ 3 ^ ((Nat.digits 3 z).length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hstruct := non_phi_structure (Nat.digits 3 z) hzlt (by omega) hzgl (by omega) hnot20
      have hlt := witness_lt_non_phi r j (Nat.digits 3 z) hj hjm (by omega) hstruct
      rwa [val3_digits] at hlt
  · obtain ⟨t, ht⟩ := listVar_add1_eq_len_starts_20 (Nat.digits 3 z) hzlt (by omega) hzgl (by omega)
    exact absurd ht (hnot20 t)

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

private lemma filter_range_map_eq_filter {x : ℕ} {r : ℕ}
    (hsurj : ∀ z, z < 9 * x + 2 → P (r + 2) z → ∃ y, y < x ∧ P r y ∧ z = 9 * y + 2) :
    ((List.range (9 * x + 2)).filter (decP (r + 2))).length =
    ((List.range x).filter (decP r)).length := by
  have hsub1 : ∀ z, z ∈ (List.range (9 * x + 2)).filter (decP (r + 2)) ↔
      z ∈ ((List.range x).filter (decP r)).map (fun y => 9 * y + 2) := by
    intro z
    simp only [List.mem_filter, List.mem_range, decP, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨hzlt, hPz⟩
      obtain ⟨y, hylt, hPy, rfl⟩ := hsurj z hzlt hPz
      exact ⟨y, ⟨hylt, hPy⟩, rfl⟩
    · rintro ⟨y, ⟨hylt, hPy⟩, rfl⟩
      refine ⟨by omega, by omega, variation_mul9_add2 y hPy.1 ▸ congrArg (· + 2) hPy.2⟩
  have hnd1 : ((List.range (9 * x + 2)).filter (decP (r + 2))).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have hnd2 : (((List.range x).filter (decP r)).map (fun y => 9 * y + 2)).Nodup :=
    List.Pairwise.map (fun y => 9 * y + 2) (fun a b h => by omega)
      (List.Pairwise.filter _ List.nodup_range)
  have hle1 : ((List.range (9 * x + 2)).filter (decP (r + 2))).length ≤
      (((List.range x).filter (decP r)).map (fun y => 9 * y + 2)).length :=
    List.Nodup.length_le_of_subset hnd1 (fun z hz => (hsub1 z).mp hz)
  have hle2 : (((List.range x).filter (decP r)).map (fun y => 9 * y + 2)).length ≤
      ((List.range (9 * x + 2)).filter (decP (r + 2))).length :=
    List.Nodup.length_le_of_subset hnd2 (fun z hz => (hsub1 z).mpr hz)
  rw [List.length_map] at hle1 hle2
  omega

private lemma isEntry_step (r k x : ℕ) (hr : 2 * k + 4 ≤ r) (hx : IsEntry r k x) :
    IsEntry (r + 2) k (9 * x + 2) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [variation_mul9_add2 x hx.1, hx.2.1]
  · change ((List.range (9 * x + 2)).filter (decP (r + 2))).length = k
    rw [filter_range_map_eq_filter]
    · exact hx.2.2
    · intro z hzlt hPz
      by_contra hnone
      have hnot : ∀ u, P r u → z ≠ 9 * u + 2 := by
        intro u hPu hzu
        apply hnone
        exact ⟨u, by omega, hPu, hzu⟩
      have hu_exists : ∀ i, i < k + 1 →
          ∃ u, P r u ∧ val3 (witnessDigits r (i + 1)) = 9 * u + 2 := fun i hi =>
        witness_is_phi r (i + 1) (by omega) (by omega)
      let f : ℕ → ℕ := fun i => (val3 (witnessDigits r (i + 1)) - 2) / 9
      have hf_eq : ∀ i, i < k + 1 → 9 * f i + 2 = val3 (witnessDigits r (i + 1)) ∧ P r (f i) := by
        intro i hi
        obtain ⟨u, hPu, hwu⟩ := hu_exists i hi
        have hfu : f i = u := by dsimp only [f]; rw [hwu]; omega
        rw [hfu]
        exact ⟨hwu.symm, hPu⟩
      have hf_mono : ∀ i j, i < j → j < k + 1 → f i < f j := by
        intro i j hij hjk
        have h1 := (hf_eq i (by omega)).1
        have h2 := (hf_eq j hjk).1
        have hlt := witness_strictMono r (i + 1) (j + 1) (by omega) (by omega) (by omega)
        omega
      have hf_lt : ∀ i, i < k + 1 → f i < x := by
        intro i hi
        have h1 := (hf_eq i hi).1
        have hlt := non_phi_gt_witness r (i + 1) z (by omega) (by omega) (by omega) hPz hnot
        omega
      have hf_p : ∀ i, i < k + 1 → decP r (f i) = true := by
        intro i hi
        simp only [decP, decide_eq_true_eq]
        exact (hf_eq i hi).2
      have hge := filter_range_length_ge_of_inj f (decP r) hf_mono hf_lt hf_p
      have hlen : ((List.range x).filter (decP r)).length = k := hx.2.2
      omega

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
  by_cases h0 : r = 0
  · subst h0
    refine ⟨1, by omega, ?_⟩
    rw [variation_eq_listVar, digits_three_eq 1 (by omega)]
    simp [Nat.digits_zero, listVar_singleton]
  · by_cases he : r % 2 = 0
    · let l := alt02 (r / 2) ++ [1]
      have hm : 0 < r / 2 := by omega
      have hne1 := alt02_ne_nil (r / 2) hm
      have hne : l ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hlt : ∀ d ∈ l, d < 3 := by
        intro d hd
        simp only [l, List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | rfl
        · exact alt02_lt _ d h1
        · omega
      have hgl : l.getLast hne = 1 := by
        simp only [l]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hdig : Nat.digits 3 (val3 l) = l := digits_val3 l hlt (fun _ => by rw [hgl]; omega)
      refine ⟨val3 l, val3_pos_of_ne_nil l hne (by rw [hgl]; omega), ?_⟩
      rw [variation_eq_listVar, hdig]
      simp only [l]
      rw [listVar_append _ _ hne1 (List.cons_ne_nil _ _), alt02_listVar,
        alt02_getLast (r / 2) hm, listVar_singleton]
      simp only [List.head_cons]
      omega
    · have hne : alt02 (r / 2) ++ [2, 1] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hlt : ∀ d ∈ alt02 (r / 2) ++ [2, 1], d < 3 := by
        intro d hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h1 | (rfl | rfl)
        · exact alt02_lt _ d h1
        · omega
        · omega
      have hgl : (alt02 (r / 2) ++ [2, 1]).getLast hne = 1 := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hdig : Nat.digits 3 (val3 (alt02 (r / 2) ++ [2, 1])) = alt02 (r / 2) ++ [2, 1] :=
        digits_val3 _ hlt (fun _ => by rw [hgl]; omega)
      refine ⟨val3 (alt02 (r / 2) ++ [2, 1]), val3_pos_of_ne_nil _ hne (by rw [hgl]; omega), ?_⟩
      rw [variation_eq_listVar, hdig]
      cases hm : r / 2 with
      | zero =>
        simp only [alt02, List.nil_append]
        have : listVar [2, 1] = 1 := rfl
        omega
      | succ m' =>
        have hne1 := alt02_ne_nil (m' + 1) (by omega)
        rw [listVar_append _ _ hne1 (List.cons_ne_nil _ _), alt02_listVar,
          alt02_getLast (m' + 1) (by omega)]
        have h1 : listVar [2, 1] = 1 := rfl
        rw [h1]
        simp only [List.head_cons]
        omega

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
        c (n + 3) + 9 * c n = c (n + 2) + 9 * c (n + 1) := by
  intro k
  choose c hc using fun r => exists_isEntry r k
  refine ⟨c, hc, 2 * k + 4, ?_⟩
  intro n hn
  have h0 : c (n + 2) = 9 * c n + 2 :=
    isEntry_unique (hc (n + 2)) (isEntry_step n k (c n) hn (hc n))
  have h1 : c (n + 3) = 9 * c (n + 1) + 2 :=
    isEntry_unique (hc (n + 3)) (isEntry_step (n + 1) k (c (n + 1)) (by omega) (hc (n + 1)))
  omega

end OMA.P_oeis_a297442

theorem OMA.solution : type_of% @OMA.S_oeis_a297442.main := OMA.P_oeis_a297442.main_proof
