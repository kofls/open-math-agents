import OMAStatements.S_mo_315652

open Polynomial Finset

namespace OMA.S_mo_315652.Proof

private lemma iter_derivative_X_pow (i k : ℕ) :
    (derivative^[k] (X ^ i : ℤ[X])) = C ((Nat.descFactorial i k : ℕ) : ℤ) * X ^ (i - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow, Nat.descFactorial_succ]
    push_cast
    rw [← mul_assoc, ← map_mul]
    congr 1
    rw [mul_comm]

private lemma iter_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[k] (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Function.iterate_succ_apply']

private lemma eval_iter_derivative_geometric (n k : ℕ) (a : ℤ) :
    (derivative^[k] (geometric n)).eval a =
      ∑ i ∈ Finset.range n, ((Nat.descFactorial i k : ℕ) : ℤ) * a ^ (i - k) := by
  unfold geometric
  rw [iter_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iter_derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

private lemma iter_derivative_X_sub_one_mul (f : ℤ[X]) (k : ℕ) :
    derivative^[k + 1] ((X - 1) * f) =
      (X - 1) * derivative^[k + 1] f + C ((k + 1 : ℕ) : ℤ) * derivative^[k] f := by
  induction k with
  | zero =>
    simp [derivative_mul]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, derivative_mul, derivative_sub, derivative_X,
      derivative_one, sub_zero, one_mul, derivative_C_mul]
    have h1 : derivative (derivative^[k + 1] f) = derivative^[k + 2] f :=
      (Function.iterate_succ_apply' derivative (k + 1) f).symm
    have h2 : derivative (derivative^[k] f) = derivative^[k + 1] f :=
      (Function.iterate_succ_apply' derivative k f).symm
    rw [h1, h2]
    push_cast
    simp only [map_add, map_one]
    ring

private lemma iter_derivative_X_pow_sub_one (n k : ℕ) :
    derivative^[k + 1] (X ^ n - 1 : ℤ[X]) =
      C ((Nat.descFactorial n (k + 1) : ℕ) : ℤ) * X ^ (n - (k + 1)) := by
  rw [Function.iterate_succ_apply, map_sub, derivative_one, sub_zero, ← Function.iterate_succ_apply]
  exact iter_derivative_X_pow n (k + 1)

private lemma descFactorial_add (n k m : ℕ) :
    Nat.descFactorial n (k + m) = Nat.descFactorial n k * Nat.descFactorial (n - k) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : n - (k + m) = n - k - m := (Nat.sub_sub n k m).symm
    rw [hsub]
    ring

private lemma descFactorial_succ_left (n k : ℕ) :
    Nat.descFactorial n (k + 1) = n * Nat.descFactorial (n - 1) k := by
  have h := descFactorial_add n 1 k
  rw [add_comm] at h
  simpa [Nat.descFactorial_succ] using h

private lemma dvd_descFactorial_succ (n k : ℕ) : n ∣ Nat.descFactorial n (k + 1) := by
  rw [descFactorial_succ_left]
  exact dvd_mul_right n _

private lemma case_not_congr_one {n p e : ℕ} (hp : p.Prime) (hpe : p ^ e ∣ n)
    {a : ℤ} (han : a ^ n ≡ 1 [ZMOD (n : ℤ)]) (ha : ¬ ((p : ℤ) ∣ a - 1)) :
    ∀ k : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (derivative^[k] (geometric n)).eval a := by
  have hpe_int : ((p ^ e : ℕ) : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpe
  have hcop_p : IsCoprime (a - 1) (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr ha).symm
  have hcop : IsCoprime (a - 1) ((p ^ e : ℕ) : ℤ) := by
    push_cast
    exact hcop_p.pow_right
  intro k
  induction k with
  | zero =>
    have hgeom : (X - 1 : ℤ[X]) * geometric n = X ^ n - 1 := by
      unfold geometric
      rw [mul_comm]
      exact geom_sum_mul X n
    have hev := congrArg (Polynomial.eval a) hgeom
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, Function.iterate_zero, id_eq] at hev ⊢
    have hdiv : (n : ℤ) ∣ a ^ n - 1 := by
      have := han.symm.dvd
      simpa using this
    have hdiv_pe : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (geometric n).eval a := by
      rw [hev]
      exact dvd_trans hpe_int hdiv
    exact hcop.symm.dvd_of_dvd_mul_left hdiv_pe
  | succ k ih =>
    have hgeom : (X - 1 : ℤ[X]) * geometric n = X ^ n - 1 := by
      unfold geometric
      rw [mul_comm]
      exact geom_sum_mul X n
    have hder := congrArg (derivative^[k + 1]) hgeom
    rw [iter_derivative_X_sub_one_mul, iter_derivative_X_pow_sub_one] at hder
    have hev := congrArg (Polynomial.eval a) hder
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow] at hev
    have hrhs_div : ((p ^ e : ℕ) : ℤ) ∣
        ((Nat.descFactorial n (k + 1) : ℕ) : ℤ) * a ^ (n - (k + 1)) := by
      have hn_dvd : (n : ℤ) ∣ ((Nat.descFactorial n (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_descFactorial_succ n k
      exact dvd_mul_of_dvd_left (dvd_trans hpe_int hn_dvd) _
    rw [← hev] at hrhs_div
    have hsecond : ((p ^ e : ℕ) : ℤ) ∣ ((k + 1 : ℕ) : ℤ) * (derivative^[k] (geometric n)).eval a :=
      dvd_mul_of_dvd_right ih _
    have hfirst : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (derivative^[k + 1] (geometric n)).eval a := by
      have := dvd_sub hrhs_div hsecond
      simpa [add_sub_cancel_right] using this
    exact hcop.symm.dvd_of_dvd_mul_left hfirst

private lemma descFactorial_eq_choose_mul_factorial (n r : ℕ) :
    Nat.descFactorial n r = n.choose r * r.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma descFactorial_mul_choose (i k m : ℕ) :
    Nat.descFactorial i k * (i - k).choose m = Nat.descFactorial (k + m) k * i.choose (k + m) := by
  have hm_pos : 0 < m.factorial := Nat.factorial_pos m
  apply Nat.eq_of_mul_eq_mul_right hm_pos
  have hlhs : Nat.descFactorial i k * (i - k).choose m * m.factorial =
      Nat.descFactorial i (k + m) := by
    rw [mul_assoc, ← descFactorial_eq_choose_mul_factorial, ← descFactorial_add]
  have hrhs : Nat.descFactorial (k + m) k * i.choose (k + m) * m.factorial =
      Nat.descFactorial i (k + m) := by
    have hkm : Nat.descFactorial (k + m) k * m.factorial = (k + m).factorial := by
      have h1 := descFactorial_add (k + m) k m
      rw [show k + m - k = m from Nat.add_sub_cancel_left k m, Nat.descFactorial_self,
        Nat.descFactorial_self] at h1
      exact h1.symm
    calc Nat.descFactorial (k + m) k * i.choose (k + m) * m.factorial
        = i.choose (k + m) * (Nat.descFactorial (k + m) k * m.factorial) := by ring
      _ = i.choose (k + m) * (k + m).factorial := by rw [hkm]
      _ = Nat.descFactorial i (k + m) := (descFactorial_eq_choose_mul_factorial i (k + m)).symm
  rw [hlhs, hrhs]

private lemma sum_range_choose_hockey (n r : ℕ) :
    ∑ i ∈ Finset.range n, i.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma taylor_geometric (n k : ℕ) (d : ℤ) :
    (derivative^[k] (geometric n)).eval (1 + d) =
      ∑ m ∈ Finset.range (n - k),
        ((Nat.descFactorial (k + m) k * n.choose (k + m + 1) : ℕ) : ℤ) * d ^ m := by
  rw [eval_iter_derivative_geometric]
  have h1 : ∀ i ∈ Finset.range n,
      ((Nat.descFactorial i k : ℕ) : ℤ) * (1 + d) ^ (i - k) =
        ∑ m ∈ Finset.range (n - k),
          ((Nat.descFactorial i k * (i - k).choose m : ℕ) : ℤ) * d ^ m := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    by_cases hik : k ≤ i
    · rw [add_comm 1 d, add_pow, Finset.mul_sum]
      have hsub : Finset.range (i - k + 1) ⊆ Finset.range (n - k) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        simp only [one_pow, mul_one, Nat.cast_mul]
        ring
      · intro m hm hnot
        have hmgt : i - k < m := by
          have := Finset.mem_range.mp hm
          have := Finset.mem_range.not.mp hnot
          omega
        simp [Nat.choose_eq_zero_of_lt hmgt]
    · have h0 : Nat.descFactorial i k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hik)
      simp [h0]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  have h2 : ∑ i ∈ Finset.range n, ((Nat.descFactorial i k * (i - k).choose m : ℕ) : ℤ) =
      ((Nat.descFactorial (k + m) k * ∑ i ∈ Finset.range n, i.choose (k + m) : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact_mod_cast descFactorial_mul_choose i k m
  rw [h2, sum_range_choose_hockey]

private lemma two_pow_pred_ge : ∀ v : ℕ, 2 ≤ v → v ≤ 2 ^ (v - 1) := by
  intro v hv
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hv2 : v = 1
    · subst hv2; decide
    · have hvge : 2 ≤ v := by omega
      have h1 := ih hvge
      have hsub : v + 1 - 1 = (v - 1) + 1 := by omega
      rw [hsub, pow_succ]
      omega

private lemma descFactorial_eq_prod_Icc (k m : ℕ) :
    Nat.descFactorial (k + m) k = ∏ j ∈ Finset.Icc (m + 1) (k + m), j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k + 1 + m = (k + m) + 1 := by omega
    rw [h1, descFactorial_succ_left, show k + m + 1 - 1 = k + m by omega, ih]
    have hIcc : Finset.Icc (m + 1) (k + m + 1) = insert (k + m + 1) (Finset.Icc (m + 1) (k + m)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert]
    simp only [Finset.mem_Icc]
    omega

private lemma higher_term_val {p k m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (k + m + 1).factorization p ≤ (Nat.descFactorial (k + m) k).factorization p + m := by
  set r := k + m + 1
  set v := r.factorization p
  by_cases hvm : v ≤ m
  · omega
  have hv_ge : 2 ≤ v := by omega
  have hr_pos : 0 < r := by omega
  have hpv_dvd : p ^ v ∣ r := Nat.ordProj_dvd r p
  have hpv_le : p ^ v ≤ r := Nat.le_of_dvd hr_pos hpv_dvd
  let S : Finset ℕ := (Finset.Ico 1 v).image (fun s => r - p ^ s)
  have hS_inj : Set.InjOn (fun s => r - p ^ s) (Finset.Ico 1 v : Set ℕ) := by
    intro s1 hs1 s2 hs2 heq
    dsimp only at heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hs1 hs2
    have hle1 : p ^ s1 ≤ r := le_trans (Nat.pow_le_pow_right hp.pos hs1.2.le) hpv_le
    have hle2 : p ^ s2 ≤ r := le_trans (Nat.pow_le_pow_right hp.pos hs2.2.le) hpv_le
    have hp_eq : p ^ s1 = p ^ s2 := by omega
    exact Nat.pow_right_injective hp.two_le hp_eq
  have hS_card : S.card = v - 1 := by
    rw [Finset.card_image_of_injOn hS_inj, Nat.card_Ico]
  have hS_sub : S ⊆ Finset.Icc (m + 1) (k + m) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_Ico] at hs
    rw [Finset.mem_Icc]
    have hps_ge2 : 2 ≤ p ^ s :=
      le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos hs.1)
    have hps_le : p ^ s ≤ p ^ (v - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hpow_diff : p ^ (v - 1) + 2 ^ (v - 1) ≤ p ^ v := by
      have h1 : p ^ v = p * p ^ (v - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : 2 ^ (v - 1) ≤ p ^ (v - 1) := Nat.pow_le_pow_left hp.two_le _
      have h3 : 2 * p ^ (v - 1) ≤ p * p ^ (v - 1) := Nat.mul_le_mul_right _ hp.two_le
      omega
    have hv_le_pow : v ≤ 2 ^ (v - 1) := two_pow_pred_ge v hv_ge
    constructor <;> omega
  have hS_dvd : ∀ x ∈ S, p ∣ x := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_Ico] at hs
    have hp_r : p ∣ r := dvd_trans (dvd_pow_self p (by omega : v ≠ 0)) hpv_dvd
    have hp_ps : p ∣ p ^ s := dvd_pow_self p (by omega : s ≠ 0)
    exact Nat.dvd_sub hp_r hp_ps
  have hprod_dvd : p ^ (v - 1) ∣ ∏ j ∈ Finset.Icc (m + 1) (k + m), j := by
    have h1 : p ^ S.card ∣ ∏ x ∈ S, x := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hS_dvd
    rw [hS_card] at h1
    exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset S (Finset.Icc (m + 1) (k + m)) id hS_sub)
  rw [← descFactorial_eq_prod_Icc] at hprod_dvd
  have hdesc_ne : Nat.descFactorial (k + m) k ≠ 0 :=
    (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hv_le_fact : v - 1 ≤ (Nat.descFactorial (k + m) k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hdesc_ne).mp hprod_dvd
  omega

private lemma higher_term_dvd {n p k m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hkm : k + m + 1 ≤ n) :
    p ^ (n.factorization p) ∣ Nat.descFactorial (k + m) k * n.choose (k + m + 1) * p ^ m := by
  set r := k + m + 1
  have hr_pos : 0 < r := by omega
  have hmul : r * (Nat.descFactorial (k + m) k * n.choose r * p ^ m) =
      n * (n - 1).choose (k + m) * (Nat.descFactorial (k + m) k * p ^ m) := by
    have hch : r * n.choose r = n * (n - 1).choose (k + m) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k + m)
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at h
      simpa [r, mul_comm] using h.symm
    calc r * (Nat.descFactorial (k + m) k * n.choose r * p ^ m)
        = (r * n.choose r) * (Nat.descFactorial (k + m) k * p ^ m) := by ring
      _ = n * (n - 1).choose (k + m) * (Nat.descFactorial (k + m) k * p ^ m) := by rw [hch]
  have hch_ne : n.choose r ≠ 0 := (Nat.choose_pos hkm).ne'
  have hdesc_ne : Nat.descFactorial (k + m) k ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hterm_ne : Nat.descFactorial (k + m) k * n.choose r * p ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdesc_ne hch_ne) (pow_ne_zero m hp.ne_zero)
  have hne_rhs1 : n * (n - 1).choose (k + m) ≠ 0 :=
    mul_ne_zero (by omega) (Nat.choose_pos (by omega)).ne'
  have hne_rhs2 : Nat.descFactorial (k + m) k * p ^ m ≠ 0 :=
    mul_ne_zero hdesc_ne (pow_ne_zero m hp.ne_zero)
  rw [hp.pow_dvd_iff_le_factorization hterm_ne]
  have hfact := congrArg (fun x => x.factorization p) hmul
  rw [Nat.factorization_mul hr_pos.ne' hterm_ne, Nat.factorization_mul hne_rhs1 hne_rhs2,
    Nat.factorization_mul (by omega) (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul hdesc_ne (pow_ne_zero m hp.ne_zero)] at hfact
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one] at hfact
  have hval : r.factorization p ≤ (Nat.descFactorial (k + m) k).factorization p + m :=
    higher_term_val (p := p) (k := k) (m := m) hp hm
  omega

private lemma case_congr_one_iff {n p k : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hk : k < n)
    {a : ℤ} (ha : (p : ℤ) ∣ a - 1) :
    (((p ^ (n.factorization p) : ℕ) : ℤ) ∣ (derivative^[k] (geometric n)).eval a) ↔
      p ^ (n.factorization p) ∣ k.factorial * n.choose (k + 1) := by
  set d := a - 1
  have ha_eq : a = 1 + d := by ring
  rw [ha_eq, taylor_geometric]
  have hnk : 0 < n - k := by omega
  have hsplit : ∑ m ∈ Finset.range (n - k),
        ((Nat.descFactorial (k + m) k * n.choose (k + m + 1) : ℕ) : ℤ) * d ^ m =
      ((k.factorial * n.choose (k + 1) : ℕ) : ℤ) +
        ∑ m ∈ (Finset.range (n - k)).erase 0,
          ((Nat.descFactorial (k + m) k * n.choose (k + m + 1) : ℕ) : ℤ) * d ^ m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hnk)]
    simp [Nat.descFactorial_self]
  rw [hsplit]
  have htail : ((p ^ (n.factorization p) : ℕ) : ℤ) ∣
      ∑ m ∈ (Finset.range (n - k)).erase 0,
        ((Nat.descFactorial (k + m) k * n.choose (k + m + 1) : ℕ) : ℤ) * d ^ m := by
    refine Finset.dvd_sum (fun m hm => ?_)
    have hm_ne : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hm_lt : m < n - k := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    have hpm_dvd : ((p ^ m : ℕ) : ℤ) ∣ d ^ m := by
      push_cast
      exact pow_dvd_pow_of_dvd ha m
    rcases hpm_dvd with ⟨t, ht⟩
    rw [ht, ← mul_assoc]
    refine dvd_mul_of_dvd_left ?_ t
    exact_mod_cast higher_term_dvd hp hn (by omega) (by omega)
  rw [dvd_add_left htail]
  exact Int.ofNat_dvd

private lemma dvd_factorial_of_composite_ne_four {m : ℕ} (hm1 : 1 ≤ m) (h4 : m ≠ 4)
    (hnp : ¬ m.Prime) : m ∣ (m - 1).factorial := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; simp
  have hm2 : 2 ≤ m := by omega
  set q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  rcases hq_dvd with ⟨r, hr⟩
  have hq_lt : q < m := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) with h | h
    · exact h
    · exfalso; exact hnp (h ▸ hq_prime)
  have hr_ge2 : 2 ≤ r := by nlinarith
  have hr_lt : r < m := by nlinarith [hq_prime.two_le]
  by_cases hqr : q = r
  · rw [← hqr] at hr
    have hq_ge3 : 3 ≤ q := by
      have hq2 := hq_prime.two_le
      by_contra hlt
      have hqeq : q = 2 := by omega
      rw [hqeq] at hr
      omega
    have h2q_le : 2 * q ≤ m - 1 := by
      have : 2 * q + 1 ≤ q * q := by nlinarith
      omega
    have hq_le : q ≤ m - 1 := by omega
    have hprod_dvd : q * (2 * q) ∣ (m - 1).factorial := by
      have hsub : ({q, 2 * q} : Finset ℕ) ⊆ Finset.Icc 1 (m - 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Icc]
        rcases hx with rfl | rfl <;> omega
      have hne : q ≠ 2 * q := by omega
      have h1 : ∏ x ∈ ({q, 2 * q} : Finset ℕ), x ∣ ∏ x ∈ Finset.Icc 1 (m - 1), x :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub
      rw [Finset.prod_pair hne] at h1
      have hfac : ∏ x ∈ Finset.Icc 1 (m - 1), x = (m - 1).factorial := by
        simpa [Nat.descFactorial_self] using (descFactorial_eq_prod_Icc (m - 1) 0).symm
      rw [hfac] at h1
      exact h1
    have hqq : q * q ∣ q * (2 * q) := ⟨2, by ring⟩
    exact dvd_trans (by rw [hr]; exact hqq) hprod_dvd
  · have hsub : ({q, r} : Finset ℕ) ⊆ Finset.Icc 1 (m - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      have hq2 := hq_prime.two_le
      rcases hx with rfl | rfl <;> omega
    have h1 : ∏ x ∈ ({q, r} : Finset ℕ), x ∣ ∏ x ∈ Finset.Icc 1 (m - 1), x :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    rw [Finset.prod_pair hqr] at h1
    have hfac : ∏ x ∈ Finset.Icc 1 (m - 1), x = (m - 1).factorial := by
      simpa [Nat.descFactorial_self] using (descFactorial_eq_prod_Icc (m - 1) 0).symm
    rw [hfac, ← hr] at h1
    exact h1

private lemma nat_dvd_int_iff_prime_pow {n : ℕ} (hn : 1 ≤ n) (X : ℤ) :
    ((n : ℤ) ∣ X) ↔ ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ (n.factorization p) : ℕ) : ℤ) ∣ X := by
  constructor
  · intro h p _ _
    exact dvd_trans (by exact_mod_cast Nat.ordProj_dvd n p) h
  · intro h
    have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self (by omega)
    rw [← hprod, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => ?_)
    · intro p hp q hq hpq
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
        ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    · exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

private lemma main_term_dvd_of_coprime {n p k : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (_hk : k < n)
    (hnp : ¬ p ∣ k + 1) : p ^ (n.factorization p) ∣ k.factorial * n.choose (k + 1) := by
  have hmul : (k + 1) * (k.factorial * n.choose (k + 1)) = n * (n - 1).choose k * k.factorial := by
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at h
    calc (k + 1) * (k.factorial * n.choose (k + 1))
        = (n.choose (k + 1) * (k + 1)) * k.factorial := by ring
      _ = (n * (n - 1).choose k) * k.factorial := by rw [← h]
      _ = n * (n - 1).choose k * k.factorial := by ring
  have hdvd : p ^ (n.factorization p) ∣ (k + 1) * (k.factorial * n.choose (k + 1)) := by
    rw [hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.ordProj_dvd n p) _) _
  have hcop : Nat.Coprime (p ^ (n.factorization p)) (k + 1) :=
    (hp.coprime_iff_not_dvd.mpr hnp).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma main_term_not_dvd_prime {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : 1 ≤ n) :
    ¬ q ^ (n.factorization q) ∣ (q - 1).factorial * n.choose q := by
  intro hdvd
  have hq_le : q ≤ n := Nat.le_of_dvd (by omega) hqn
  have hmul : q * ((q - 1).factorial * n.choose q) = n * Nat.descFactorial (n - 1) (q - 1) := by
    have hch := Nat.add_one_mul_choose_eq (n - 1) (q - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hq2 := hq.two_le
    have hq1 : q - 1 + 1 = q := by omega
    rw [hn1, hq1] at hch
    calc q * ((q - 1).factorial * n.choose q)
        = (n.choose q * q) * (q - 1).factorial := by ring
      _ = (n * (n - 1).choose (q - 1)) * (q - 1).factorial := by rw [← hch]
      _ = n * ((n - 1).choose (q - 1) * (q - 1).factorial) := by ring
      _ = n * Nat.descFactorial (n - 1) (q - 1) := by rw [← descFactorial_eq_choose_mul_factorial]
  have hdvd2 : q ^ (n.factorization q + 1) ∣ n * Nat.descFactorial (n - 1) (q - 1) := by
    rw [← hmul, pow_succ']
    exact mul_dvd_mul_left q hdvd
  have hnd : ¬ q ∣ Nat.descFactorial (n - 1) (q - 1) := by
    have hprod : Nat.descFactorial (n - 1) (q - 1) =
        ∏ j ∈ Finset.Icc (n - q + 1) (n - 1), j := by
      have h := descFactorial_eq_prod_Icc (q - 1) (n - q)
      have hq2 := hq.two_le
      have heq : q - 1 + (n - q) = n - 1 := by omega
      rw [heq] at h
      exact h
    rw [hprod]
    intro hqprod
    obtain ⟨j, hj, hqj⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqprod
    rw [Finset.mem_Icc] at hj
    have hsub : q ∣ n - j := Nat.dvd_sub hqn hqj
    have hpos : 0 < n - j := by omega
    have hlt : n - j < q := by omega
    have := Nat.le_of_dvd hpos hsub
    omega
  have hcop : Nat.Coprime (q ^ (n.factorization q + 1)) (Nat.descFactorial (n - 1) (q - 1)) :=
    (hq.coprime_iff_not_dvd.mpr hnd).pow_left _
  have hqn1 : q ^ (n.factorization q + 1) ∣ n := hcop.dvd_of_dvd_mul_right hdvd2
  have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hqn1
  omega

private lemma main_term_four_case {n : ℕ} (hn : 4 ≤ n) (h4n : 4 ∣ n) :
    ¬ 2 ^ (n.factorization 2) ∣ (3 : ℕ).factorial * n.choose 4 := by
  intro hdvd
  have hmul : 4 * ((3 : ℕ).factorial * n.choose 4) = n * ((n - 1) * (n - 2) * (n - 3)) := by
    have hch := Nat.add_one_mul_choose_eq (n - 1) 3
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at hch
    have hdesc : Nat.descFactorial (n - 1) 3 = (n - 1) * (n - 2) * (n - 3) := by
      simp [Nat.descFactorial_succ]
      have h1 : n - 1 - 1 = n - 2 := by omega
      have h2 : n - 1 - 2 = n - 3 := by omega
      rw [h1, h2]
      ring
    calc 4 * ((3 : ℕ).factorial * n.choose 4)
        = (n.choose 4 * 4) * (3 : ℕ).factorial := by ring
      _ = (n * (n - 1).choose 3) * (3 : ℕ).factorial := by rw [← hch]
      _ = n * ((n - 1).choose 3 * (3 : ℕ).factorial) := by ring
      _ = n * Nat.descFactorial (n - 1) 3 := by rw [← descFactorial_eq_choose_mul_factorial]
      _ = n * ((n - 1) * (n - 2) * (n - 3)) := by rw [hdesc]
  have hdvd2 : 2 ^ (n.factorization 2 + 2) ∣ n * ((n - 1) * (n - 2) * (n - 3)) := by
    rw [← hmul, pow_add, mul_comm (2 ^ n.factorization 2)]
    exact mul_dvd_mul_left 4 hdvd
  have hne : n * ((n - 1) * (n - 2) * (n - 3)) ≠ 0 := by
    refine mul_ne_zero (by omega) (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega))
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd2
  rw [Nat.factorization_mul (by omega) (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)),
    Nat.factorization_mul (mul_ne_zero (by omega) (by omega)) (by omega),
    Nat.factorization_mul (by omega) (by omega)] at hle
  simp only [Finsupp.add_apply] at hle
  have hodd1 : (n - 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hodd3 : (n - 3).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hv2 : (n - 2).factorization 2 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ^ 2 ∣ n - 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    omega
  omega

private lemma main_term_four_not_dvd4 {n : ℕ} (hn : 1 ≤ n) (hk : 3 < n) (h4n : ¬ 4 ∣ n) :
    2 ^ (n.factorization 2) ∣ (3 : ℕ).factorial * n.choose 4 := by
  by_cases h2n : ¬ 2 ∣ n
  · rw [Nat.factorization_eq_zero_of_not_dvd h2n, pow_zero]
    exact one_dvd _
  push_neg at h2n
  have hf1 : n.factorization 2 = 1 := by
    have hge1 : 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2n)
    have hlt2 : n.factorization 2 < 2 := by
      by_contra hge2
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (not_lt.mp hge2)
      exact h4n (by simpa using this)
    omega
  rw [hf1, pow_one]
  have hmul : 4 * ((3 : ℕ).factorial * n.choose 4) = n * ((n - 1) * (n - 2) * (n - 3)) := by
    have hch := Nat.add_one_mul_choose_eq (n - 1) 3
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at hch
    have hdesc : Nat.descFactorial (n - 1) 3 = (n - 1) * (n - 2) * (n - 3) := by
      simp [Nat.descFactorial_succ]
      have h1 : n - 1 - 1 = n - 2 := by omega
      have h2 : n - 1 - 2 = n - 3 := by omega
      rw [h1, h2]
      ring
    calc 4 * ((3 : ℕ).factorial * n.choose 4)
        = (n.choose 4 * 4) * (3 : ℕ).factorial := by ring
      _ = (n * (n - 1).choose 3) * (3 : ℕ).factorial := by rw [← hch]
      _ = n * ((n - 1).choose 3 * (3 : ℕ).factorial) := by ring
      _ = n * Nat.descFactorial (n - 1) 3 := by rw [← descFactorial_eq_choose_mul_factorial]
      _ = n * ((n - 1) * (n - 2) * (n - 3)) := by rw [hdesc]
  have h8 : 8 ∣ n * ((n - 1) * (n - 2) * (n - 3)) := by
    have h4sub : 4 ∣ n - 2 := by omega
    rcases h2n with ⟨u, hu⟩
    rcases h4sub with ⟨v, hv⟩
    refine ⟨u * ((n - 1) * v * (n - 3)), ?_⟩
    rw [hv, hu]
    ring
  rw [← hmul] at h8
  rcases h8 with ⟨t, ht⟩
  exact ⟨t, by omega⟩

private lemma main_proof : ∀ n k : ℕ, 1 ≤ n → k ≤ n → ∀ a : ℤ, a ^ n ≡ 1 [ZMOD (n : ℤ)] →
    (((n : ℤ) ∣ (derivative^[k] (geometric n)).eval a) ↔
      (k + 1 ≠ 4 ∧ ¬ (k + 1).Prime) ∨ (k + 1 = 4 ∧ ¬ 4 ∣ n) ∨
        ((k + 1).Prime ∧ (¬ (k + 1) ∣ n ∨ ¬ a ≡ 1 [ZMOD ((k + 1 : ℕ) : ℤ)]))) := by
  intro n k hn hkn a han
  by_cases hkeq : k = n
  · subst k
    have hlhs : (derivative^[n] (geometric n)).eval a = 0 := by
      rw [eval_iter_derivative_geometric]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hin : i < n := Finset.mem_range.mp hi
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hin]
    rw [hlhs]
    refine ⟨fun _ => ?_, fun _ => dvd_zero _⟩
    by_cases hp : (n + 1).Prime
    · right; right; refine ⟨hp, Or.inl ?_⟩
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · by_cases h4 : n + 1 = 4
      · right; left; refine ⟨h4, ?_⟩
        omega
      · left; exact ⟨h4, hp⟩
  have hk_lt : k < n := lt_of_le_of_ne hkn hkeq
  rw [nat_dvd_int_iff_prime_pow hn]
  constructor
  · intro hall
    by_cases hp : (k + 1).Prime
    · right; right; refine ⟨hp, ?_⟩
      by_cases hdvd : (k + 1) ∣ n
      · right
        intro hcong
        have ha_dvd : ((k + 1 : ℕ) : ℤ) ∣ a - 1 := by
          have := hcong.symm.dvd
          simpa using this
        have hpe := hall (k + 1) hp hdvd
        rw [case_congr_one_iff hp hn hk_lt ha_dvd] at hpe
        have hnot := main_term_not_dvd_prime hp hdvd hn
        have hksub : k + 1 - 1 = k := by omega
        rw [hksub] at hnot
        exact hnot hpe
      · exact Or.inl hdvd
    · by_cases h4 : k + 1 = 4
      · right; left; refine ⟨h4, ?_⟩
        intro h4n
        have h2n : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4n
        have h2a : (2 : ℤ) ∣ a - 1 := by
          have h2n_int : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h2n
          have han_dvd : (n : ℤ) ∣ a ^ n - 1 := by simpa using han.symm.dvd
          have han2 : (2 : ℤ) ∣ a ^ n - 1 := dvd_trans h2n_int han_dvd
          by_contra hodd
          have h2a0 : (2 : ℤ) ∣ a := by omega
          have h2an : (2 : ℤ) ∣ a ^ n := dvd_pow h2a0 (by omega)
          have h21 : (2 : ℤ) ∣ 1 := by
            have := dvd_sub h2an han2
            simpa using this
          omega
        have hpe := hall 2 Nat.prime_two h2n
        rw [case_congr_one_iff Nat.prime_two hn hk_lt h2a] at hpe
        have hk3 : k = 3 := by omega
        subst hk3
        exact main_term_four_case (by omega) h4n hpe
      · left; exact ⟨h4, hp⟩
  · intro hrhs p hp hpn
    by_cases ha : (p : ℤ) ∣ a - 1
    · rw [case_congr_one_iff hp hn hk_lt ha]
      rcases hrhs with ⟨h4, hnp⟩ | ⟨h4, h4n⟩ | ⟨hkp, hcond⟩
      · have hkdvd : (k + 1) ∣ k.factorial := by
          simpa [Nat.add_sub_cancel] using dvd_factorial_of_composite_ne_four (by omega) h4 hnp
        have hmul : (k + 1) * (k.factorial * n.choose (k + 1)) = n * (n - 1).choose k * k.factorial := by
          have h := Nat.add_one_mul_choose_eq (n - 1) k
          have hn1 : n - 1 + 1 = n := by omega
          rw [hn1] at h
          calc (k + 1) * (k.factorial * n.choose (k + 1))
              = (n.choose (k + 1) * (k + 1)) * k.factorial := by ring
            _ = (n * (n - 1).choose k) * k.factorial := by rw [← h]
            _ = n * (n - 1).choose k * k.factorial := by ring
        rcases hkdvd with ⟨t, ht⟩
        have hnt : n ∣ k.factorial * n.choose (k + 1) := by
          refine ⟨(n - 1).choose k * t, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1)
          rw [hmul, ht]
          ring
        exact dvd_trans (Nat.ordProj_dvd n p) hnt
      · have hk3 : k = 3 := by omega
        subst hk3
        by_cases hp2 : p = 2
        · subst hp2
          exact main_term_four_not_dvd4 hn hk_lt h4n
        · refine main_term_dvd_of_coprime hp hn hk_lt ?_
          intro hp4
          have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp4
          have hp2' := hp.two_le
          interval_cases p
          · exact hp2 rfl
          · exact absurd hp4 (by decide)
          · exact absurd hp (by decide)
      · by_cases hpq : p = k + 1
        · subst hpq
          rcases hcond with hndvd | hnc
          · exact absurd hpn hndvd
          · exfalso
            apply hnc
            exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr ha)
        · refine main_term_dvd_of_coprime hp hn hk_lt ?_
          intro hpk
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hkp).mp hpk)
    · exact case_not_congr_one hp (Nat.ordProj_dvd n p) han ha k

end OMA.S_mo_315652.Proof

theorem OMA.solution : type_of% @OMA.S_mo_315652.main :=
  OMA.S_mo_315652.Proof.main_proof
