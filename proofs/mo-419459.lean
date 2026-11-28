import OMAStatements.S_mo_419459
import Mathlib.Data.Nat.Choose.Lucas

namespace OMA.Proof_mo_419459

open OMA.S_mo_419459

private lemma central_not_dvd_step {p m : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ (m + m).choose m) :
    m % p < (p + 1) / 2 ∧ ¬ p ∣ (m / p + m / p).choose (m / p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m + m) (k := m)
  have hmod_ne : (m + m).choose m % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hrhs_ne : (((m + m) % p).choose (m % p) * ((m + m) / p).choose (m / p)) % p ≠ 0 := by
    rw [← hluc]; exact hmod_ne
  have hlt : m % p < (p + 1) / 2 := by
    by_contra hge
    have hmp_lt : m % p < p := Nat.mod_lt m hp.pos
    have h2ge : p ≤ 2 * (m % p) := by omega
    have hrem : (m + m) % p = 2 * (m % p) - p := by
      have hm_eq : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      have h1 : m + m = p * (2 * (m / p) + 1) + (2 * (m % p) - p) := by
        zify [h2ge]; linarith
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hch0 : ((m + m) % p).choose (m % p) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, zero_mul, Nat.zero_mod] at hrhs_ne
    exact hrhs_ne rfl
  have hdiv : (m + m) / p = m / p + m / p := by
    have hm_eq : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
    have h2lt : 2 * (m % p) < p := by omega
    have h1 : m + m = 2 * (m % p) + p * (m / p + m / p) := by linarith
    rw [h1, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h2lt, zero_add]
  refine ⟨hlt, ?_⟩
  intro hdvd
  rw [hdiv] at hrhs_ne
  apply hrhs_ne
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)

private lemma card_central_not_dvd (p : ℕ) (hp : p.Prime) :
    ∀ k : ℕ, ((Finset.range (p ^ k)).filter (fun m => ¬ p ∣ (m + m).choose m)).card ≤
      ((p + 1) / 2) ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    calc ((Finset.range 1).filter (fun m => ¬ p ∣ (m + m).choose m)).card
        ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ k ih =>
    let S := (Finset.range (p ^ (k + 1))).filter (fun m => ¬ p ∣ (m + m).choose m)
    let T := Finset.range ((p + 1) / 2) ×ˢ
      ((Finset.range (p ^ k)).filter (fun q => ¬ p ∣ (q + q).choose q))
    have hinj : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun m => (m % p, m / p)) ?_ ?_
      · intro m hm
        simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product] at hm ⊢
        have hstep := central_not_dvd_step hp hm.2
        have hq_lt : m / p < p ^ k := by
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          simpa [pow_succ, mul_comm] using hm.1
        exact ⟨hstep.1, hq_lt, hstep.2⟩
      · intro m₁ _ m₂ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := Nat.div_add_mod m₁ p
        have h2 := Nat.div_add_mod m₂ p
        rw [← h1, ← h2, heq.1, heq.2]
    calc S.card ≤ T.card := hinj
      _ = ((p + 1) / 2) *
            ((Finset.range (p ^ k)).filter (fun q => ¬ p ∣ (q + q).choose q)).card := by
          simp [T, Finset.card_product]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ k := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (k + 1) := by rw [pow_succ']

private lemma solved :
    ∀ p M X k : ℕ, p.Prime → 0 < M → 0 < X → M * X ≤ p ^ k →
      (exceptional p M X).card + 1 ≤ ((p + 1) / 2) ^ k ∧
        X ≤ ((p + 1) / 2) ^ k + (divisible p M X).card := by
  intro p M X k hp hM hX hMX
  have hfirst : (exceptional p M X).card + 1 ≤ ((p + 1) / 2) ^ k := by
    let A := insert 0 (exceptional p M X)
    have h0_not : (0 : ℕ) ∉ exceptional p M X := by
      simp [exceptional]
    have hA_card : A.card = (exceptional p M X).card + 1 := Finset.card_insert_of_notMem h0_not
    rw [← hA_card]
    refine le_trans ?_ (card_central_not_dvd p hp k)
    refine Finset.card_le_card_of_injOn (fun n => n * M) ?_ ?_
    · intro n hn
      simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_range] at hn ⊢
      rcases hn with rfl | hn
      · refine ⟨?_, ?_⟩
        · simp [pow_pos hp.pos]
        · simp [hp.not_dvd_one]
      · simp only [exceptional, Finset.mem_filter, Finset.mem_Ico] at hn
        have hlt : n * M < p ^ k := by
          have hle : (n + 1) * M ≤ X * M := Nat.mul_le_mul_right M hn.1.2
          have : n * M + M ≤ M * X := by nlinarith
          omega
        exact ⟨hlt, hn.2⟩
    · intro n₁ _ n₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hM heq
  have hpart : (exceptional p M X).card + (divisible p M X).card = X - 1 := by
    have hdisj : Disjoint (exceptional p M X) (divisible p M X) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [exceptional, divisible, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    have hunion : exceptional p M X ∪ divisible p M X = Finset.Ico 1 X := by
      ext n
      simp only [exceptional, divisible, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
  exact ⟨hfirst, by omega⟩

end OMA.Proof_mo_419459

theorem OMA.solution : type_of% @OMA.S_mo_419459.main :=
  OMA.Proof_mo_419459.solved
