import OMAStatements.S_oeis_a107667
import Mathlib.Tactic

namespace OMA.S_oeis_a107667

open Finset
open scoped BigOperators

/-!
Proof of Mikhail Kurkov's conjecture for OEIS A107667:
The lower triangular matrix `T = D + SHIFT_LEFT(T^2)` satisfies
  `T (n + m) m = (n + m + 1) * P (n + 1) (n + 1) m`.

Proof:
1. First prove the generalized first-return convolution identity for `P` by induction on `(n, k)`:
   for all `n ≥ 2`, `1 ≤ k ≤ n`, and `c : ℕ`:
     `P n k c = (if k < n then P (n - 1) k (c + 1) else 0) +
       ∑ t ∈ Icc 1 (k - 1), ((c + 1 + t : ℕ) : ℤ) * P t t (c + 1) * P (n - t) (k - t) (c + t)`.
2. Specializing to `k = n = R - c + 1` (for `c < R`) and multiplying by `R + 1` shows that
   `Q R c := if c ≤ R then (R + 1 : ℤ) * P (R - c + 1) (R - c + 1) c else 0`
   satisfies `IsA107667 Q` (existence!).
3. Uniqueness of `IsA107667 T` follows immediately by induction on `n` and downward induction on `k`
   (since the right-hand side for `T n k` only uses `T n j` for `k < j ≤ n` and `T j (k + 1)`
   for `j ≤ n` with `k + 1 ≤ j`).
-/

private lemma P_one (n c : ℕ) : P n 1 c = 1 := by
  rw [P]; simp

private lemma P_lt {n k c : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    P n k c = P (n - 1) k c + ((n + c : ℕ) : ℤ) * P n (k - 1) c := by
  rw [P]
  have h1 : ¬ (k ≤ 1) := by omega
  simp [h1, hkn]

private lemma P_diag {n c : ℕ} (hn : 2 ≤ n) :
    P n n c = ((n + c : ℕ) : ℤ) * P n (n - 1) c := by
  rw [P]
  have h1 : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (n < n) := Nat.lt_irrefl n
  simp [h1, h2]

private lemma P_conv :
    ∀ n k c : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
      P n k c =
        (if k < n then P (n - 1) k (c + 1) else 0) +
        ∑ t ∈ Finset.Icc 1 (k - 1),
          ((c + 1 + t : ℕ) : ℤ) * P t t (c + 1) * P (n - t) (k - t) (c + t) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ihn =>
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ihk =>
      intro c hn _ hkn
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : 1 < n + 1 := by omega
        simp [P_one, hlt]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        by_cases hlt : k + 1 < n + 1
        · -- Case 2 ≤ k + 1 < n + 1
          rw [P_lt (by omega) hlt, if_pos hlt]
          simp only [Nat.add_sub_cancel]
          have h1 := ihn (k + 1) c (by omega) (by omega) (by omega)
          have h2 := ihk c hn (by omega) (by omega)
          have hlt2 : k < n + 1 := by omega
          rw [if_pos hlt2] at h2
          simp only [Nat.add_sub_cancel] at h1 h2
          rw [h1, h2, mul_add, Finset.mul_sum]
          -- Combine non-sum terms into P n (k + 1) (c + 1)
          have hhead :
              (if k + 1 < n then P (n - 1) (k + 1) (c + 1) else 0) +
              ((n + 1 + c : ℕ) : ℤ) * P n k (c + 1) =
              P n (k + 1) (c + 1) := by
            have hcoeff : n + 1 + c = n + (c + 1) := by omega
            rw [hcoeff]
            by_cases hkn' : k + 1 < n
            · rw [if_pos hkn', P_lt (by omega) hkn']
              simp only [Nat.add_sub_cancel]
            · have heq : k + 1 = n := by omega
              rw [if_neg hkn', zero_add, heq, P_diag (by omega)]
              have : n - 1 = k := by omega
              rw [this]
          -- Split the first sum at t = k
          have hIcc_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc_split, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem]
          -- Last term t = k matches because k + 1 - k = 1 and P _ 1 _ = 1
          have hlast :
              ((c + 1 + k : ℕ) : ℤ) * P k k (c + 1) * P (n - k) (k + 1 - k) (c + k) =
              ((c + 1 + k : ℕ) : ℤ) * P k k (c + 1) * P (n + 1 - k) (k + 1 - k) (c + k) := by
            have hsub : k + 1 - k = 1 := by omega
            rw [hsub, P_one, P_one]
          -- Terms for t ∈ Icc 1 (k - 1) combine by P_lt
          have hmid :
              (∑ t ∈ Finset.Icc 1 (k - 1),
                ((c + 1 + t : ℕ) : ℤ) * P t t (c + 1) * P (n - t) (k + 1 - t) (c + t)) +
              (∑ t ∈ Finset.Icc 1 (k - 1),
                ((n + 1 + c : ℕ) : ℤ) *
                  (((c + 1 + t : ℕ) : ℤ) * P t t (c + 1) * P (n + 1 - t) (k - t) (c + t))) =
              ∑ t ∈ Finset.Icc 1 (k - 1),
                ((c + 1 + t : ℕ) : ℤ) * P t t (c + 1) * P (n + 1 - t) (k + 1 - t) (c + t) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.mem_Icc] at ht
            have hP := P_lt (n := n + 1 - t) (k := k + 1 - t) (c := c + t) (by omega) (by omega)
            have hsub1 : n + 1 - t - 1 = n - t := by omega
            have hsub2 : k + 1 - t - 1 = k - t := by omega
            have hadd : n + 1 - t + (c + t) = n + 1 + c := by omega
            rw [hsub1, hsub2, hadd] at hP
            rw [hP]
            ring
          linarith [hhead, hlast, hmid]
        · -- Case k + 1 = n + 1 (so k = n, n ≥ 1)
          have hkeq : k = n := by omega
          subst hkeq
          rw [P_diag hn, if_neg (Nat.lt_irrefl _), zero_add]
          simp only [Nat.add_sub_cancel]
          have h2 := ihk c hn (by omega) (by omega)
          have hlt2 : k < k + 1 := Nat.lt_succ_self k
          rw [if_pos hlt2] at h2
          simp only [Nat.add_sub_cancel] at h2
          rw [h2, mul_add, Finset.mul_sum]
          have hIcc_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc_split, Finset.sum_insert hk_not_mem]
          congr 1
          · have hcoeff : k + 1 + c = c + 1 + k := by omega
            have hsub : k + 1 - k = 1 := by omega
            rw [hcoeff, hsub, P_one, mul_one]
          · refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.mem_Icc] at ht
            have hP := P_diag (n := k + 1 - t) (c := c + t) (by omega)
            have hsub : k + 1 - t - 1 = k - t := by omega
            have hadd : k + 1 - t + (c + t) = k + 1 + c := by omega
            rw [hsub, hadd] at hP
            rw [hP]
            ring

private def Q (n k : ℕ) : ℤ :=
  if k ≤ n then ((n : ℤ) + 1) * P (n - k + 1) (n - k + 1) k else 0

private lemma Q_isA107667 : IsA107667 Q := by
  refine ⟨fun n k hlt => by simp [Q, show ¬ (k ≤ n) by omega], ?_⟩
  intro n k hkn
  by_cases hnk : n = k
  · subst hnk
    simp only [Q, le_refl, ↓reduceIte, Nat.sub_self, zero_add, P_one, mul_one]
    have hsum0 : ∑ j ∈ Finset.range (n + 1),
        (if j ≤ n then ((n : ℤ) + 1) * P (n - j + 1) (n - j + 1) j else 0) *
        (if n + 1 ≤ j then ((j : ℤ) + 1) * P (j - (n + 1) + 1) (j - (n + 1) + 1) (n + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : ¬ (n + 1 ≤ j) := by omega
      simp [this]
    rw [hsum0, add_zero]
  · have hlt : k < n := by omega
    simp only [Q, hkn, ↓reduceIte, show n ≠ k from hnk, zero_add]
    have hconv := P_conv (n - k + 1) (n - k + 1) k (by omega) (by omega) le_rfl
    rw [if_neg (Nat.lt_irrefl _), zero_add] at hconv
    rw [hconv, Finset.mul_sum]
    -- Restrict RHS sum to j ∈ Icc (k + 1) n, where Q j (k + 1) is nonzero
    have hfilter :
        (∑ j ∈ Finset.range (n + 1),
          (if j ≤ n then ((n : ℤ) + 1) * P (n - j + 1) (n - j + 1) j else 0) *
          (if k + 1 ≤ j then ((j : ℤ) + 1) * P (j - (k + 1) + 1) (j - (k + 1) + 1) (k + 1) else 0)) =
        ∑ j ∈ Finset.Icc (k + 1) n,
          (((n : ℤ) + 1) * P (n - j + 1) (n - j + 1) j) *
          (((j : ℤ) + 1) * P (j - k) (j - k) (k + 1)) := by
      have hsub : Finset.Icc (k + 1) n ⊆ Finset.range (n + 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have h1 : j ≤ n := hj.2
        have h2 : k + 1 ≤ j := hj.1
        have h3 : j - (k + 1) + 1 = j - k := by omega
        simp [h1, h2, h3]
      · intro j hj hnot
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc] at hnot
        have hlt' : ¬ (k + 1 ≤ j) := by omega
        simp [hlt']
    rw [hfilter]
    -- Reindex t ∈ Icc 1 (n - k) to j = k + t ∈ Icc (k + 1) n
    have hsub_eq : n - k + 1 - 1 = n - k := by omega
    rw [hsub_eq]
    refine Finset.sum_bij (fun t _ => k + t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ _ t₂ _ heq; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have h1 : n - k + 1 - t = n - (k + t) + 1 := by omega
      have h2 : k + t - k = t := by omega
      rw [h1, h2]
      push_cast
      ring

private lemma isA107667_unique {T₁ T₂ : ℕ → ℕ → ℤ}
    (h1 : IsA107667 T₁) (h2 : IsA107667 T₂) : ∀ n k : ℕ, T₁ n k = T₂ n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    -- Prove by induction on d = n - k for k ≤ n
    have hrow : ∀ d : ℕ, ∀ k : ℕ, k ≤ n → n - k = d → T₁ n k = T₂ n k := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro k hkn hdiff
        rw [h1.2 n k hkn, h2.2 n k hkn]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        by_cases hkj : j < k + 1
        · rw [h1.1 j (k + 1) hkj, h2.1 j (k + 1) hkj, mul_zero, mul_zero]
        · have hj_gt : k < j := by omega
          have hT_nj : T₁ n j = T₂ n j := ihd (n - j) (by omega) j (by omega) rfl
          have hT_jk : T₁ j (k + 1) = T₂ j (k + 1) := by
            by_cases hjn : j = n
            · rw [hjn]
              exact ihd (n - (k + 1)) (by omega) (k + 1) (by omega) rfl
            · exact ihn j (by omega) (k + 1)
          rw [hT_nj, hT_jk]
    intro k
    by_cases hkn : k ≤ n
    · exact hrow (n - k) k hkn rfl
    · rw [h1.1 n k (by omega), h2.1 n k (by omega)]

private theorem solution_proof :
    (∃ T : ℕ → ℕ → ℤ, IsA107667 T) ∧
      ∀ T : ℕ → ℕ → ℤ, IsA107667 T →
        ∀ n m : ℕ, T (n + m) m = ((n : ℤ) + (m : ℤ) + 1) * P (n + 1) (n + 1) m := by
  refine ⟨⟨Q, Q_isA107667⟩, ?_⟩
  intro T hT n m
  rw [isA107667_unique hT Q_isA107667 (n + m) m]
  simp only [Q, show m ≤ n + m by omega, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  ring

end OMA.S_oeis_a107667

theorem OMA.solution : type_of% @OMA.S_oeis_a107667.main :=
  OMA.S_oeis_a107667.solution_proof
