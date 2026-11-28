import OMAStatements.S_mo_424348

/-!
Disproof of MathOverflow 424348 (`mo-424348`):
Take `n = 4`, `d = 2` (so `(n - 1) * d = 6`), four pairwise distinct points in `ℝ^2`:
  `x 0 = (0, 0), x 1 = (1, 0), x 2 = (0, 1), x 3 = (2, 3)`
and the 6 pairs `(a i, b i)` running over all edges of `K_4`, with corresponding orthogonal
vectors:
  `v 0 = (0, 1), v 1 = (1, 0), v 2 = (3, -2), v 3 = (1, 1), v 4 = (3, -1), v 5 = (1, -1)`.
Every pair of distinct vectors among `v 0, ..., v 5` has nonzero 2x2 determinant (hence is
linearly independent), every edge satisfies `⟨v i, x (a i)⟩ = ⟨v i, x (b i)⟩`, yet all four
points `x 0, x 1, x 2, x 3` are pairwise distinct.
-/

namespace MO424348

open Finset

private def v0 : Fin 6 → Fin 2 → ℝ
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | 2 => ![3, -2]
  | 3 => ![1, 1]
  | 4 => ![3, -1]
  | 5 => ![1, -1]

private def x0 : Fin 4 → Fin 2 → ℝ
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 1]
  | 3 => ![2, 3]

private def a0 : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2

private def b0 : Fin 6 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3

private lemma pair_det_ne_zero (i j : Fin 6) (hij : i ≠ j) :
    v0 i 0 * v0 j 1 - v0 i 1 * v0 j 0 ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp [v0] at hij ⊢ <;> norm_num

private lemma v0_linIndep (e : Fin 2 ↪ Fin 6) : LinearIndependent ℝ (fun i => v0 (e i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 * v0 (e 0) 0 + c 1 * v0 (e 1) 0 = 0 := by
    have := congrFun hc 0
    simpa [Fin.sum_univ_two] using this
  have h1 : c 0 * v0 (e 0) 1 + c 1 * v0 (e 1) 1 = 0 := by
    have := congrFun hc 1
    simpa [Fin.sum_univ_two] using this
  have hdet : v0 (e 0) 0 * v0 (e 1) 1 - v0 (e 0) 1 * v0 (e 1) 0 ≠ 0 :=
    pair_det_ne_zero (e 0) (e 1) (fun h => by have := e.injective h; exact absurd this (by decide))
  have hc0 : c 0 = 0 := by
    have hmul : c 0 * (v0 (e 0) 0 * v0 (e 1) 1 - v0 (e 0) 1 * v0 (e 1) 0) = 0 := by
      linear_combination v0 (e 1) 1 * h0 - v0 (e 1) 0 * h1
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (v0 (e 0) 0 * v0 (e 1) 1 - v0 (e 0) 1 * v0 (e 1) 0) = 0 := by
      linear_combination v0 (e 0) 0 * h1 - v0 (e 0) 1 * h0
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

lemma disproof : ¬ (∀ (n d : ℕ), 2 ≤ n → 1 ≤ d →
    ∀ v : Fin ((n - 1) * d) → Fin d → ℝ,
    (∀ e : Fin d ↪ Fin ((n - 1) * d), LinearIndependent ℝ (fun i => v (e i))) →
    ∀ (x : Fin n → Fin d → ℝ) (a b : Fin ((n - 1) * d) → Fin n),
    (∀ i, a i ≠ b i) →
    (∀ i, (∑ k, v i k * x (a i) k) = ∑ k, v i k * x (b i) k) →
    ∃ p q : Fin n, p ≠ q ∧ x p = x q) := by
  intro H
  have hne : ∀ i : Fin 6, a0 i ≠ b0 i := by decide
  have horth : ∀ i : Fin 6, (∑ k : Fin 2, v0 i k * x0 (a0 i) k) =
      ∑ k : Fin 2, v0 i k * x0 (b0 i) k := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two, v0, x0, a0, b0] <;> norm_num
  obtain ⟨p, q, hpq, heq⟩ := H 4 2 (by decide) (by decide) v0 v0_linIndep x0 a0 b0 hne horth
  fin_cases p <;> fin_cases q
  all_goals first
    | exact hpq rfl
    | (have h0 := congrFun heq 0; simp [x0] at h0; done)
    | (have h1 := congrFun heq 1; simp [x0] at h1; done)

end MO424348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424348.main) := MO424348.disproof
