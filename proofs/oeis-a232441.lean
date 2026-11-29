import OMAStatements.S_oeis_a232441
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace OMA.S_oeis_a232441

open Finset SimpleGraph Real Classical
open scoped BigOperators

/-!
Proof of Jeffery's half-trace conjecture for the path graph (OEIS A232441 / A198632):
For all `n ≥ 3` and `k : ℕ`,
  `cosineSum n k = ((closedCount (n - 1) k / 2 : ℕ) : ℝ)`.

Proof:
1. Define `W d m u v := Nat.card {w : (pathGraph d).Walk u v // w.length = m}`.
   Splitting a walk of length `m + 1` at its first edge gives the recurrence
     `W d (m + 1) u v = ∑ w : Fin d, (if (pathGraph d).Adj u w then W d m w v else 0)`.
2. Discrete sine orthogonality: for `n ≥ 3` and `1 ≤ a, b ≤ n - 1`,
     `(2 / n) * ∑ j ∈ range (n - 1), sin ((j + 1) * a * π / n) * sin ((j + 1) * b * π / n) = if a = b then 1 else 0`,
   proved via `2 sin α sin β = cos (α - β) - cos (α + β)` and telescoping `∑ cos (j * r * π / n)`.
3. By induction on `m`, using `sin ((u) θ) + sin ((u + 2) θ) = 2 cos θ * sin ((u + 1) θ)`
   and `sin 0 = sin ((j + 1) π) = 0`, we get the exact spectral formula
     `(W (n - 1) m u v : ℝ) = (2 / n) * ∑ j ∈ range (n - 1), (2 cos ((j + 1) π / n)) ^ m * sin ((j + 1) (u + 1) π / n) * sin ((j + 1) (v + 1) π / n)`.
4. Summing over `u = v : Fin (n - 1)` and applying orthogonality again gives
     `(closedCount (n - 1) k : ℝ) = ∑ j ∈ range (n - 1), (2 * cos ((j + 1) * π / n)) ^ (2 * k)`.
5. Pairing `j` with `n - 2 - j` (since `cos ((n - (j + 1)) π / n) = - cos ((j + 1) π / n)`) gives:
   - `n` odd: `(closedCount (n - 1) k : ℝ) = 2 * cosineSum n k`;
   - `n` even, `k ≥ 1`: middle term `cos (π / 2) = 0`, so `(closedCount (n - 1) k : ℝ) = 2 * cosineSum n k`;
   - `n` even, `k = 0`: `closedCount (n - 1) 0 = n - 1`, `(n - 1) / 2 = n - n / 2 - 1 = cosineSum n 0`.
6. Path-reversal symmetry `i ↦ d - 1 - i` shows `Even (closedCount (n - 1) k)` whenever
   `n` is odd or `k ≥ 1`, so `((closedCount (n - 1) k / 2 : ℕ) : ℝ) = (closedCount (n - 1) k : ℝ) / 2`.
-/

private noncomputable def W (d m : ℕ) (u v : Fin d) : ℕ :=
  Nat.card {w : (pathGraph d).Walk u v // w.length = m}

private lemma W_zero (d : ℕ) (u v : Fin d) : W d 0 u v = if u = v then 1 else 0 := by
  unfold W
  by_cases h : u = v
  · subst h
    rw [if_pos rfl]
    have huniq : Unique {w : (pathGraph d).Walk u u // w.length = 0} :=
      { default := ⟨SimpleGraph.Walk.nil, rfl⟩
        uniq := by
          rintro ⟨w, hw⟩
          cases w with
          | nil => rfl
          | cons _ _ => simp at hw }
    exact Nat.card_unique
  · rw [if_neg h]
    haveI : IsEmpty {w : (pathGraph d).Walk u v // w.length = 0} :=
      ⟨by
        rintro ⟨w, hw⟩
        cases w with
        | nil => exact h rfl
        | cons _ _ => simp at hw⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private lemma W_succ (d m : ℕ) (u v : Fin d) :
    W d (m + 1) u v =
      ∑ w : Fin d, if (pathGraph d).Adj u w then W d m w v else 0 := by
  unfold W
  -- Bijection between length-(m+1) walks from u to v and Σ w : {w // Adj u w}, length-m walks from w to v
  let S := Σ w : {w : Fin d // (pathGraph d).Adj u w}, {p : (pathGraph d).Walk w.1 v // p.length = m}
  let e : {p : (pathGraph d).Walk u v // p.length = m + 1} ≃ S :=
    { toFun := fun ⟨p, hp⟩ =>
        match p, hp with
        | SimpleGraph.Walk.cons hadj q, hq =>
          ⟨⟨_, hadj⟩, ⟨q, by simpa using hq⟩⟩
      invFun := fun ⟨⟨w, hadj⟩, ⟨q, hq⟩⟩ =>
        ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
      left_inv := by
        rintro ⟨p, hp⟩
        cases p with
        | nil => simp at hp
        | cons hadj q => rfl
      right_inv := by
        rintro ⟨⟨w, hadj⟩, ⟨q, hq⟩⟩
        rfl }
  have hcard_eq : Nat.card {p : (pathGraph d).Walk u v // p.length = m + 1} = Nat.card S :=
    Nat.card_congr e
  rw [hcard_eq]
  haveI : Finite {w : Fin d // (pathGraph d).Adj u w} := inferInstance
  haveI : ∀ w : {w : Fin d // (pathGraph d).Adj u w},
      Finite {p : (pathGraph d).Walk w.1 v // p.length = m} := fun w => by
    have : Fintype {p : (pathGraph d).Walk w.1 v // p.length = m} := inferInstance
    exact Finite.of_fintype _
  rw [Nat.card_sigma]
  let f : Fin d → ℕ := fun w => Nat.card {p : (pathGraph d).Walk w v // p.length = m}
  change ∑ a : {w : Fin d // (pathGraph d).Adj u w}, f a.1 =
    ∑ w : Fin d, if (pathGraph d).Adj u w then f w else 0
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : Fin d => (pathGraph d).Adj u w)
    (fun w => by simp)]
  rw [Finset.sum_filter]

private lemma sum_cos_step (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hr2 : r < 2 * n) :
    ∑ j ∈ range n, cos ((j : ℝ) * (r : ℝ) * π / n) = if r % 2 = 0 then 0 else 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (r : ℝ) * π / (2 * (n : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < π := by
    dsimp [α]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have : (r : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hr2
    nlinarith [Real.pi_pos]
  have hsin_ne : sin α ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
  have hterm : ∀ j : ℕ,
      2 * sin α * cos ((j : ℝ) * (r : ℝ) * π / n) =
      sin ((2 * (j : ℝ) + 1) * α) - sin ((2 * (j : ℝ) - 1) * α) := by
    intro j
    have h1 : (2 * (j : ℝ) + 1) * α = (j : ℝ) * (r : ℝ) * π / n + α := by
      dsimp [α]; field_simp
    have h2 : (2 * (j : ℝ) - 1) * α = (j : ℝ) * (r : ℝ) * π / n - α := by
      dsimp [α]; field_simp
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hteles :
      2 * sin α * ∑ j ∈ range n, cos ((j : ℝ) * (r : ℝ) * π / n) =
      sin ((2 * (n : ℝ) - 1) * α) - sin (-α) := by
    rw [Finset.mul_sum]
    have hcongr :
        (∑ j ∈ range n, 2 * sin α * cos ((j : ℝ) * (r : ℝ) * π / n)) =
        ∑ j ∈ range n, (sin ((2 * ((j + 1 : ℕ) : ℝ) - 1) * α) - sin ((2 * (j : ℝ) - 1) * α)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j]
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_range_sub (fun k => sin ((2 * (k : ℝ) - 1) * α)) n]
    simp
  have hend : (2 * (n : ℝ) - 1) * α = (r : ℝ) * π - α := by
    dsimp [α]; field_simp
  rw [hend, Real.sin_neg] at hteles
  have hsin_r : sin ((r : ℝ) * π - α) = (-1 : ℝ) ^ (r + 1) * sin α := by
    rw [Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi]
    ring
  rw [hsin_r] at hteles
  split_ifs with hpar
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hpar
    have hpow : (-1 : ℝ) ^ (r + 1) = -1 := by
      rw [ht, pow_succ, pow_mul]; norm_num
    rw [hpow] at hteles
    have h0 : 2 * sin α * ∑ j ∈ range n, cos ((j : ℝ) * (r : ℝ) * π / n) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hsin_ne)
  · have hodd : r % 2 = 1 := by omega
    have hpow : (-1 : ℝ) ^ (r + 1) = 1 := by
      have : ∃ t, r + 1 = 2 * t := ⟨(r + 1) / 2, by omega⟩
      obtain ⟨t, ht⟩ := this
      rw [ht, pow_mul]; norm_num
    rw [hpow] at hteles
    have h1 : (2 * sin α) * ∑ j ∈ range n, cos ((j : ℝ) * (r : ℝ) * π / n) = (2 * sin α) * 1 := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hsin_ne) h1

private lemma sum_cos_range_succ (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hr2 : r < 2 * n) :
    ∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * (r : ℝ) * π / n) =
      if r % 2 = 0 then -1 else 0 := by
  have hsplit : n = (n - 1) + 1 := by omega
  have hfull : ∑ j ∈ range ((n - 1) + 1), cos ((j : ℝ) * (r : ℝ) * π / n) =
      if r % 2 = 0 then 0 else 1 := by
    rw [← hsplit]
    exact sum_cos_step n r hn hr hr2
  rw [Finset.sum_range_succ'] at hfull
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero] at hfull
  have hcongr :
      (∑ j ∈ range (n - 1), cos ((((j + 1 : ℕ) : ℝ)) * (r : ℝ) * π / n)) =
      ∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * (r : ℝ) * π / n) := by
    refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  rw [hcongr] at hfull
  split_ifs at hfull ⊢ <;> linarith

private lemma sine_ortho (n : ℕ) (hn : 3 ≤ n) (a b : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) :
    (2 / (n : ℝ)) * ∑ j ∈ range (n - 1),
      sin (((j : ℝ) + 1) * (a : ℝ) * π / n) * sin (((j : ℝ) + 1) * (b : ℝ) * π / n) =
    if a = b then 1 else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hprod :
      2 * ∑ j ∈ range (n - 1),
        sin (((j : ℝ) + 1) * (a : ℝ) * π / n) * sin (((j : ℝ) + 1) * (b : ℝ) * π / n) =
      (∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * ((a : ℝ) - (b : ℝ)) * π / n)) -
      (∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * ((a + b : ℕ) : ℝ) * π / n)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((j : ℝ) + 1) * ((a : ℝ) - (b : ℝ)) * π / n =
        ((j : ℝ) + 1) * (a : ℝ) * π / n - ((j : ℝ) + 1) * (b : ℝ) * π / n := by ring
    have h2 : ((j : ℝ) + 1) * ((a + b : ℕ) : ℝ) * π / n =
        ((j : ℝ) + 1) * (a : ℝ) * π / n + ((j : ℝ) + 1) * (b : ℝ) * π / n := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have hsum_add := sum_cos_range_succ n (a + b) (by omega) (by omega) (by omega)
  have hmain :
      2 * ∑ j ∈ range (n - 1),
        sin (((j : ℝ) + 1) * (a : ℝ) * π / n) * sin (((j : ℝ) + 1) * (b : ℝ) * π / n) =
      if a = b then (n : ℝ) else 0 := by
    rw [hprod, hsum_add]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      have hpar : (a + a) % 2 = 0 := by omega
      rw [if_pos hpar]
      have hzero : ∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * ((a : ℝ) - (a : ℝ)) * π / n) =
          ((n - 1 : ℕ) : ℝ) := by
        simp
      rw [hzero]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    · rw [if_neg hab]
      set d := if a ≤ b then b - a else a - b
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hd2 : d < 2 * n := by dsimp [d]; split_ifs <;> omega
      have hcos_d :
          ∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * ((a : ℝ) - (b : ℝ)) * π / n) =
          ∑ j ∈ range (n - 1), cos (((j : ℝ) + 1) * (d : ℝ) * π / n) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [d]
        split_ifs with hle
        · have hsub : (a : ℝ) - (b : ℝ) = -((b - a : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle]; ring
          rw [hsub]
          have : ((j : ℝ) + 1) * -((b - a : ℕ) : ℝ) * π / n =
              -(((j : ℝ) + 1) * ((b - a : ℕ) : ℝ) * π / n) := by ring
          rw [this, Real.cos_neg]
        · have hle' : b ≤ a := by omega
          have hsub : (a : ℝ) - (b : ℝ) = ((a - b : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle']
          rw [hsub]
      rw [hcos_d, sum_cos_range_succ n d (by omega) hd1 hd2]
      have hpar_eq : d % 2 = (a + b) % 2 := by
        dsimp [d]; split_ifs <;> omega
      rw [hpar_eq]
      split_ifs <;> ring
  calc (2 / (n : ℝ)) * ∑ j ∈ range (n - 1),
        sin (((j : ℝ) + 1) * (a : ℝ) * π / n) * sin (((j : ℝ) + 1) * (b : ℝ) * π / n)
      = (2 * ∑ j ∈ range (n - 1),
          sin (((j : ℝ) + 1) * (a : ℝ) * π / n) * sin (((j : ℝ) + 1) * (b : ℝ) * π / n)) / (n : ℝ) := by
        ring
    _ = (if a = b then (n : ℝ) else 0) / (n : ℝ) := by rw [hmain]
    _ = if a = b then 1 else 0 := by
        split_ifs
        · exact div_self hn_ne
        · simp

private lemma pathGraph_adj_sum {d : ℕ} (f : Fin d → ℝ) (u : Fin d) :
    (∑ w : Fin d, if (pathGraph d).Adj u w then f w else 0) =
    (if hu : 0 < u.val then f ⟨u.val - 1, by omega⟩ else 0) +
    (if hu' : u.val + 1 < d then f ⟨u.val + 1, hu'⟩ else 0) := by
  have hadj : ∀ w : Fin d, (pathGraph d).Adj u w ↔ (w.val + 1 = u.val ∨ u.val + 1 = w.val) := by
    intro w
    simp [SimpleGraph.pathGraph_adj, or_comm]
  have hsplit : ∀ w : Fin d,
      (if (pathGraph d).Adj u w then f w else 0) =
      (if w.val + 1 = u.val then f w else 0) + (if u.val + 1 = w.val then f w else 0) := by
    intro w
    rw [hadj w]
    by_cases h1 : w.val + 1 = u.val
    · have h2 : ¬ (u.val + 1 = w.val) := by omega
      simp [h1, h2]
    · by_cases h2 : u.val + 1 = w.val
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  · split_ifs with hu
    · have heq : ∀ w : Fin d, (if w.val + 1 = u.val then f w else 0) =
          if w = ⟨u.val - 1, by omega⟩ then f w else 0 := by
        intro w
        have : w.val + 1 = u.val ↔ w = ⟨u.val - 1, by omega⟩ := by
          rw [Fin.ext_iff]; simp; omega
        simp [this]
      simp_rw [heq]
      simp
    · refine Finset.sum_eq_zero fun w _ => ?_
      have : ¬ (w.val + 1 = u.val) := by omega
      simp [this]
  · split_ifs with hu'
    · have heq : ∀ w : Fin d, (if u.val + 1 = w.val then f w else 0) =
          if w = ⟨u.val + 1, hu'⟩ then f w else 0 := by
        intro w
        have : u.val + 1 = w.val ↔ w = ⟨u.val + 1, hu'⟩ := by
          rw [Fin.ext_iff]; simp; omega
        simp [this]
      simp_rw [heq]
      simp
    · refine Finset.sum_eq_zero fun w _ => ?_
      have : ¬ (u.val + 1 = w.val) := by omega
      simp [this]

private lemma sin_eigenvector (n : ℕ) (hn : 3 ≤ n) (j : ℕ) (u : Fin (n - 1)) :
    (∑ w : Fin (n - 1),
      if (pathGraph (n - 1)).Adj u w then sin (((j : ℝ) + 1) * ((w.val : ℝ) + 1) * π / n) else 0) =
    (2 * cos (((j : ℝ) + 1) * π / n)) * sin (((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n) := by
  rw [pathGraph_adj_sum]
  set θ : ℝ := ((j : ℝ) + 1) * π / n
  have hleft :
      (if hu : 0 < u.val then sin (((j : ℝ) + 1) * ((((⟨u.val - 1, by omega⟩ : Fin (n - 1)).val : ℝ) + 1)) * π / n) else 0) =
      sin ((u.val : ℝ) * θ) := by
    split_ifs with hu
    · have hcast : ((u.val - 1 : ℕ) : ℝ) + 1 = (u.val : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ u.val)]; simp
      simp only [hcast]
      congr 1; dsimp [θ]; ring
    · have hu0 : u.val = 0 := by omega
      simp [hu0]
  have hright :
      (if hu' : u.val + 1 < n - 1 then sin (((j : ℝ) + 1) * ((((⟨u.val + 1, hu'⟩ : Fin (n - 1)).val : ℝ) + 1)) * π / n) else 0) =
      sin (((u.val : ℝ) + 2) * θ) := by
    split_ifs with hu'
    · push_cast
      congr 1; dsimp [θ]; ring
    · have hu_top : u.val + 2 = n := by have := u.isLt; omega
      have harg : ((u.val : ℝ) + 2) * θ = ((j + 1 : ℕ) : ℝ) * π := by
        dsimp [θ]
        have hcast : (u.val : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hu_top
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        rw [hcast]
        push_cast
        field_simp
      rw [harg, Real.sin_nat_mul_pi]
  rw [hleft, hright]
  have h1 : (u.val : ℝ) * θ = ((u.val : ℝ) + 1) * θ - θ := by ring
  have h2 : ((u.val : ℝ) + 2) * θ = ((u.val : ℝ) + 1) * θ + θ := by ring
  have h3 : ((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n = ((u.val : ℝ) + 1) * θ := by
    dsimp [θ]; ring
  rw [h1, h2, h3, Real.sin_sub, Real.sin_add]
  ring

private lemma W_spectral (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (u v : Fin (n - 1)) :
    (W (n - 1) m u v : ℝ) =
      (2 / (n : ℝ)) * ∑ j ∈ range (n - 1),
        (2 * cos (((j : ℝ) + 1) * π / n)) ^ m *
        sin (((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n) *
        sin (((j : ℝ) + 1) * ((v.val : ℝ) + 1) * π / n) := by
  induction m generalizing u with
  | zero =>
    rw [W_zero]
    have hortho := sine_ortho n hn (u.val + 1) (v.val + 1)
      (by omega) (by have := u.isLt; omega) (by omega) (by have := v.isLt; omega)
    have hiff : u = v ↔ u.val + 1 = v.val + 1 := by
      rw [Fin.ext_iff]; omega
    have hsimp :
        (∑ j ∈ range (n - 1),
          (2 * cos (((j : ℝ) + 1) * π / n)) ^ 0 *
          sin (((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n) *
          sin (((j : ℝ) + 1) * ((v.val : ℝ) + 1) * π / n)) =
        ∑ j ∈ range (n - 1),
          sin (((j : ℝ) + 1) * ((u.val + 1 : ℕ) : ℝ) * π / n) *
          sin (((j : ℝ) + 1) * ((v.val + 1 : ℕ) : ℝ) * π / n) := by
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsimp, hortho]
    by_cases h : u = v
    · rw [if_pos h, if_pos (hiff.mp h)]; simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
  | succ m ih =>
    rw [W_succ]
    push_cast
    have hstep :
        (∑ w : Fin (n - 1), if (pathGraph (n - 1)).Adj u w then (W (n - 1) m w v : ℝ) else 0) =
        ∑ w : Fin (n - 1),
          (2 / (n : ℝ)) * ∑ j ∈ range (n - 1),
            (2 * cos (((j : ℝ) + 1) * π / n)) ^ m *
            (if (pathGraph (n - 1)).Adj u w then
              sin (((j : ℝ) + 1) * ((w.val : ℝ) + 1) * π / n) else 0) *
            sin (((j : ℝ) + 1) * ((v.val : ℝ) + 1) * π / n) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hadj
      · rw [ih w]
      · simp
    rw [hstep, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull :
        (∑ w : Fin (n - 1),
          (2 * cos (((j : ℝ) + 1) * π / n)) ^ m *
          (if (pathGraph (n - 1)).Adj u w then
            sin (((j : ℝ) + 1) * ((w.val : ℝ) + 1) * π / n) else 0) *
          sin (((j : ℝ) + 1) * ((v.val : ℝ) + 1) * π / n)) =
        (2 * cos (((j : ℝ) + 1) * π / n)) ^ m *
        (∑ w : Fin (n - 1),
          if (pathGraph (n - 1)).Adj u w then
            sin (((j : ℝ) + 1) * ((w.val : ℝ) + 1) * π / n) else 0) *
        sin (((j : ℝ) + 1) * ((v.val : ℝ) + 1) * π / n) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, sin_eigenvector n hn j u, pow_succ]
    ring

private lemma closedCount_eq_sum_cos (n k : ℕ) (hn : 3 ≤ n) :
    (closedCount (n - 1) k : ℝ) =
      ∑ j ∈ range (n - 1), (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) := by
  have hcc : (closedCount (n - 1) k : ℝ) = ∑ u : Fin (n - 1), (W (n - 1) (2 * k) u u : ℝ) := by
    unfold closedCount W
    push_cast
    rfl
  rw [hcc]
  simp_rw [W_spectral n hn (2 * k)]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hfactor :
      (2 / (n : ℝ)) * ∑ u : Fin (n - 1),
        (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) *
        sin (((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n) *
        sin (((j : ℝ) + 1) * ((u.val : ℝ) + 1) * π / n) =
      (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) *
        ((2 / (n : ℝ)) * ∑ u ∈ range (n - 1),
          sin (((u : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) * π / n) *
          sin (((u : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) * π / n)) := by
    rw [Fin.sum_univ_eq_sum_range (fun u =>
      (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) *
      sin (((j : ℝ) + 1) * ((u : ℝ) + 1) * π / n) *
      sin (((j : ℝ) + 1) * ((u : ℝ) + 1) * π / n))]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have harg : ((u : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) * π / n =
        ((j : ℝ) + 1) * ((u : ℝ) + 1) * π / n := by push_cast; ring
    rw [harg]
    ring
  rw [hfactor, sine_ortho n hn (j + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)]
  simp

private def revVertex (d : ℕ) : Fin d ≃ Fin d where
  toFun i := ⟨d - 1 - i.val, by omega⟩
  invFun i := ⟨d - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private lemma revVertex_adj {d : ℕ} (u v : Fin d) :
    (pathGraph d).Adj (revVertex d u) (revVertex d v) ↔ (pathGraph d).Adj u v := by
  simp only [SimpleGraph.pathGraph_adj, revVertex, Equiv.coe_fn_mk]
  have hu := u.isLt
  have hv := v.isLt
  omega

private lemma W_rev (d m : ℕ) (u v : Fin d) :
    W d m (revVertex d u) (revVertex d v) = W d m u v := by
  induction m generalizing u with
  | zero =>
    rw [W_zero, W_zero]
    simp [(revVertex d).injective.eq_iff]
  | succ m ih =>
    rw [W_succ, W_succ, ← Equiv.sum_comp (revVertex d)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [revVertex_adj, ih w]

private lemma closedCount_even_of_even_d (d k : ℕ) (hd : Even d) :
    Even (closedCount d k) := by
  obtain ⟨m, rfl⟩ := hd
  unfold closedCount
  change Even (∑ i : Fin (m + m), W (m + m) (2 * k) i i)
  have hsum : (∑ i : Fin (m + m), W (m + m) (2 * k) i i) =
      ∑ i ∈ range (m + m), if h : i < m + m then W (m + m) (2 * k) ⟨i, h⟩ ⟨i, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hsum, Finset.sum_range_add]
  have hpair :
      (∑ x ∈ range m, if h : m + x < m + m then W (m + m) (2 * k) ⟨m + x, h⟩ ⟨m + x, h⟩ else 0) =
      ∑ x ∈ range m, if h : x < m + m then W (m + m) (2 * k) ⟨x, h⟩ ⟨x, h⟩ else 0 := by
    refine Finset.sum_bij (fun x _ => m - 1 - x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_range] at hx₁ hx₂; omega
    · intro y hy; rw [Finset.mem_range] at hy
      exact ⟨m - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      have h1 : m + x < m + m := by omega
      have h2 : m - 1 - x < m + m := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hrev : revVertex (m + m) ⟨m - 1 - x, h2⟩ = ⟨m + x, h1⟩ := by
        ext; simp [revVertex]; omega
      rw [← hrev, W_rev]
  rw [hpair]
  exact ⟨_, rfl⟩

private lemma closedCount_even_of_odd_d_pos_k (d k : ℕ) (hd : Odd d) (hk : 1 ≤ k) :
    Even (closedCount d k) := by
  obtain ⟨m, rfl⟩ := hd
  unfold closedCount
  change Even (∑ i : Fin (2 * m + 1), W (2 * m + 1) (2 * k) i i)
  have hmid_mem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∈ (Finset.univ : Finset (Fin (2 * m + 1))) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmid_mem]
  have hmid_even : Even (W (2 * m + 1) (2 * k) ⟨m, by omega⟩ ⟨m, by omega⟩) := by
    have hk_eq : 2 * k = (2 * k - 1) + 1 := by omega
    rw [hk_eq, W_succ]
    by_cases hm0 : m = 0
    · subst hm0
      have hR := pathGraph_adj_sum (fun w => (W (2 * 0 + 1) (2 * k - 1) w ⟨0, by omega⟩ : ℝ)) ⟨0, by omega⟩
      simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero] at hR
      have h0 : (∑ w : Fin 1, if (pathGraph 1).Adj ⟨0, by omega⟩ w then
          W 1 (2 * k - 1) w ⟨0, by omega⟩ else 0) = 0 :=
        Nat.cast_injective (R := ℝ) (by push_cast; simpa using hR)
      rw [h0]
      exact ⟨0, rfl⟩
    · have h1 : 0 < m := by omega
      have h2 : m + 1 < 2 * m + 1 := by omega
      have h2' : m < 2 * m := by omega
      have hR := pathGraph_adj_sum (fun w => (W (2 * m + 1) (2 * k - 1) w ⟨m, by omega⟩ : ℝ)) ⟨m, by omega⟩
      simp only [h1, h2, h2', ↓reduceDIte] at hR
      have hadj_nat :
          (∑ w : Fin (2 * m + 1),
            if (pathGraph (2 * m + 1)).Adj ⟨m, by omega⟩ w then
              W (2 * m + 1) (2 * k - 1) w ⟨m, by omega⟩ else 0) =
          W (2 * m + 1) (2 * k - 1) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ +
          W (2 * m + 1) (2 * k - 1) ⟨m + 1, by omega⟩ ⟨m, by omega⟩ :=
        Nat.cast_injective (R := ℝ) (by push_cast; simpa using hR)
      rw [hadj_nat]
      have hrm : revVertex (2 * m + 1) ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
        ext; simp [revVertex]; omega
      have hrm1 : revVertex (2 * m + 1) ⟨m - 1, by omega⟩ = ⟨m + 1, by omega⟩ := by
        ext; simp [revVertex]; omega
      have hrev_pair :
          W (2 * m + 1) (2 * k - 1) ⟨m + 1, by omega⟩ ⟨m, by omega⟩ =
          W (2 * m + 1) (2 * k - 1) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ := by
        have h := W_rev (2 * m + 1) (2 * k - 1) ⟨m - 1, by omega⟩ ⟨m, by omega⟩
        rwa [hrm1, hrm] at h
      rw [hrev_pair]
      exact ⟨_, rfl⟩
  have hrest_even : Even (∑ i ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)),
      W (2 * m + 1) (2 * k) i i) := by
    set s1 := (Finset.univ : Finset (Fin (2 * m + 1))).filter (fun i => i.val < m)
    set s2 := (Finset.univ : Finset (Fin (2 * m + 1))).filter (fun i => m < i.val)
    have hunion : Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)) = s1 ∪ s2 := by
      ext i
      simp only [s1, s2, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, Fin.val_mk]
      omega
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [s1, s2, Finset.mem_filter] at hi1 hi2
      omega
    have hpair : ∑ i ∈ s2, W (2 * m + 1) (2 * k) i i = ∑ i ∈ s1, W (2 * m + 1) (2 * k) i i := by
      refine Finset.sum_bij (fun i _ => revVertex (2 * m + 1) i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, revVertex,
          Equiv.coe_fn_mk] at hi ⊢
        have := i.isLt; omega
      · intro i₁ _ i₂ _ heq
        exact (revVertex (2 * m + 1)).injective heq
      · intro j hj
        refine ⟨revVertex (2 * m + 1) j, ?_, ?_⟩
        · simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, revVertex,
            Equiv.coe_fn_mk] at hj ⊢
          have := j.isLt; omega
        · ext; simp [revVertex]; omega
      · intro i _
        exact (W_rev (2 * m + 1) (2 * k) i i).symm
    rw [hunion, Finset.sum_union hdisj, hpair]
    exact ⟨_, rfl⟩
  exact hmid_even.add hrest_even

private theorem solution_proof :
    ∀ n k : ℕ, 3 ≤ n → cosineSum n k = ((closedCount (n - 1) k / 2 : ℕ) : ℝ) := by
  intro n k hn
  have hcos_symm : ∀ j : ℕ, j < n - 1 →
      (2 * cos ((((n - 2 - j : ℕ) : ℝ) + 1) * π / n)) ^ (2 * k) =
      (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) := by
    intro j hj
    have harg : (((n - 2 - j : ℕ) : ℝ) + 1) * π / n = π - (((j : ℝ) + 1) * π / n) := by
      have hcast : ((n - 2 - j : ℕ) : ℝ) + 1 = (n : ℝ) - ((j : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega : j ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n)]
        push_cast; ring
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hcast]
      field_simp
    rw [harg, Real.cos_pi_sub]
    have : (2 * -cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) =
        ((-1 : ℝ) ^ (2 * k)) * (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) := by
      rw [← mul_pow]; congr 1; ring
    rw [this, pow_mul]
    norm_num
  have hsum := closedCount_eq_sum_cos n k hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- n = m + m (even, m ≥ 2)
    have hm2 : 2 ≤ m := by omega
    have hidx : n - n / 2 - 1 = m - 1 := by omega
    by_cases hk0 : k = 0
    · subst hk0
      unfold cosineSum
      rw [hidx]
      simp only [mul_zero, pow_zero, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      have hcc0 : closedCount (n - 1) 0 = n - 1 := by
        unfold closedCount
        change ∑ i : Fin (n - 1), W (n - 1) 0 i i = n - 1
        simp [W_zero]
      rw [hcc0]
      have hdiv : (n - 1) / 2 = m - 1 := by omega
      rw [hdiv]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : n - 1 = (m - 1) + 1 + (m - 1) := by omega
      have hcc_eq : (closedCount (n - 1) k : ℝ) = 2 * cosineSum n k := by
        rw [hsum, hsplit, Finset.sum_range_add, Finset.sum_range_succ]
        have hmid : (2 * cos ((((m - 1 : ℕ) : ℝ) + 1) * π / n)) ^ (2 * k) = 0 := by
          have harg : (((m - 1 : ℕ) : ℝ) + 1) * π / n = π / 2 := by
            have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
            have h2 : (n : ℝ) = 2 * (m : ℝ) := by
              have : n = 2 * m := by omega
              exact_mod_cast this
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            rw [h1, h2]
            field_simp
          rw [harg, Real.cos_pi_div_two, mul_zero, zero_pow (by omega)]
        have hright :
            (∑ x ∈ range (m - 1), (2 * cos ((((m - 1 + 1 + x : ℕ) : ℝ) + 1) * π / n)) ^ (2 * k)) =
            ∑ j ∈ range (m - 1), (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) := by
          refine Finset.sum_bij (fun x _ => m - 2 - x) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
          · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_range] at hx₁ hx₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨m - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx
            rw [Finset.mem_range] at hx
            have harg : m - 1 + 1 + x = n - 2 - (m - 2 - x) := by omega
            rw [harg]
            exact hcos_symm (m - 2 - x) (by omega)
        rw [hmid, add_zero, hright]
        unfold cosineSum
        rw [hidx, Finset.mul_sum]
        have : ∀ a : ℝ, a + a = 2 * a := fun a => by ring
        rw [this]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]
      have heven : Even (closedCount (n - 1) k) :=
        closedCount_even_of_odd_d_pos_k (n - 1) k ⟨m - 1, by omega⟩ hk1
      obtain ⟨q, hq⟩ := heven
      have hdiv : closedCount (n - 1) k / 2 = q := by omega
      rw [hdiv]
      have hqR : (closedCount (n - 1) k : ℝ) = 2 * (q : ℝ) := by
        have : closedCount (n - 1) k = 2 * q := by omega
        exact_mod_cast this
      linarith
  · -- n = 2 * m + 1 (odd, m ≥ 1)
    have hm1 : 1 ≤ m := by omega
    have hidx : n - n / 2 - 1 = m := by omega
    have hsplit : n - 1 = m + m := by omega
    have hcc_eq : (closedCount (n - 1) k : ℝ) = 2 * cosineSum n k := by
      rw [hsum, hsplit, Finset.sum_range_add]
      have hright :
          (∑ x ∈ range m, (2 * cos ((((m + x : ℕ) : ℝ) + 1) * π / n)) ^ (2 * k)) =
          ∑ j ∈ range m, (2 * cos (((j : ℝ) + 1) * π / n)) ^ (2 * k) := by
        refine Finset.sum_bij (fun x _ => m - 1 - x) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_range] at hx₁ hx₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x hx
          rw [Finset.mem_range] at hx
          have harg : m + x = n - 2 - (m - 1 - x) := by omega
          rw [harg]
          exact hcos_symm (m - 1 - x) (by omega)
      rw [hright]
      unfold cosineSum
      rw [hidx, Finset.mul_sum]
      have : ∀ a : ℝ, a + a = 2 * a := fun a => by ring
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]
    have heven : Even (closedCount (n - 1) k) :=
      closedCount_even_of_even_d (n - 1) k ⟨m, by omega⟩
    obtain ⟨q, hq⟩ := heven
    have hdiv : closedCount (n - 1) k / 2 = q := by omega
    rw [hdiv]
    have hqR : (closedCount (n - 1) k : ℝ) = 2 * (q : ℝ) := by
      have : closedCount (n - 1) k = 2 * q := by omega
      exact_mod_cast this
    linarith

end OMA.S_oeis_a232441

theorem OMA.solution : type_of% @OMA.S_oeis_a232441.main :=
  OMA.S_oeis_a232441.solution_proof
