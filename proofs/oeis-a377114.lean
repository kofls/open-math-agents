import OMAStatements.S_oeis_a377114

namespace OMA.P_oeis_a377114

open OMA.S_oeis_a377114

private abbrev Vec (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

private def stepZ (p : ℕ) (v : Vec p) : Vec p :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

private def castVec (p : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Vec p :=
  ((v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p))

private lemma castVec_step (p : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :
    castVec p (step v) = stepZ p (castVec p v) := by
  simp only [castVec, step, stepZ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private lemma castVec_coords (p n : ℕ) :
    castVec p (coords n) = (stepZ p)^[n] (1, 0, 0, 0) := by
  induction n with
  | zero => simp [coords, castVec]
  | succ n ih =>
    rw [coords, Function.iterate_succ_apply', Function.iterate_succ_apply']
    change castVec p (step (coords n)) = stepZ p ((stepZ p)^[n] (1, 0, 0, 0))
    rw [castVec_step, ih]

private lemma dvd_a_iff (p n : ℕ) :
    p ∣ a n ↔ ((stepZ p)^[n] (1, 0, 0, 0)).2.1 = 0 := by
  have h := congrArg (fun v : Vec p => v.2.1) (castVec_coords p n)
  dsimp only [castVec] at h
  change (a n : ZMod p) = ((stepZ p)^[n] (1, 0, 0, 0)).2.1 at h
  rw [← h, ZMod.natCast_eq_zero_iff]

private lemma stepZ_injective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (stepZ p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- Explicit inverse of stepZ over ZMod p (det = -8, invertible for odd prime p):
  -- Wait: M = [[3,2,3,0],[1,3,0,3],[1,0,3,2],[0,1,1,3]],
  -- M^2 - 6*M = [[5,0,0,12],[0,5,6,0],[0,4,5,0],[2,0,0,5]]?
  -- Even simpler: (3 + √2 + √3)^{-1} = (3 - √2 - √3)(3 + √2 - √3)(3 - √2 + √3) / (-8)
  -- = (3 - √2 - √3)(4 - 2√6) / (-8) = (-1/8) * (12 - 4√2 - 4√3 - 6√6 + 4√3 + 6√2)
  -- Wait: (3 - √2 - √3)(4 - 2√6) = 12 - 6√6 - 4√2 + 4√3 - 4√3 + 6√2 = 12 + 2√2 - 6√6 ?
  -- Check: (3 + √2 + √3) * (6 + √2 - 3√6)?
  -- (3 + √2 + √3) * (6 + √2 - 3√6):
  -- 1: 18 + 2 = 20? Wait: (3 + √2)^2 - 3 = 8 + 6√2; (3 - √2)^2 - 3 = 8 - 6√2;
  -- (3 + √2 - √3)(3 - √2 - √3) = (3 - √3)^2 - 2 = 10 - 6√3;
  -- (3 - √2 + √3)(10 - 6√3) = 30 - 18√3 - 10√2 + 6√6 + 10√3 - 18 = 12 - 10√2 - 8√3 + 6√6!
  -- Check: (3 + √2 + √3) * (12 - 10√2 - 8√3 + 6√6):
  --   1: 36 - 20 - 24 = -8!
  --   √2: 12 - 30 + 18 = 0!
  --   √3: 12 + 12 - 24 = 0!
  --   √6: -10 - 8 + 18 = 0!
  -- YES!! EXACT ADJUGATE = 12 - 10√2 - 8√3 + 6√6, divide by 2: 6 - 5√2 - 4√3 + 3√6 has product -4!
  let adj : Vec p → Vec p := fun v =>
    (6 * v.1 - 10 * v.2.1 - 12 * v.2.2.1 + 18 * v.2.2.2,
     -5 * v.1 + 6 * v.2.1 + 9 * v.2.2.1 - 12 * v.2.2.2,
     -4 * v.1 + 6 * v.2.1 + 6 * v.2.2.1 - 10 * v.2.2.2,
     3 * v.1 - 4 * v.2.1 - 5 * v.2.2.1 + 6 * v.2.2.2)
  have hcomp : ∀ v : Vec p, adj (stepZ p v) =
      ((-4 : ZMod p) * v.1, (-4 : ZMod p) * v.2.1, (-4 : ZMod p) * v.2.2.1, (-4 : ZMod p) * v.2.2.2) := by
    rintro ⟨a, b, c, d⟩
    simp only [adj, stepZ, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have h4 : (-4 : ZMod p) ≠ 0 := by
    intro h0
    have h40 : (4 : ZMod p) = 0 := by linear_combination -h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h40
    have := hp.two_le
    have := Nat.le_of_dvd (by omega) hdvd
    interval_cases p <;> (try omega) <;> norm_num at hp
  intro u v huv
  have h := congrArg adj huv
  rw [hcomp u, hcomp v] at h
  rcases u with ⟨u1, u2, u3, u4⟩
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨mul_left_cancel₀ h4 h.1, mul_left_cancel₀ h4 h.2.1,
    mul_left_cancel₀ h4 h.2.2.1, mul_left_cancel₀ h4 h.2.2.2⟩

private lemma stepZ2_init : (stepZ 2)^[2] (1, 0, 0, 0) = (0, 0, 0, 0) := by decide
private lemma stepZ2_fix : stepZ 2 (0, 0, 0, 0) = (0, 0, 0, 0) := by decide

private theorem proof : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hzero : ∀ n : ℕ, 2 ≤ n → (stepZ 2)^[n] (1, 0, 0, 0) = (0, 0, 0, 0) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn2 : n = 1
        · subst hn2; exact stepZ2_init
        · rw [Function.iterate_succ_apply', ih (by omega)]; exact stepZ2_fix
    have hall : ∀ n : ℕ, 2 ≤ n → 2 ∣ a n := by
      intro n hn
      rw [dvd_a_iff, hzero n hn]
    refine ⟨?_, 2, 1, by omega, fun n hn => by simp [hall n hn, hall (n + 1) (by omega)]⟩
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    exact ⟨b + 2, hall (b + 2) (by omega), by omega⟩
  · have hinj : Function.Injective (stepZ p) := stepZ_injective hp hp2
    obtain ⟨i, j, hne, hij⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (stepZ p)^[n] (1, 0, 0, 0))
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    let T := j - i
    have hT : 0 < T := by omega
    have hper0 : (stepZ p)^[T] (1, 0, 0, 0) = (1, 0, 0, 0) := by
      have hji : j = i + T := by omega
      rw [hji, Function.iterate_add_apply] at hij
      exact hinj.iterate i hij.symm
    have hper : ∀ n : ℕ, (stepZ p)^[n + T] (1, 0, 0, 0) = (stepZ p)^[n] (1, 0, 0, 0) := by
      intro n
      rw [Function.iterate_add_apply, hper0]
    have hmulT : ∀ k : ℕ, (stepZ p)^[k * T] (1, 0, 0, 0) = (1, 0, 0, 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, hper, ih]
    refine ⟨?_, 0, T, hT, fun n _ => by rw [dvd_a_iff, dvd_a_iff, hper]⟩
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    refine ⟨(b + 1) * T, ?_, by nlinarith⟩
    simp only [Set.mem_setOf_eq, dvd_a_iff, hmulT (b + 1)]

end OMA.P_oeis_a377114

theorem OMA.solution : type_of% @OMA.S_oeis_a377114.main := OMA.P_oeis_a377114.proof
