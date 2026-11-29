import OMAStatements.S_oeis_a121695

namespace OMA.P_oeis_a121695

open OMA.S_oeis_a121695

private lemma a_pair_sum : ∀ n : ℕ, 2 ≤ n →
    a n + a (n - 1) = ((n - 1).factorial : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | k
    · omega
    · omega
    · decide
    · rcases k with _ | k'
      · decide
      · have ih' := ih (k' + 2) (by omega) (by omega)
        have h1 : a (k' + 4) = a (k' + 2) + ((k' : ℤ) + 4) * ((k' + 2).factorial : ℤ) *
            (((k' + 3) / 2 : ℕ) : ℤ) := by
          change a (k' + 1 + 3) = _
          rw [a]
          have c1 : (((k' + 1 : ℕ) : ℤ) + 3) = (k' : ℤ) + 4 := by omega
          have c2 : (k' + 1) + 1 = k' + 2 := by omega
          have c3 : ((k' + 1) + 2) / 2 = (k' + 3) / 2 := by omega
          rw [c1, c2, c3]
        have h2 : a (k' + 3) = a (k' + 1) + ((k' : ℤ) + 3) * ((k' + 1).factorial : ℤ) *
            (((k' + 2) / 2 : ℕ) : ℤ) := by
          simp [a]
        have hsub1 : k' + 4 - 1 = k' + 3 := by omega
        have hsub2 : k' + 2 - 1 = k' + 1 := by omega
        rw [hsub2] at ih'
        rw [hsub1, h1, h2]
        have hfac1 : ((k' + 2).factorial : ℤ) = ((k' + 2 : ℕ) : ℤ) * ((k' + 1).factorial : ℤ) := by
          rw [Nat.factorial_succ, Int.natCast_mul]
        have hfac2 : ((k' + 3).factorial : ℤ) = ((k' + 3 : ℕ) : ℤ) * (((k' + 2 : ℕ) : ℤ) * ((k' + 1).factorial : ℤ)) := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Int.natCast_mul, Int.natCast_mul]
        have hsum_eq : a (k' + 2) + ((k' : ℤ) + 4) * ((k' + 2).factorial : ℤ) * (((k' + 3) / 2 : ℕ) : ℤ) +
            (a (k' + 1) + ((k' : ℤ) + 3) * ((k' + 1).factorial : ℤ) * (((k' + 2) / 2 : ℕ) : ℤ)) =
            (a (k' + 2) + a (k' + 1)) +
            (((k' : ℤ) + 4) * ((k' + 2).factorial : ℤ) * (((k' + 3) / 2 : ℕ) : ℤ) +
             ((k' : ℤ) + 3) * ((k' + 1).factorial : ℤ) * (((k' + 2) / 2 : ℕ) : ℤ)) := by
          omega
        rw [hsum_eq, ih', hfac1, hfac2]
        let F : ℤ := ((k' + 1).factorial : ℤ)
        let q1 : ℤ := (((k' + 3) / 2 : ℕ) : ℤ)
        let q2 : ℤ := (((k' + 2) / 2 : ℕ) : ℤ)
        let q3 : ℤ := (((k' + 5) / 2 : ℕ) : ℤ)
        have hq : (1 + (k' + 4 : ℤ) * (k' + 2 : ℤ)) * q1 + (k' + 3 : ℤ) * q2 =
            (k' + 3 : ℤ) * (k' + 2 : ℤ) * q3 := by
          have hpar : (k' + 2) % 2 = 0 ∨ (k' + 2) % 2 = 1 := by omega
          rcases hpar with hev | hodd
          · have hq1 : q1 = ((k' + 2) / 2 : ℕ) := by dsimp only [q1]; congr 1; omega
            have hq2 : q2 = ((k' + 2) / 2 : ℕ) := rfl
            have hq3 : q3 = (((k' + 2) / 2 : ℕ) : ℤ) + 1 := by
              dsimp only [q3]; have : (k' + 5) / 2 = (k' + 2) / 2 + 1 := by omega
              rw [this, Int.natCast_add]; rfl
            have hk : (k' : ℤ) + 2 = 2 * (((k' + 2) / 2 : ℕ) : ℤ) := by omega
            let m : ℤ := (((k' + 2) / 2 : ℕ) : ℤ)
            rw [hq1, hq2, hq3]
            change (1 + (k' + 4 : ℤ) * (k' + 2 : ℤ)) * m + (k' + 3 : ℤ) * m =
              (k' + 3 : ℤ) * (k' + 2 : ℤ) * (m + 1)
            have hk4 : (k' : ℤ) + 4 = 2 * m + 2 := by omega
            have hk3 : (k' : ℤ) + 3 = 2 * m + 1 := by omega
            have hk2 : (k' : ℤ) + 2 = 2 * m := by omega
            rw [hk4, hk3, hk2]
            simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
            have c1 : 2 * m * (2 * m) * m = 4 * (m * m * m) := by ac_rfl
            have c2 : 2 * (2 * m) * m = 4 * (m * m) := by ac_rfl
            have c3 : 2 * m * (2 * m) = 4 * (m * m) := by ac_rfl
            have c4 : 2 * m * m = 2 * (m * m) := by ac_rfl
            rw [c1, c2, c3, c4]
            omega
          · have hq1 : q1 = (((k' + 2) / 2 : ℕ) : ℤ) + 1 := by
              dsimp only [q1]; have : (k' + 3) / 2 = (k' + 2) / 2 + 1 := by omega
              rw [this, Int.natCast_add]; rfl
            have hq2 : q2 = ((k' + 2) / 2 : ℕ) := rfl
            have hq3 : q3 = (((k' + 2) / 2 : ℕ) : ℤ) + 2 := by
              dsimp only [q3]; have : (k' + 5) / 2 = (k' + 2) / 2 + 2 := by omega
              rw [this, Int.natCast_add]; rfl
            let m : ℤ := (((k' + 2) / 2 : ℕ) : ℤ)
            rw [hq1, hq2, hq3]
            change (1 + (k' + 4 : ℤ) * (k' + 2 : ℤ)) * (m + 1) + (k' + 3 : ℤ) * m =
              (k' + 3 : ℤ) * (k' + 2 : ℤ) * (m + 2)
            have hk4 : (k' : ℤ) + 4 = 2 * m + 3 := by omega
            have hk3 : (k' : ℤ) + 3 = 2 * m + 2 := by omega
            have hk2 : (k' : ℤ) + 2 = 2 * m + 1 := by omega
            rw [hk4, hk3, hk2]
            simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
            have c1 : 2 * m * (2 * m) * m = 4 * (m * m * m) := by ac_rfl
            have c2 : 2 * m * (2 * m) = 4 * (m * m) := by ac_rfl
            have c3 : 2 * m * m = 2 * (m * m) := by ac_rfl
            have c4 : 3 * (2 * m) * m = 6 * (m * m) := by ac_rfl
            have c5 : 2 * (2 * m) * m = 4 * (m * m) := by ac_rfl
            have c6 : 2 * m * (2 * m) * 2 = 8 * (m * m) := by ac_rfl
            have c7 : 3 * m = 3 * m := rfl
            rw [c1, c6, c2, c3, c4, c5]
            omega
        have hL : F * q1 + ((k' + 4 : ℤ) * (((k' + 2 : ℕ) : ℤ) * F) * q1 +
            (k' + 3 : ℤ) * F * q2) =
            F * ((1 + (k' + 4 : ℤ) * (k' + 2 : ℤ)) * q1 + (k' + 3 : ℤ) * q2) := by
          have hk2c : ((k' + 2 : ℕ) : ℤ) = (k' : ℤ) + 2 := by omega
          rw [hk2c]
          have t1 : (k' + 4 : ℤ) * ((k' + 2 : ℤ) * F) * q1 = F * ((k' + 4 : ℤ) * (k' + 2 : ℤ) * q1) := by ac_rfl
          have t2 : (k' + 3 : ℤ) * F * q2 = F * ((k' + 3 : ℤ) * q2) := by ac_rfl
          rw [t1, t2, ← Int.mul_add, ← Int.mul_add, Int.add_mul 1, Int.one_mul, Int.add_assoc]
        have hR : ((k' + 3 : ℕ) : ℤ) * (((k' + 2 : ℕ) : ℤ) * F) * q3 =
            F * ((k' + 3 : ℤ) * (k' + 2 : ℤ) * q3) := by
          have hk2c : ((k' + 2 : ℕ) : ℤ) = (k' : ℤ) + 2 := by omega
          have hk3c : ((k' + 3 : ℕ) : ℤ) = (k' : ℤ) + 3 := by omega
          rw [hk2c, hk3c]; ac_rfl
        change F * q1 + ((k' + 4 : ℤ) * (((k' + 2 : ℕ) : ℤ) * F) * q1 + (k' + 3 : ℤ) * F * q2) =
            ((k' + 3 : ℕ) : ℤ) * (((k' + 2 : ℕ) : ℤ) * F) * q3
        rw [hL, hR, hq]

private lemma b_pair_sum (n : ℕ) (hn : 2 ≤ n) :
    b n + b (n - 1) = ((n - 1).factorial : ℤ) * (((n + 2) / 2 : ℕ) : ℤ) := by
  unfold b
  have ha := a_pair_sum n hn
  have hfac : (n.factorial : ℤ) = (n : ℤ) * ((n - 1).factorial : ℤ) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ, Int.natCast_mul]
    rw [← this]
  have hq : (n : ℤ) + 1 - (((n + 1) / 2 : ℕ) : ℤ) = (((n + 2) / 2 : ℕ) : ℤ) := by omega
  have h1 : (n.factorial : ℤ) - a n + (((n - 1).factorial : ℤ) - a (n - 1)) =
      (n.factorial : ℤ) + ((n - 1).factorial : ℤ) - (a n + a (n - 1)) := by omega
  rw [h1, ha, hfac]
  calc (n : ℤ) * ((n - 1).factorial : ℤ) + ((n - 1).factorial : ℤ) -
        ((n - 1).factorial : ℤ) * (((n + 1) / 2 : ℕ) : ℤ)
      = ((n - 1).factorial : ℤ) * ((n : ℤ) + 1 - (((n + 1) / 2 : ℕ) : ℤ)) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_comm ((n - 1).factorial : ℤ) (n : ℤ)]
    _ = ((n - 1).factorial : ℤ) * (((n + 2) / 2 : ℕ) : ℤ) := by rw [hq]

private lemma main_proof : ∀ n : ℕ, 5 ≤ n →
    b n + b (n - 1) - (n : ℤ) * ((n : ℤ) - 2) * b (n - 2) -
      (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * b (n - 3) -
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * b (n - 4) = 0 := by
  intro n hn
  have hgroup : b n + b (n - 1) - (n : ℤ) * ((n : ℤ) - 2) * b (n - 2) -
      (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * b (n - 3) -
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * b (n - 4) =
      (b n + b (n - 1)) -
      (n : ℤ) * ((n : ℤ) - 2) * (b (n - 2) + b (n - 3)) -
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * (b (n - 3) + b (n - 4)) := by
    have hsplit : (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * b (n - 3) =
        (n : ℤ) * ((n : ℤ) - 2) * b (n - 3) + ((n : ℤ) - 2) * ((n : ℤ) - 3) * b (n - 3) := by
      have h23 : (2 * (n : ℤ) - 3) = (n : ℤ) + ((n : ℤ) - 3) := by omega
      rw [h23, Int.add_mul, Int.add_mul, Int.mul_comm ((n : ℤ) - 3) ((n : ℤ) - 2)]
    rw [hsplit, Int.mul_add, Int.mul_add]
    omega
  rw [hgroup]
  have hs0 := b_pair_sum n (by omega)
  have hs2 := b_pair_sum (n - 2) (by omega)
  have hs3 := b_pair_sum (n - 3) (by omega)
  have heq1 : n - 2 - 1 = n - 3 := by omega
  have heq2 : n - 3 - 1 = n - 4 := by omega
  rw [heq1] at hs2
  rw [heq2] at hs3
  rw [hs0, hs2, hs3]
  have hf1 : ((n - 1).factorial : ℤ) = ((n : ℤ) - 1) * (((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    have h2 : n - 2 = (n - 3) + 1 := by omega
    have h3 : n - 3 = (n - 4) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have c1 : (((n - 4 + 1 + 1 + 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
    have c2 : (((n - 4 + 1 + 1 : ℕ) : ℤ)) = (n : ℤ) - 2 := by omega
    have c3 : (((n - 4 + 1 : ℕ) : ℤ)) = (n : ℤ) - 3 := by omega
    rw [c1, c2, c3]
  have hf3 : ((n - 3).factorial : ℤ) = ((n : ℤ) - 3) * ((n - 4).factorial : ℤ) := by
    have h3 : n - 3 = (n - 4) + 1 := by omega
    conv_lhs => rw [h3, Nat.factorial_succ, Int.natCast_mul]
    have c3 : (((n - 4 + 1 : ℕ) : ℤ)) = (n : ℤ) - 3 := by omega
    rw [c3]
  rw [hf1, hf3]
  let F : ℤ := ((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))
  have hA : ((n : ℤ) - 1) * (((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ))) *
      (((n + 2) / 2 : ℕ) : ℤ) = F * (((n : ℤ) - 1) * (((n + 2) / 2 : ℕ) : ℤ)) := by
    dsimp only [F]; ac_rfl
  have hB : (n : ℤ) * ((n : ℤ) - 2) * (((n : ℤ) - 3) * ((n - 4).factorial : ℤ) *
      (((n - 2 + 2) / 2 : ℕ) : ℤ)) = F * ((n : ℤ) * (((n - 2 + 2) / 2 : ℕ) : ℤ)) := by
    dsimp only [F]; ac_rfl
  have hC : ((n : ℤ) - 2) * ((n : ℤ) - 3) * (((n - 4).factorial : ℤ) *
      (((n - 3 + 2) / 2 : ℕ) : ℤ)) = F * (((n - 3 + 2) / 2 : ℕ) : ℤ) := by
    dsimp only [F]; ac_rfl
  rw [hA, hB, hC, ← Int.mul_sub, ← Int.mul_sub]
  have hzero : ((n : ℤ) - 1) * (((n + 2) / 2 : ℕ) : ℤ) -
      (n : ℤ) * (((n - 2 + 2) / 2 : ℕ) : ℤ) - (((n - 3 + 2) / 2 : ℕ) : ℤ) = 0 := by
    have hq1 : (((n + 2) / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) + 1 := by
      have : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [this, Int.natCast_add]; rfl
    have hq2 : (((n - 2 + 2) / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) := by
      congr 1; omega
    have hq3 : (((n - 3 + 2) / 2 : ℕ) : ℤ) = (((n - 1) / 2 : ℕ) : ℤ) := by
      congr 1; omega
    rw [hq1, hq2, hq3, Int.mul_add, Int.mul_one, Int.sub_mul, Int.one_mul]
    omega
  rw [hzero, Int.mul_zero]

end OMA.P_oeis_a121695

theorem OMA.solution : type_of% @OMA.S_oeis_a121695.main :=
  OMA.P_oeis_a121695.main_proof
