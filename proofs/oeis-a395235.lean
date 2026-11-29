import OMAStatements.S_oeis_a395235

namespace OMA.P_oeis_a395235

open OMA.S_oeis_a395235

private def U : ℕ := 130576328
private def V : ℕ := 7050459

private def seq : ℕ → ℕ × ℕ
  | 0 => (11427, 617)
  | n + 1 =>
    let p := seq n
    (U * p.1 + 343 * V * p.2, V * p.1 + U * p.2)

private lemma uv_pell : (U : ℤ) ^ 2 - 343 * (V : ℤ) ^ 2 = 1 := by
  unfold U V; norm_num

private lemma seq_pell (n : ℕ) :
    ((seq n).1 : ℤ) ^ 2 - 343 * ((seq n).2 : ℤ) ^ 2 = 2 := by
  induction n with
  | zero => unfold seq; norm_num
  | succ n ih =>
    simp only [seq]
    have hUV := uv_pell
    push_cast
    linear_combination hUV * (((seq n).1 : ℤ) ^ 2 - 343 * ((seq n).2 : ℤ) ^ 2) +
      ((U : ℤ) ^ 2 - 343 * (V : ℤ) ^ 2 - 1) * (-2) + ih

private lemma seq_fst_strictMono : StrictMono (fun n => (seq n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h1 : 1 ≤ (seq n).1 := by
    induction n with
    | zero => unfold seq; norm_num
    | succ k ih =>
      simp only [seq, U]
      nlinarith
  simp only [seq, U, V]
  nlinarith

private lemma seq_fst_ge_two (n : ℕ) : 2 ≤ (seq n).1 := by
  have h0 : (seq 0).1 = 11427 := rfl
  have hle : (seq 0).1 ≤ (seq n).1 := seq_fst_strictMono.monotone (Nat.zero_le n)
  omega

private lemma seq_snd_pos (n : ℕ) : 0 < (seq n).2 := by
  induction n with
  | zero => unfold seq; norm_num
  | succ k ih =>
    simp only [seq, U, V]
    nlinarith

private lemma isPowerful_343_mul_sq (y : ℕ) (hy : 0 < y) : IsPowerful (343 * y ^ 2) := by
  refine ⟨by positivity, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with h7 | hy2
  · have h343 : 343 = 7 ^ 3 := by norm_num
    rw [h343] at h7 ⊢
    have hp7 : p ∣ 7 := hp.dvd_of_dvd_pow h7
    have hpeq : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp7
    subst hpeq
    exact dvd_mul_of_dvd_left (by norm_num) _
  · have hpy : p ∣ y := hp.dvd_of_dvd_pow hy2
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) _

private lemma seq_isTerm (n : ℕ) : IsTerm ((seq n).1 ^ 2 - 2) := by
  have hpell := seq_pell n
  have heq : (seq n).1 ^ 2 - 2 = 343 * (seq n).2 ^ 2 := by
    zify [show 2 ≤ (seq n).1 ^ 2 by have := seq_fst_ge_two n; nlinarith]
    linarith
  refine ⟨?_, (seq n).1, seq_fst_ge_two n, rfl⟩
  rw [heq]
  exact isPowerful_343_mul_sq (seq n).2 (seq_snd_pos n)

private theorem proof_main : {N : ℕ | IsTerm N}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => (seq n).1 ^ 2 - 2) ?_ seq_isTerm
  intro a b hab
  dsimp only at hab
  have ha := seq_fst_ge_two a
  have hb := seq_fst_ge_two b
  have ha2 : 4 ≤ (seq a).1 ^ 2 := by nlinarith
  have hb2 : 4 ≤ (seq b).1 ^ 2 := by nlinarith
  have hsq : (seq a).1 ^ 2 = (seq b).1 ^ 2 := by omega
  have h1 : (seq a).1 = (seq b).1 := by nlinarith
  exact seq_fst_strictMono.injective h1

end OMA.P_oeis_a395235

theorem OMA.solution : type_of% @OMA.S_oeis_a395235.main :=
  OMA.P_oeis_a395235.proof_main
