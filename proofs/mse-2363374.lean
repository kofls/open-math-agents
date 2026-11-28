import OMAStatements.S_mse_2363374

open MvPolynomial

namespace OMA.S_mse_2363374.Disproof

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mon_apply_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

private lemma mon_apply_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private lemma mon_inj {a b a' b' : ℕ} (h : mon a b = mon a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp only [mon_apply_zero, mon_apply_one] at h0 h1
  exact ⟨h0, h1⟩

private lemma mon_eq_iff (a b a' b' : ℕ) : mon a b = mon a' b' ↔ a = a' ∧ b = b' :=
  ⟨mon_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private lemma X_pow_mul_X_pow (a b : ℕ) :
    (X 0 : MvPolynomial (Fin 2) ℤ) ^ a * (X 1 : MvPolynomial (Fin 2) ℤ) ^ b =
      monomial (mon a b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul, mon]

private lemma C_mul_X_pow_mul (c : ℤ) (a b : ℕ) :
    C c * ((X 0 : MvPolynomial (Fin 2) ℤ) ^ a * (X 1 : MvPolynomial (Fin 2) ℤ) ^ b) =
      monomial (mon a b) c := by
  rw [X_pow_mul_X_pow, MvPolynomial.C_mul_monomial, mul_one]

private lemma seq7_eq :
    seq 7 =
      monomial (mon 0 1) 1 + monomial (mon 0 2) 4 + monomial (mon 0 3) 6 +
      monomial (mon 0 4) 5 + monomial (mon 2 0) 1 + monomial (mon 2 1) 6 +
      monomial (mon 2 2) 10 + monomial (mon 2 3) 8 + monomial (mon 4 0) 3 +
      monomial (mon 4 1) 6 + monomial (mon 4 2) 8 + monomial (mon 6 0) 2 +
      monomial (mon 6 1) 4 + monomial (mon 8 0) 1 := by
  have h1 : seq 7 =
      C 1 * ((X 0) ^ 0 * (X 1) ^ 1) + C 4 * ((X 0) ^ 0 * (X 1) ^ 2) +
      C 6 * ((X 0) ^ 0 * (X 1) ^ 3) + C 5 * ((X 0) ^ 0 * (X 1) ^ 4) +
      C 1 * ((X 0) ^ 2 * (X 1) ^ 0) + C 6 * ((X 0) ^ 2 * (X 1) ^ 1) +
      C 10 * ((X 0) ^ 2 * (X 1) ^ 2) + C 8 * ((X 0) ^ 2 * (X 1) ^ 3) +
      C 3 * ((X 0) ^ 4 * (X 1) ^ 0) + C 6 * ((X 0) ^ 4 * (X 1) ^ 1) +
      C 8 * ((X 0) ^ 4 * (X 1) ^ 2) + C 2 * ((X 0) ^ 6 * (X 1) ^ 0) +
      C 4 * ((X 0) ^ 6 * (X 1) ^ 1) + C 1 * ((X 0) ^ 8 * (X 1) ^ 0) := by
    simp only [seq, map_one, map_ofNat]
    ring
  simpa only [C_mul_X_pow_mul] using h1

private def pairs : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (2, 0), (2, 1), (2, 2), (2, 3),
   (4, 0), (4, 1), (4, 2), (6, 0), (6, 1), (8, 0)}

private lemma pairs_card : pairs.card = 14 := by decide

private lemma pairs_sub_support :
    pairs.image (fun p => mon p.1 p.2) ⊆ (seq 7).support := by
  intro m hm
  rw [Finset.mem_image] at hm
  rcases hm with ⟨⟨a, b⟩, hab, rfl⟩
  rw [MvPolynomial.mem_support_iff, seq7_eq]
  simp only [pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [MvPolynomial.coeff_add, mon_eq_iff]

private lemma not_main : ¬ (∀ n : ℕ, 1 ≤ n → (seq n).support.card = Nat.fib n) := by
  intro h
  have h7 := h 7 (by decide)
  have hfib : Nat.fib 7 = 13 := by decide
  rw [hfib] at h7
  have hle : (pairs.image (fun p => mon p.1 p.2)).card ≤ (seq 7).support.card :=
    Finset.card_le_card pairs_sub_support
  have hinj : Function.Injective (fun p : ℕ × ℕ => mon p.1 p.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ heq
    obtain ⟨h1, h2⟩ := mon_inj heq
    exact Prod.ext h1 h2
  rw [Finset.card_image_of_injective _ hinj, pairs_card, h7] at hle
  omega

end OMA.S_mse_2363374.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2363374.main) :=
  OMA.S_mse_2363374.Disproof.not_main
