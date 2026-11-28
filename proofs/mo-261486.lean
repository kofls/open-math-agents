import OMAStatements.S_mo_261486

open OMA.S_mo_261486

private lemma pow_mod_step {n : ℕ} (a b c : ZMod n) (h : a * b = c) : a * b = c := h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261486.main) := by
  intro h
  have hnot := h 279 (by omega) 5 (by decide)
  apply hnot
  have h1 : (279 : ZMod 125) ^ 278 = 111 := by
    have ha : (279 : ZMod 125) = 29 := by decide
    rw [ha]
    have h2 : (29 : ZMod 125) ^ 2 = 91 := by decide
    have h4 : (29 : ZMod 125) ^ 4 = 31 := by
      calc (29 : ZMod 125) ^ 4 = ((29 : ZMod 125) ^ 2) ^ 2 := by ring
        _ = 91 ^ 2 := by rw [h2]
        _ = 31 := by decide
    have h8 : (29 : ZMod 125) ^ 8 = 86 := by
      calc (29 : ZMod 125) ^ 8 = ((29 : ZMod 125) ^ 4) ^ 2 := by ring
        _ = 31 ^ 2 := by rw [h4]
        _ = 86 := by decide
    have h16 : (29 : ZMod 125) ^ 16 = 21 := by
      calc (29 : ZMod 125) ^ 16 = ((29 : ZMod 125) ^ 8) ^ 2 := by ring
        _ = 86 ^ 2 := by rw [h8]
        _ = 21 := by decide
    have h32 : (29 : ZMod 125) ^ 32 = 66 := by
      calc (29 : ZMod 125) ^ 32 = ((29 : ZMod 125) ^ 16) ^ 2 := by ring
        _ = 21 ^ 2 := by rw [h16]
        _ = 66 := by decide
    have h64 : (29 : ZMod 125) ^ 64 = 106 := by
      calc (29 : ZMod 125) ^ 64 = ((29 : ZMod 125) ^ 32) ^ 2 := by ring
        _ = 66 ^ 2 := by rw [h32]
        _ = 106 := by decide
    have h128 : (29 : ZMod 125) ^ 128 = 111 := by
      calc (29 : ZMod 125) ^ 128 = ((29 : ZMod 125) ^ 64) ^ 2 := by ring
        _ = 106 ^ 2 := by rw [h64]
        _ = 111 := by decide
    have h256 : (29 : ZMod 125) ^ 256 = 71 := by
      calc (29 : ZMod 125) ^ 256 = ((29 : ZMod 125) ^ 128) ^ 2 := by ring
        _ = 111 ^ 2 := by rw [h128]
        _ = 71 := by decide
    -- 278 = 256 + 16 + 4 + 2
    calc (29 : ZMod 125) ^ 278
        = (29 : ZMod 125) ^ 256 * (29 : ZMod 125) ^ 16 * (29 : ZMod 125) ^ 4 * (29 : ZMod 125) ^ 2 := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = 71 * 21 * 31 * 91 := by rw [h256, h16, h4, h2]
      _ = 111 := by decide
  have h2 : (278 : ZMod 125) ^ 278 = 14 := by
    have hb : (278 : ZMod 125) = 28 := by decide
    rw [hb]
    have h2' : (28 : ZMod 125) ^ 2 = 34 := by decide
    have h4 : (28 : ZMod 125) ^ 4 = 31 := by
      calc (28 : ZMod 125) ^ 4 = ((28 : ZMod 125) ^ 2) ^ 2 := by ring
        _ = 34 ^ 2 := by rw [h2']
        _ = 31 := by decide
    have h8 : (28 : ZMod 125) ^ 8 = 86 := by
      calc (28 : ZMod 125) ^ 8 = ((28 : ZMod 125) ^ 4) ^ 2 := by ring
        _ = 31 ^ 2 := by rw [h4]
        _ = 86 := by decide
    have h16 : (28 : ZMod 125) ^ 16 = 21 := by
      calc (28 : ZMod 125) ^ 16 = ((28 : ZMod 125) ^ 8) ^ 2 := by ring
        _ = 86 ^ 2 := by rw [h8]
        _ = 21 := by decide
    have h32 : (28 : ZMod 125) ^ 32 = 66 := by
      calc (28 : ZMod 125) ^ 32 = ((28 : ZMod 125) ^ 16) ^ 2 := by ring
        _ = 21 ^ 2 := by rw [h16]
        _ = 66 := by decide
    have h64 : (28 : ZMod 125) ^ 64 = 106 := by
      calc (28 : ZMod 125) ^ 64 = ((28 : ZMod 125) ^ 32) ^ 2 := by ring
        _ = 66 ^ 2 := by rw [h32]
        _ = 106 := by decide
    have h128 : (28 : ZMod 125) ^ 128 = 111 := by
      calc (28 : ZMod 125) ^ 128 = ((28 : ZMod 125) ^ 64) ^ 2 := by ring
        _ = 106 ^ 2 := by rw [h64]
        _ = 111 := by decide
    have h256 : (28 : ZMod 125) ^ 256 = 71 := by
      calc (28 : ZMod 125) ^ 256 = ((28 : ZMod 125) ^ 128) ^ 2 := by ring
        _ = 111 ^ 2 := by rw [h128]
        _ = 71 := by decide
    calc (28 : ZMod 125) ^ 278
        = (28 : ZMod 125) ^ 256 * (28 : ZMod 125) ^ 16 * (28 : ZMod 125) ^ 4 * (28 : ZMod 125) ^ 2 := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = 71 * 21 * 31 * 34 := by rw [h256, h16, h4, h2']
      _ = 14 := by decide
  have hz : ((d 279 : ℤ) : ZMod 125) = 0 := by
    simp only [d]
    have hsign : ((-1 : ℤ) ^ 280 : ℤ) = 1 := by norm_num
    rw [show 279 + 1 = 280 by rfl, show 279 - 1 = 278 by rfl, hsign, one_mul]
    push_cast
    rw [h1, h2]
    decide
  have hdvd : ((125 : ℕ) : ℤ) ∣ d 279 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d 279) 125).mp hz
  simpa using hdvd
