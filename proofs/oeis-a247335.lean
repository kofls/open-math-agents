import OMAStatements.S_oeis_a247335

namespace OMA.P_oeis_a247335

open PowerSeries OMA.S_oeis_a247335

private noncomputable def rho : ℝ := 19 + 6 * Real.sqrt 10
private noncomputable def rhoInv : ℝ := 19 - 6 * Real.sqrt 10

private theorem sqrt10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)

private theorem rho_mul_rhoInv : rho * rhoInv = 1 := by
  unfold rho rhoInv
  nlinarith [sqrt10_sq]

private theorem rho_add_rhoInv : rho + rhoInv = 38 := by
  unfold rho rhoInv
  ring

private theorem rho_pos : 0 < rho := by
  unfold rho
  have : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem rhoInv_pos : 0 < rhoInv := by
  have h := rho_mul_rhoInv
  nlinarith [rho_pos]

private theorem rho_ne_one : rho ≠ 1 := by
  unfold rho
  have : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem rho_ne_rhoInv : rho ≠ rhoInv := by
  unfold rho rhoInv
  have : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem inscribed_radius {x y r : ℝ} (h : Inscribed x y r) :
    r = 1 - (3 / 2 * x) ^ 2 := by
  obtain ⟨_, hy, _, _, _, heq⟩ := h
  rw [hy] at heq
  linarith

private theorem inscribed_p_bounds {x y r : ℝ} (h : Inscribed x y r) :
    -1 < 3 / 2 * x ∧ 3 / 2 * x < 1 := by
  have hr : r = 1 - (3 / 2 * x) ^ 2 := inscribed_radius h
  have hpos : 0 < r := h.1
  constructor <;> nlinarith

private theorem touch_step {x y r x' y' r' : ℝ} (h1 : Inscribed x y r) (h2 : Inscribed x' y' r')
    (ht : Touch x y r x' y' r') :
    let w := (1 + 3 / 2 * x) / (1 - 3 / 2 * x)
    let w' := (1 + 3 / 2 * x') / (1 - 3 / 2 * x')
    w' = rho * w ∨ w' = rhoInv * w := by
  intro w w'
  obtain ⟨hne, htang⟩ := ht
  have hy : y = r := h1.2.1
  have hy' : y' = r' := h2.2.1
  have hr : r = 1 - (3 / 2 * x) ^ 2 := inscribed_radius h1
  have hr' : r' = 1 - (3 / 2 * x') ^ 2 := inscribed_radius h2
  have hp1 := inscribed_p_bounds h1
  have hp2 := inscribed_p_bounds h2
  have hext : (x' - x) ^ 2 = 4 * r * r' := by
    rcases htang with he | hi
    · rw [hy, hy'] at he; linarith
    · rw [hy, hy'] at hi
      have hx : x' = x := by nlinarith
      have hrr : r' = r := by rw [hr, hr', hx]
      have hyy : y' = y := by rw [hy, hy', hrr]
      exact absurd (by simp [hx, hyy, hrr]) hne
  set p : ℝ := 3 / 2 * x
  set p' : ℝ := 3 / 2 * x'
  have hp_eq : (p' - p) ^ 2 = 9 * (1 - p ^ 2) * (1 - p' ^ 2) := by
    have hpx : x' - x = 2 / 3 * (p' - p) := by dsimp [p, p']; ring
    rw [hpx, hr, hr'] at hext
    linarith
  have hd1 : 1 - p ≠ 0 := by linarith [hp1.2]
  have hd2 : 1 - p' ≠ 0 := by linarith [hp2.2]
  have hw_sub : w' - w = 2 * (p' - p) / ((1 - p') * (1 - p)) := by
    have hw1 : w = (1 + p) / (1 - p) := rfl
    have hw2 : w' = (1 + p') / (1 - p') := rfl
    rw [hw1, hw2, div_sub_div _ _ hd2 hd1]
    ring
  have hw_mul : w' * w = (1 + p') * (1 + p) / ((1 - p') * (1 - p)) := by
    dsimp only [w, w', p, p'] at hd1 hd2 ⊢
    field_simp [hd1, hd2]
  have hquad : (w' - w) ^ 2 = 36 * (w' * w) := by
    rw [hw_sub, hw_mul]
    have hd : (1 - p') * (1 - p) ≠ 0 := mul_ne_zero hd2 hd1
    field_simp [hd]
    nlinarith [hp_eq]
  have hfact : (w' - rho * w) * (w' - rhoInv * w) = 0 := by
    have h1' : (w' - rho * w) * (w' - rhoInv * w) =
        w' ^ 2 - (rho + rhoInv) * (w' * w) + (rho * rhoInv) * w ^ 2 := by ring
    rw [h1', rho_add_rhoInv, rho_mul_rhoInv]
    linarith
  rcases mul_eq_zero.mp hfact with h | h
  · left; linarith
  · right; linarith

private theorem exists_chain : ∃ u v R : ℕ → ℝ, IsChain u v R := by
  let w : ℕ → ℝ := fun n => rho ^ n
  let p : ℕ → ℝ := fun n => (w n - 1) / (w n + 1)
  let u : ℕ → ℝ := fun n => 2 / 3 * p n
  let R : ℕ → ℝ := fun n => 1 - p n ^ 2
  refine ⟨u, R, R, ?_, ?_, ?_, ?_⟩
  · intro n
    have hw_pos : 0 < w n := pow_pos rho_pos n
    have hden : 0 < w n + 1 := by linarith
    have hp_lt1 : p n < 1 := by
      dsimp only [p]
      rw [div_lt_one hden]
      linarith
    have hp_gt_neg1 : -1 < p n := by
      dsimp only [p]
      rw [lt_div_iff₀ hden]
      linarith
    have hR_pos : 0 < R n := by dsimp only [R]; nlinarith
    have hR_le1 : R n ≤ 1 := by dsimp only [R]; nlinarith
    refine ⟨hR_pos, rfl, ?_, ?_, by linarith, ?_⟩
    · dsimp only [u]; linarith
    · dsimp only [u]; linarith
    · dsimp only [u, R]; ring
  · simp [R, p, w]
  · intro n
    have hw_pos : 0 < w n := pow_pos rho_pos n
    have hwn1 : w (n + 1) = rho * w n := by simp [w, pow_succ']
    have hden1 : 0 < w n + 1 := by linarith
    have hden2 : 0 < w (n + 1) + 1 := by rw [hwn1]; nlinarith [rho_pos]
    have hne : (u (n + 1), R (n + 1), R (n + 1)) ≠ (u n, R n, R n) := by
      intro h
      have hu : u (n + 1) = u n := congr_arg Prod.fst h
      have hp : p (n + 1) = p n := by dsimp only [u] at hu; linarith
      dsimp only [p] at hp
      have hmul := (div_eq_div_iff hden2.ne' hden1.ne').mp hp
      have hweq : w (n + 1) = w n := by linarith
      rw [hwn1] at hweq
      have : rho = 1 := by nlinarith
      exact rho_ne_one this
    refine ⟨hne, Or.inl ?_⟩
    have hR_eq : ∀ k, R k = 4 * w k / (w k + 1) ^ 2 := by
      intro k
      have hk_pos : 0 < w k + 1 := by linarith [pow_pos rho_pos k]
      dsimp only [R, p]
      field_simp [hk_pos.ne']
      ring
    have hp_diff : p (n + 1) - p n = 2 * (w (n + 1) - w n) / ((w (n + 1) + 1) * (w n + 1)) := by
      dsimp only [p]
      field_simp [hden2.ne', hden1.ne']
      ring
    have hquad : (w (n + 1) - w n) ^ 2 = 36 * (w (n + 1) * w n) := by
      rw [hwn1]
      have hrho_sq : (rho - 1) ^ 2 = 36 * rho := by
        unfold rho; linear_combination 36 * sqrt10_sq
      linear_combination (w n) ^ 2 * hrho_sq
    have hu_sq : (u (n + 1) - u n) ^ 2 = 4 * R n * R (n + 1) := by
      have hu_diff : u (n + 1) - u n = 2 / 3 * (p (n + 1) - p n) := by dsimp only [u]; ring
      rw [hu_diff, hp_diff, hR_eq n, hR_eq (n + 1)]
      field_simp [hden1.ne', hden2.ne']
      nlinarith [hquad]
    linarith
  · intro n h
    have hu : u (n + 2) = u n := congr_arg Prod.fst h
    have hp : p (n + 2) = p n := by dsimp only [u] at hu; linarith
    have hden1 : 0 < w n + 1 := by linarith [pow_pos rho_pos n]
    have hden2 : 0 < w (n + 2) + 1 := by linarith [pow_pos rho_pos (n + 2)]
    dsimp only [p] at hp
    have hmul := (div_eq_div_iff hden2.ne' hden1.ne').mp hp
    have hweq : w (n + 2) = w n := by linarith
    have hwn2 : w (n + 2) = rho ^ 2 * w n := by simp [w, pow_add]; ring
    rw [hwn2] at hweq
    have hw_pos : 0 < w n := pow_pos rho_pos n
    have hrho2 : rho ^ 2 = 1 := by nlinarith
    have hrho_gt1 : 1 < rho := by
      unfold rho
      have : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    nlinarith

private theorem curvature_formula {u v R : ℕ → ℝ} (hc : IsChain u v R) (n : ℕ) :
    1 / R n = (rho ^ n + rhoInv ^ n + 2) / 4 := by
  obtain ⟨hins, hR0, htouch, hne2⟩ := hc
  let w : ℕ → ℝ := fun k => (1 + 3 / 2 * u k) / (1 - 3 / 2 * u k)
  have hw_pos : ∀ k, 0 < w k := by
    intro k
    have hp := inscribed_p_bounds (hins k)
    exact div_pos (by linarith) (by linarith)
  have hw0 : w 0 = 1 := by
    have hr0 := inscribed_radius (hins 0)
    rw [hR0] at hr0
    have hu0 : u 0 = 0 := by nlinarith
    simp [w, hu0]
  have hstep : ∀ k, w (k + 1) = rho * w k ∨ w (k + 1) = rhoInv * w k :=
    fun k => touch_step (hins k) (hins (k + 1)) (htouch k)
  have hw_ne2 : ∀ k, w (k + 2) ≠ w k := by
    intro k hweq
    have hp1 := inscribed_p_bounds (hins k)
    have hp2 := inscribed_p_bounds (hins (k + 2))
    have hd1 : 1 - 3 / 2 * u k ≠ 0 := by linarith
    have hd2 : 1 - 3 / 2 * u (k + 2) ≠ 0 := by linarith
    dsimp only [w] at hweq
    have hmul := (div_eq_div_iff hd2 hd1).mp hweq
    have hu : u (k + 2) = u k := by linarith
    have hR : R (k + 2) = R k := by
      rw [inscribed_radius (hins (k + 2)), inscribed_radius (hins k), hu]
    have hv : v (k + 2) = v k := by
      rw [(hins (k + 2)).2.1, (hins k).2.1, hR]
    exact hne2 k (by simp [hu, hv, hR])
  have hw_pow : (∀ k, w k = rho ^ k) ∨ (∀ k, w k = rhoInv ^ k) := by
    rcases hstep 0 with h1 | h1
    · left
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [hw0]
        | 1 => rw [h1, hw0]; ring
        | m + 2 =>
          have hm := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          rcases hstep (m + 1) with hgo | hback
          · rw [hgo, hm1]; ring
          · exfalso
            apply hw_ne2 m
            rw [hback, hm1, hm, pow_succ']
            calc rhoInv * (rho * rho ^ m) = (rho * rhoInv) * rho ^ m := by ring
              _ = rho ^ m := by rw [rho_mul_rhoInv, one_mul]
    · right
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [hw0]
        | 1 => rw [h1, hw0]; ring
        | m + 2 =>
          have hm := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          rcases hstep (m + 1) with hback | hgo
          · exfalso
            apply hw_ne2 m
            rw [hback, hm1, hm, pow_succ']
            calc rho * (rhoInv * rhoInv ^ m) = (rho * rhoInv) * rhoInv ^ m := by ring
              _ = rhoInv ^ m := by rw [rho_mul_rhoInv, one_mul]
          · rw [hgo, hm1]; ring
  have hcurv_w : 1 / R n = (w n + (w n)⁻¹ + 2) / 4 := by
    have hr := inscribed_radius (hins n)
    have hp := inscribed_p_bounds (hins n)
    have hRpos : 0 < R n := (hins n).1
    have hwn_pos : 0 < w n := hw_pos n
    have hd1 : 1 - 3 / 2 * u n ≠ 0 := by linarith
    have hd2 : 1 + 3 / 2 * u n ≠ 0 := by linarith
    set q : ℝ := 3 / 2 * u n
    have hwq : w n = (1 + q) / (1 - q) := rfl
    have hwinv : (w n)⁻¹ = (1 - q) / (1 + q) := by rw [hwq, inv_div]
    have hRq : R n = (1 - q) * (1 + q) := by rw [hr]; dsimp only [q]; ring
    rw [hwq, hwinv, hRq]
    have h1 : (1 + q) / (1 - q) + (1 - q) / (1 + q) + 2 = 4 / ((1 - q) * (1 + q)) := by
      rw [div_add_div _ _ hd1 hd2]
      have hd : (1 - q) * (1 + q) ≠ 0 := mul_ne_zero hd1 hd2
      field_simp [hd]
      ring
    rw [h1]
    ring
  rw [hcurv_w]
  rcases hw_pow with hall | hall
  · rw [hall n]
    have hinv : (rho ^ n)⁻¹ = rhoInv ^ n := by
      rw [← inv_pow]
      congr 1
      exact inv_eq_of_mul_eq_one_right rho_mul_rhoInv
    rw [hinv]
  · rw [hall n]
    have hinv : (rhoInv ^ n)⁻¹ = rho ^ n := by
      rw [← inv_pow]
      congr 1
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact rho_mul_rhoInv)
    rw [hinv]
    ring

private theorem proof :
    (∃ u v R : ℕ → ℝ, IsChain u v R) ∧
    ∀ u v R : ℕ → ℝ, IsChain u v R →
      (∀ n, 3 ≤ n → 1 / R n = 39 * (1 / R (n - 1)) - 39 * (1 / R (n - 2)) + 1 / R (n - 3)) ∧
      PowerSeries.mk (fun n => 1 / R n) * ((X - 1) * (X ^ 2 - 38 * X + 1)) =
        -(10 * X ^ 2 - 29 * X + 1) := by
  refine ⟨exists_chain, fun u v R hc => ?_⟩
  have ha : ∀ n, 1 / R n = (rho ^ n + rhoInv ^ n + 2) / 4 := curvature_formula hc
  have hrec : ∀ n, 3 ≤ n →
      1 / R n = 39 * (1 / R (n - 1)) - 39 * (1 / R (n - 2)) + 1 / R (n - 3) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hs1 : m + 3 - 1 = m + 2 := by omega
    have hs2 : m + 3 - 2 = m + 1 := by omega
    simp only [hs1, hs2, Nat.add_sub_cancel, ha]
    have hr2 : rho ^ 2 = 38 * rho - 1 := by
      have := rho_add_rhoInv
      have := rho_mul_rhoInv
      nlinarith
    have hi2 : rhoInv ^ 2 = 38 * rhoInv - 1 := by
      have := rho_add_rhoInv
      have := rho_mul_rhoInv
      nlinarith
    have hr3 : rho ^ 3 = 39 * rho ^ 2 - 39 * rho + 1 := by nlinarith
    have hi3 : rhoInv ^ 3 = 39 * rhoInv ^ 2 - 39 * rhoInv + 1 := by nlinarith
    have hpowr1 : rho ^ (m + 1) = rho ^ m * rho := pow_succ rho m
    have hpowr2 : rho ^ (m + 2) = rho ^ m * rho ^ 2 := pow_add rho m 2
    have hpowr3 : rho ^ (m + 3) = rho ^ m * rho ^ 3 := pow_add rho m 3
    have hpowi1 : rhoInv ^ (m + 1) = rhoInv ^ m * rhoInv := pow_succ rhoInv m
    have hpowi2 : rhoInv ^ (m + 2) = rhoInv ^ m * rhoInv ^ 2 := pow_add rhoInv m 2
    have hpowi3 : rhoInv ^ (m + 3) = rhoInv ^ m * rhoInv ^ 3 := pow_add rhoInv m 3
    rw [hpowr1, hpowr2, hpowr3, hpowi1, hpowi2, hpowi3, hr3, hi3]
    ring
  refine ⟨hrec, ?_⟩
  have ha0 : 1 / R 0 = 1 := by rw [ha 0]; norm_num
  have ha1 : 1 / R 1 = 10 := by
    rw [ha 1, pow_one, pow_one, rho_add_rhoInv]; norm_num
  have ha2 : 1 / R 2 = 361 := by
    rw [ha 2]
    have hsq : rho ^ 2 + rhoInv ^ 2 = (rho + rhoInv) ^ 2 - 2 * (rho * rhoInv) := by ring
    rw [hsq, rho_add_rhoInv, rho_mul_rhoInv]
    norm_num
  have hpoly : ((X - 1) * (X ^ 2 - 38 * X + 1) : PowerSeries ℝ) =
      X ^ 3 - 39 * X ^ 2 + 39 * X - 1 := by ring
  rw [hpoly]
  have hcoeff_pow : ∀ (k n : ℕ) (f : PowerSeries ℝ),
      PowerSeries.coeff n (f * PowerSeries.X ^ k) =
        if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
    intro k n f
    rw [mul_comm]
    exact PowerSeries.coeff_X_pow_mul' f k n
  have hcoeff_X_pow : ∀ (k n : ℕ),
      PowerSeries.coeff n (PowerSeries.X ^ k : PowerSeries ℝ) = if n = k then 1 else 0 := by
    intro k n
    simp [PowerSeries.coeff_X_pow, eq_comm]
  ext n
  have hlhs :
      PowerSeries.coeff n
        (PowerSeries.mk (fun k => 1 / R k) * (X ^ 3 - 39 * X ^ 2 + 39 * X - 1)) =
      (if 3 ≤ n then 1 / R (n - 3) else 0) - 39 * (if 2 ≤ n then 1 / R (n - 2) else 0) +
        39 * (if 1 ≤ n then 1 / R (n - 1) else 0) - 1 / R n := by
    have hexp :
        (PowerSeries.mk (fun k => 1 / R k) * (X ^ 3 - 39 * X ^ 2 + 39 * X - 1) : PowerSeries ℝ) =
        PowerSeries.mk (fun k => 1 / R k) * X ^ 3 -
          (39 : ℝ) • (PowerSeries.mk (fun k => 1 / R k) * X ^ 2) +
          (39 : ℝ) • (PowerSeries.mk (fun k => 1 / R k) * X ^ 1) -
          PowerSeries.mk (fun k => 1 / R k) := by
      simp only [PowerSeries.smul_eq_C_mul, map_ofNat]
      ring
    rw [hexp]
    simp only [map_add, map_sub, map_smul, hcoeff_pow, PowerSeries.coeff_mk, smul_eq_mul]
  have hrhs :
      PowerSeries.coeff n (-(10 * X ^ 2 - 29 * X + 1) : PowerSeries ℝ) =
      -(10 * (if n = 2 then 1 else 0) - 29 * (if n = 1 then 1 else 0) + (if n = 0 then 1 else 0)) := by
    have hexp :
        (-(10 * X ^ 2 - 29 * X + 1) : PowerSeries ℝ) =
        -((10 : ℝ) • X ^ 2 - (29 : ℝ) • X ^ 1 + X ^ 0) := by
      simp only [PowerSeries.smul_eq_C_mul, map_ofNat]
      ring
    rw [hexp]
    simp only [map_neg, map_add, map_sub, map_smul, hcoeff_X_pow, smul_eq_mul]
  rw [hlhs, hrhs]
  match n with
  | 0 => simp [ha0]
  | 1 => simp [ha0, ha1]; norm_num
  | 2 => simp [ha0, ha1, ha2]; norm_num
  | k + 3 =>
    have hr := hrec (k + 3) (by omega)
    simp only [show 3 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 1 ≤ k + 3 by omega, if_true,
      show ¬ k + 3 = 2 by omega, show ¬ k + 3 = 1 by omega, show ¬ k + 3 = 0 by omega, if_false]
    linarith

end OMA.P_oeis_a247335

theorem OMA.solution : type_of% @OMA.S_oeis_a247335.main := OMA.P_oeis_a247335.proof
