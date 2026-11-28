import OMAStatements.S_mo_150061

/-!
Disproof of MathOverflow 150061 (`mo-150061`):
Take `X = Set.Icc (0 : ℝ) 1` and `G = Multiplicative ℤ` (with discrete topology) acting on `X`
via the iterates of the order-preserving homeomorphism
  `T(x) = if x = 0 then 0 else x + (1/16) * x^4 * sin(π / x)^2`.
- `T` fixes `0` and `1/(k+1)` for every `k : ℕ`, and satisfies `T(x) > x` on each open interval
  `(1/(k+2), 1/(k+1))`.
- Hence for every `k : ℕ`, the forward orbit of the midpoint of `(1/(k+2), 1/(k+1))` is strictly
  increasing and converges to `1/(k+1)`, placing `1/(k+1) ∈ AccumulationOfOrbits G X`.
- Conversely, `0` is fixed by `T` and every `x > 0` lies above some fixed point `1/(k+1)`, so
  its entire `ℤ`-orbit stays `≥ 1/(k+1) > 0`; thus `0 ∉ AccumulationOfOrbits G X`.
- Since `1/(k+1) → 0`, `AccumulationOfOrbits G X` is not closed.
-/

namespace MO150061

open Set Filter
open scoped Topology

private abbrev UnitI := Set.Icc (0 : ℝ) 1

private noncomputable def Tfun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x + (1 / 16 : ℝ) * x ^ 4 * (Real.sin (Real.pi / x)) ^ 2

private lemma Tfun_zero : Tfun 0 = 0 := by simp [Tfun]

private lemma Tfun_inv_nat (k : ℕ) : Tfun (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
  have hne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
  simp only [Tfun, if_neg hne]
  have hdiv : Real.pi / (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [hdiv, Real.sin_nat_mul_pi]
  ring

private lemma Tfun_one : Tfun 1 = 1 := by
  simpa using Tfun_inv_nat 0

private lemma le_Tfun (x : ℝ) : x ≤ Tfun x := by
  by_cases hx : x = 0
  · subst hx; simp [Tfun]
  · simp only [Tfun, if_neg hx]
    have h1 : 0 ≤ (1 / 16 : ℝ) * x ^ 4 * (Real.sin (Real.pi / x)) ^ 2 := by positivity
    linarith

private lemma hasDerivAt_Tfun {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Tfun
      (1 + (1 / 4 : ℝ) * x ^ 3 * (Real.sin (Real.pi / x)) ^ 2 -
        (Real.pi / 8 : ℝ) * x ^ 2 * Real.sin (Real.pi / x) * Real.cos (Real.pi / x)) x := by
  have heq : Tfun =ᶠ[𝓝 x] fun y => y + (1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [Tfun, hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_id : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hd_pow : HasDerivAt (fun y : ℝ => (1 / 16 : ℝ) * y ^ 4) ((1 / 16 : ℝ) * (4 * x ^ 3)) x := by
    simpa using (hasDerivAt_pow 4 x).const_mul (1 / 16 : ℝ)
  have hd_div : HasDerivAt (fun y : ℝ => Real.pi / y) (-Real.pi / x ^ 2) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul Real.pi
  have hd_sin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi / y))
      (Real.cos (Real.pi / x) * (-Real.pi / x ^ 2)) x :=
    (Real.hasDerivAt_sin (Real.pi / x)).comp x hd_div
  have hd_sin2 : HasDerivAt (fun y : ℝ => (Real.sin (Real.pi / y)) ^ 2)
      (2 * Real.sin (Real.pi / x) ^ (2 - 1) * (Real.cos (Real.pi / x) * (-Real.pi / x ^ 2))) x :=
    hd_sin.pow 2
  have hd_prod := hd_pow.mul hd_sin2
  have hd_all : HasDerivAt (fun y : ℝ => y + (1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2)
      (1 + (1 / 16 * (4 * x ^ 3) * Real.sin (Real.pi / x) ^ 2 +
        1 / 16 * x ^ 4 * (2 * Real.sin (Real.pi / x) ^ (2 - 1) *
          (Real.cos (Real.pi / x) * (-Real.pi / x ^ 2))))) x :=
    hd_id.add hd_prod
  have hval : 1 + (1 / 16 * (4 * x ^ 3) * Real.sin (Real.pi / x) ^ 2 +
        1 / 16 * x ^ 4 * (2 * Real.sin (Real.pi / x) ^ (2 - 1) *
          (Real.cos (Real.pi / x) * (-Real.pi / x ^ 2)))) =
      1 + (1 / 4 : ℝ) * x ^ 3 * (Real.sin (Real.pi / x)) ^ 2 -
        (Real.pi / 8 : ℝ) * x ^ 2 * Real.sin (Real.pi / x) * Real.cos (Real.pi / x) := by
    simp only [Nat.reduceSub, pow_one]
    field_simp [hx]
    ring
  rwa [hval] at hd_all

private lemma Tfun_deriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < 1 + (1 / 4 : ℝ) * x ^ 3 * (Real.sin (Real.pi / x)) ^ 2 -
      (Real.pi / 8 : ℝ) * x ^ 2 * Real.sin (Real.pi / x) * Real.cos (Real.pi / x) := by
  have h1 : 0 ≤ (1 / 4 : ℝ) * x ^ 3 * (Real.sin (Real.pi / x)) ^ 2 := by positivity
  have hsin : |Real.sin (Real.pi / x)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos (Real.pi / x)| ≤ 1 := Real.abs_cos_le_one _
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have habs : |(Real.pi / 8 : ℝ) * x ^ 2 * Real.sin (Real.pi / x) * Real.cos (Real.pi / x)| ≤
      Real.pi / 8 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 8),
      abs_of_nonneg (sq_nonneg x)]
    calc (Real.pi / 8) * x ^ 2 * |Real.sin (Real.pi / x)| * |Real.cos (Real.pi / x)|
        ≤ (Real.pi / 8) * 1 * 1 * 1 := by
          have h12 : (Real.pi / 8) * x ^ 2 ≤ (Real.pi / 8) * 1 := by nlinarith
          have h13 : (Real.pi / 8) * x ^ 2 * |Real.sin (Real.pi / x)| ≤
              (Real.pi / 8) * 1 * 1 := by nlinarith [abs_nonneg (Real.sin (Real.pi / x))]
          nlinarith [abs_nonneg (Real.cos (Real.pi / x))]
      _ = Real.pi / 8 := by ring
  have hle := (abs_le.mp habs).2
  linarith

private lemma Tfun_continuous : Continuous Tfun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, fun y hy => ?_⟩
    rw [Real.dist_eq, Tfun_zero, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    have hy2 : |y| < ε / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    by_cases hy0 : y = 0
    · subst hy0; simpa [Tfun] using hε
    · simp only [Tfun, if_neg hy0]
      have hsin : (Real.sin (Real.pi / y)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hy4 : y ^ 4 ≤ |y| := by
        have hsq : |y| ^ 2 ≤ |y| := by nlinarith [abs_nonneg y]
        have h4 : |y| ^ 4 ≤ |y| := by nlinarith [abs_nonneg y, sq_nonneg |y|]
        have heq4 : y ^ 4 = |y| ^ 4 := by
          calc y ^ 4 = (y ^ 2) ^ 2 := by ring
            _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |y| ^ 4 := by ring
        linarith
      have htri : |y + (1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2| ≤
          |y| + |(1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2| := abs_add_le _ _
      have hterm : |(1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2| ≤ (1 / 16 : ℝ) * |y| := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (1 / 16 : ℝ) * y ^ 4 * (Real.sin (Real.pi / y)) ^ 2 ≤ (1 / 16 : ℝ) * y ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        linarith
      linarith
  · exact (hasDerivAt_Tfun hx).continuousAt

private lemma Tfun_strictMonoOn : StrictMonoOn Tfun UnitI := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    rw [Tfun_zero]
    exact lt_of_lt_of_le hab (le_Tfun b)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    have hsm : StrictMonoOn Tfun (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      · exact Tfun_continuous.continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans ha_pos hx.1
        have hx1 : x ≤ 1 := le_trans (le_of_lt hx.2) hb.2
        rw [(hasDerivAt_Tfun hx0.ne').deriv]
        exact Tfun_deriv_pos hx0 hx1
    exact hsm (left_mem_Icc.mpr (le_of_lt hab)) (right_mem_Icc.mpr (le_of_lt hab)) hab

private noncomputable def Tmap (x : UnitI) : UnitI :=
  ⟨Tfun x.1,
    ⟨by rw [← Tfun_zero]; exact Tfun_strictMonoOn.monotoneOn ⟨le_refl _, zero_le_one⟩ x.2 x.2.1,
     by rw [← Tfun_one]; exact Tfun_strictMonoOn.monotoneOn x.2 ⟨zero_le_one, le_refl _⟩ x.2.2⟩⟩

private lemma Tmap_strictMono : StrictMono Tmap :=
  fun _ _ h => Tfun_strictMonoOn (Subtype.prop _) (Subtype.prop _) h

private lemma Tmap_bijective : Function.Bijective Tmap := by
  refine ⟨Tmap_strictMono.injective, fun y => ?_⟩
  have hmem : y.1 ∈ Icc (Tfun 0) (Tfun 1) := by
    rw [Tfun_zero, Tfun_one]; exact y.2
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one Tfun_continuous.continuousOn hmem
  exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩

private noncomputable def Tperm : Equiv.Perm UnitI :=
  Equiv.ofBijective Tmap Tmap_bijective

private noncomputable def Thomeo : UnitI ≃ₜ UnitI :=
  Continuous.homeoOfEquivCompactToT2 (f := Tperm)
    (Tfun_continuous.comp continuous_subtype_val |>.subtype_mk _)

private lemma Tperm_zpow_succ (n : ℤ) (x : UnitI) :
    (Tperm ^ (n + 1)) x = Tmap ((Tperm ^ n) x) := by
  rw [show n + 1 = 1 + n by ring, zpow_add, zpow_one]
  rfl

private lemma Tperm_zpow_pred (n : ℤ) (x : UnitI) :
    (Tperm ^ (n - 1)) x = Tperm.symm ((Tperm ^ n) x) := by
  rw [show n - 1 = (-1 : ℤ) + n by ring, zpow_add, zpow_neg_one]
  rfl

private lemma Tperm_zpow_continuous (n : ℤ) : Continuous (fun x : UnitI => (Tperm ^ n) x) := by
  induction n using Int.induction_on with
  | zero =>
    have h : (fun x : UnitI => (Tperm ^ (0 : ℤ)) x) = id := by
      ext x; simp
    rw [h]
    exact continuous_id
  | succ k ih =>
    have h : (fun x : UnitI => (Tperm ^ ((k : ℤ) + 1)) x) = fun x => Thomeo ((Tperm ^ (k : ℤ)) x) := by
      ext x; exact congrArg Subtype.val (Tperm_zpow_succ (k : ℤ) x)
    rw [h]
    exact Thomeo.continuous.comp ih
  | pred k ih =>
    have h : (fun x : UnitI => (Tperm ^ (-(k : ℤ) - 1)) x) =
        fun x => Thomeo.symm ((Tperm ^ (-(k : ℤ))) x) := by
      ext x; exact congrArg Subtype.val (Tperm_zpow_pred (-(k : ℤ)) x)
    rw [h]
    exact Thomeo.symm.continuous.comp ih

private lemma Tfun_gt_of_mem_Ioo {k : ℕ} {x : ℝ}
    (hx1 : 1 / ((k : ℝ) + 2) < x) (hx2 : x < 1 / ((k : ℝ) + 1)) :
    x < Tfun x := by
  have hx0 : 0 < x := lt_trans (by positivity) hx1
  simp only [Tfun, if_neg hx0.ne']
  have hsin_ne : Real.sin (Real.pi / x) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : ((k : ℝ) + 1) * Real.pi < Real.pi / x := by
      rw [lt_div_iff₀ hx0]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hx2
      nlinarith
    have hhi : Real.pi / x < ((k : ℝ) + 2) * Real.pi := by
      rw [div_lt_iff₀ hx0]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mp hx1
      nlinarith
    rw [← hm] at hlo hhi
    have hm1 : ((k : ℝ) + 1) < (m : ℝ) := by nlinarith
    have hm2 : (m : ℝ) < ((k : ℝ) + 2) := by nlinarith
    have hm1' : (k : ℤ) + 1 < m := by exact_mod_cast hm1
    have hm2' : m < (k : ℤ) + 2 := by exact_mod_cast hm2
    omega
  have hpos : 0 < (1 / 16 : ℝ) * x ^ 4 * (Real.sin (Real.pi / x)) ^ 2 := by
    have hs : 0 < (Real.sin (Real.pi / x)) ^ 2 := sq_pos_of_ne_zero hsin_ne
    positivity
  linarith

private lemma Tperm_zpow_mono (n : ℤ) : Monotone (fun x : UnitI => (Tperm ^ n) x) := by
  induction n using Int.induction_on with
  | zero => intro a b h; simpa using h
  | succ k ih =>
    intro a b h
    dsimp only
    rw [Tperm_zpow_succ, Tperm_zpow_succ]
    exact Tmap_strictMono.monotone (ih h)
  | pred k ih =>
    intro a b h
    dsimp only
    rw [Tperm_zpow_pred, Tperm_zpow_pred]
    by_contra hlt
    have hlt' : Tperm.symm ((Tperm ^ (-(k : ℤ))) b) < Tperm.symm ((Tperm ^ (-(k : ℤ))) a) :=
      not_le.mp hlt
    have hstep := Tmap_strictMono hlt'
    have happly : ∀ u : UnitI, Tmap (Tperm.symm u) = u := fun u => Tperm.apply_symm_apply u
    rw [happly, happly] at hstep
    exact not_lt_of_ge (ih h) hstep

private lemma Tperm_zpow_fix {p : UnitI} (hp : Tmap p = p) (n : ℤ) : (Tperm ^ n) p = p := by
  have hp_symm : Tperm.symm p = p := by
    apply Tperm.injective
    rw [Tperm.apply_symm_apply]
    exact hp.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Tperm_zpow_succ, ih, hp]
  | pred k ih =>
    rw [Tperm_zpow_pred, ih, hp_symm]

lemma disproof : ¬ (∀ (G X : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X],
    IsClosed (OMA.S_mo_150061.AccumulationOfOrbits G X)) := by
  intro H
  letI : TopologicalSpace (Multiplicative ℤ) := ⊥
  haveI : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let act : MulAction (Multiplicative ℤ) UnitI := {
    smul := fun g x => (Tperm ^ (Multiplicative.toAdd g)) x
    one_smul := fun x => by change (Tperm ^ (0 : ℤ)) x = x; simp
    mul_smul := fun g h x => by
      change (Tperm ^ (Multiplicative.toAdd g + Multiplicative.toAdd h)) x =
        (Tperm ^ (Multiplicative.toAdd g)) ((Tperm ^ (Multiplicative.toAdd h)) x)
      rw [zpow_add]
      rfl
  }
  letI : MulAction (Multiplicative ℤ) UnitI := act
  haveI : ContinuousSMul (Multiplicative ℤ) UnitI := ⟨by
    rw [continuous_iff_continuousAt]
    rintro ⟨g, x⟩
    have hopen : IsOpen ({g} ×ˢ (univ : Set UnitI)) :=
      (isOpen_discrete {g}).prod isOpen_univ
    have hcont : Continuous (fun p : Multiplicative ℤ × UnitI =>
        (Tperm ^ (Multiplicative.toAdd g)) p.2) :=
      (Tperm_zpow_continuous (Multiplicative.toAdd g)).comp continuous_snd
    refine hcont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds ⟨rfl, mem_univ x⟩] with p hp
    rcases hp with ⟨rfl, _⟩
    rfl⟩
  have hclosed : IsClosed (OMA.S_mo_150061.AccumulationOfOrbits (Multiplicative ℤ) UnitI) :=
    H (Multiplicative ℤ) UnitI
  -- 1. Every 1/(k+1) lies in AccumulationOfOrbits
  have hmem_inv : ∀ k : ℕ,
      (⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩ : UnitI) ∈
        OMA.S_mo_150061.AccumulationOfOrbits (Multiplicative ℤ) UnitI := by
    intro k
    let ak : ℝ := 1 / ((k : ℝ) + 2)
    let bk : ℝ := 1 / ((k : ℝ) + 1)
    have hak_lt_bk : ak < bk := by
      dsimp only [ak, bk]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    let mk : ℝ := (ak + bk) / 2
    have hmk_lo : ak < mk := by dsimp only [mk]; linarith
    have hmk_hi : mk < bk := by dsimp only [mk]; linarith
    have hmk_mem : mk ∈ UnitI := ⟨by linarith [show 0 < ak by dsimp only [ak]; positivity],
      by linarith [show bk ≤ 1 by dsimp only [bk]; exact div_le_one_of_le₀ (by linarith) (by positivity)]⟩
    let base : UnitI := ⟨mk, hmk_mem⟩
    let s : ℕ → UnitI := fun n => (Tperm ^ (n : ℤ)) base
    have hs_succ : ∀ n : ℕ, s (n + 1) = Tmap (s n) := by
      intro n
      dsimp only [s]
      rw [Nat.cast_add, Nat.cast_one]
      exact Tperm_zpow_succ (n : ℤ) base
    have hs_in : ∀ n : ℕ, ak < (s n).1 ∧ (s n).1 < bk := by
      intro n
      induction n with
      | zero => simpa [s, base] using ⟨hmk_lo, hmk_hi⟩
      | succ m ih =>
        rw [hs_succ m]
        have hgt : (s m).1 < Tfun (s m).1 := Tfun_gt_of_mem_Ioo ih.1 ih.2
        have hlt : Tfun (s m).1 < bk := by
          dsimp only [bk]
          rw [← Tfun_inv_nat k]
          exact Tfun_strictMonoOn (s m).2 ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ ih.2
        exact ⟨lt_trans ih.1 hgt, hlt⟩
    have hs_strict : StrictMono s := by
      apply strictMono_nat_of_lt_succ
      intro n
      rw [hs_succ n]
      exact Tfun_gt_of_mem_Ioo (hs_in n).1 (hs_in n).2
    have hbdd : BddAbove (range (fun n => (s n).1)) :=
      ⟨bk, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hs_in n).2⟩
    have htend_val : Tendsto (fun n => (s n).1) atTop (𝓝 (⨆ n, (s n).1)) :=
      tendsto_atTop_ciSup (fun m n hmn => hs_strict.monotone hmn) hbdd
    set L := ⨆ n, (s n).1
    have hL_ge : mk ≤ L := by
      have : (s 0).1 ≤ L := le_ciSup hbdd 0
      simpa [s, base] using this
    have hL_le : L ≤ bk := ciSup_le fun n => le_of_lt (hs_in n).2
    have hL_fix : Tfun L = L := by
      have ht1 : Tendsto (fun n => Tfun (s n).1) atTop (𝓝 (Tfun L)) :=
        (Tfun_continuous.tendsto L).comp htend_val
      have ht2 : Tendsto (fun n => Tfun (s n).1) atTop (𝓝 L) := by
        have heq : (fun n => Tfun (s n).1) = fun n => (s (n + 1)).1 := by
          ext n; rw [hs_succ n]; rfl
        rw [heq]
        exact htend_val.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique ht1 ht2
    have hL_eq : L = bk := by
      by_contra hne
      have hlt : L < bk := lt_of_le_of_ne hL_le hne
      have hgt := Tfun_gt_of_mem_Ioo (lt_of_lt_of_le hmk_lo hL_ge) hlt
      linarith
    refine ⟨base, s, hs_strict.injective, fun n => ⟨Multiplicative.ofAdd (n : ℤ), rfl⟩, ?_⟩
    rw [tendsto_subtype_rng]
    simpa [hL_eq, bk] using htend_val
  -- 2. 0 is a limit of 1/(k+1), hence would lie in AccumulationOfOrbits
  have hzero_mem : (⟨0, ⟨le_refl _, zero_le_one⟩⟩ : UnitI) ∈
      OMA.S_mo_150061.AccumulationOfOrbits (Multiplicative ℤ) UnitI := by
    let seq : ℕ → UnitI := fun k =>
      ⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
    have htend : Tendsto seq atTop (𝓝 ⟨0, ⟨le_refl _, zero_le_one⟩⟩) := by
      rw [tendsto_subtype_rng]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hmem_inv)
  -- 3. Contradiction: 0 cannot be in AccumulationOfOrbits
  obtain ⟨base, s, hinj, horb, htend⟩ := hzero_mem
  by_cases hbase0 : base.1 = 0
  · have hfix0 : Tmap base = base := Subtype.ext (by change Tfun base.1 = base.1; rw [hbase0, Tfun_zero])
    obtain ⟨g0, hg0⟩ := horb 0
    obtain ⟨g1, hg1⟩ := horb 1
    have h0 : s 0 = base := by rw [← hg0]; exact Tperm_zpow_fix hfix0 _
    have h1 : s 1 = base := by rw [← hg1]; exact Tperm_zpow_fix hfix0 _
    have := hinj (h0.trans h1.symm)
    omega
  · have hbase_pos : 0 < base.1 := lt_of_le_of_ne base.2.1 (Ne.symm hbase0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hbase_pos
    let p : UnitI := ⟨1 / ((k : ℝ) + 1),
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
    have hfixp : Tmap p = p := Subtype.ext (Tfun_inv_nat k)
    have hs_ge : ∀ n : ℕ, p.1 ≤ (s n).1 := by
      intro n
      obtain ⟨g, hg⟩ := horb n
      rw [← hg]
      have hmono : (Tperm ^ (Multiplicative.toAdd g)) p ≤ (Tperm ^ (Multiplicative.toAdd g)) base :=
        Tperm_zpow_mono (Multiplicative.toAdd g) (show p ≤ base from le_of_lt hk)
      rw [Tperm_zpow_fix hfixp] at hmono
      exact hmono
    have htend_val : Tendsto (fun n => (s n).1) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_subtype_rng.mp htend)
    have hp_le0 : p.1 ≤ 0 := ge_of_tendsto' htend_val hs_ge
    have hp_pos : (0 : ℝ) < p.1 := by dsimp only [p]; positivity
    linarith

end MO150061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150061.main) := MO150061.disproof
