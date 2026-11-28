import OMAStatements.S_mo_309202

/-!
Disproof of MathOverflow 309202 (`mo-309202`):
Equip `SCNat` (a copy of `ℕ` without the default discrete topology) with the weak
(Stone–Čech) uniformity `⨅ g : SCNat → Icc (0 : ℝ) 1, UniformSpace.comap g inferInstance`.
1. Every bounded function `f : SCNat → ℝ` is an affine rescaling of some `g : SCNat → Icc 0 1`,
   hence uniformly continuous.
2. The induced topology on `SCNat` is discrete (via indicator functions `SCNat → Icc 0 1`), so
   `fun n : SCNat => (n.val : ℝ)` is continuous.
3. By pigeonhole on `[0, 1]^S` for any finite set `S` of maps `SCNat → Icc 0 1`, any entourage
   contains a pair `(a, b)` with `a ≠ b`, so `fun n : SCNat => (n.val : ℝ)` is not
   uniformly continuous.
-/

namespace MO309202
open Set Filter Topology

private structure SCNat where
  val : ℕ
deriving DecidableEq

private instance : Infinite SCNat :=
  Infinite.of_injective SCNat.mk (fun _ _ h => congrArg SCNat.val h)

private abbrev UnitI := Set.Icc (0 : ℝ) 1

private noncomputable def scUnif : UniformSpace SCNat :=
  ⨅ g : SCNat → UnitI, UniformSpace.comap g inferInstance

private lemma uc_of_mem_iInf (g : SCNat → UnitI) :
    @UniformContinuous SCNat UnitI scUnif inferInstance g :=
  uniformContinuous_iff.mpr (iInf_le (fun h : SCNat → UnitI => UniformSpace.comap h inferInstance) g)

private lemma bounded_uc (f : SCNat → ℝ) (hbd : ∃ C : ℝ, ∀ n, |f n| ≤ C) :
    @UniformContinuous SCNat ℝ scUnif inferInstance f := by
  letI : UniformSpace SCNat := scUnif
  obtain ⟨C, hC⟩ := hbd
  let D : ℝ := max C 0 + 1
  have hD : 0 < D := by dsimp only [D]; linarith [le_max_right C 0]
  have hCD : C ≤ D := by dsimp only [D]; linarith [le_max_left C 0]
  let g : SCNat → UnitI := fun n =>
    ⟨(f n + D) / (2 * D), by
      have h1 : |f n| ≤ D := (hC n).trans hCD
      have h2 := abs_le.mp h1
      constructor <;> [exact div_nonneg (by linarith) (by linarith);
        exact (div_le_one (by linarith)).mpr (by linarith)]⟩
  have hg : UniformContinuous g := uc_of_mem_iInf g
  have hval : UniformContinuous (fun x : UnitI => 2 * D * (x.1 : ℝ) - D) := by
    have hmul : UniformContinuous (fun y : ℝ => 2 * D * y) :=
      uniformContinuous_const_smul (2 * D)
    have hsub : UniformContinuous (fun y : ℝ => y - D) :=
      uniformContinuous_id.sub uniformContinuous_const
    exact (hsub.comp hmul).comp uniformContinuous_subtype_val
  have hcomp : UniformContinuous (fun n => 2 * D * (g n).1 - D) := hval.comp hg
  have heq : (fun n => 2 * D * (g n).1 - D) = f := by
    funext n
    dsimp only [g]
    have h2D : (2 * D : ℝ) ≠ 0 := by linarith
    field_simp [h2D]
    ring
  rwa [heq] at hcomp

private lemma discrete_sc : @DiscreteTopology SCNat scUnif.toTopologicalSpace := by
  letI : UniformSpace SCNat := scUnif
  rw [discreteTopology_iff_isOpen_singleton]
  intro k
  let g : SCNat → UnitI := fun n => if n = k then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  have hcont : Continuous g := (uc_of_mem_iInf g).continuous
  have hopen : IsOpen {x : UnitI | (1 / 2 : ℝ) < x.1} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hpre : g ⁻¹' {x : UnitI | (1 / 2 : ℝ) < x.1} = {k} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff, g]
    split_ifs with h
    · simp only [h, iff_true]; norm_num
    · simp only [h, iff_false]; norm_num
  rw [← hpre]
  exact hcont.isOpen_preimage _ hopen

lemma disproof : ¬ (∀ (X : Type) [UniformSpace X],
    (∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → UniformContinuous f) →
    ∀ f : X → ℝ, Continuous f → UniformContinuous f) := by
  intro H
  letI : UniformSpace SCNat := scUnif
  have hbdd : ∀ f : SCNat → ℝ, Continuous f → (∃ C : ℝ, ∀ n, |f n| ≤ C) → UniformContinuous f :=
    fun f _ hbd => bounded_uc f hbd
  haveI : DiscreteTopology SCNat := discrete_sc
  have hcont_nat : Continuous (fun n : SCNat => (n.val : ℝ)) := continuous_of_discreteTopology
  have huc_nat : UniformContinuous (fun n : SCNat => (n.val : ℝ)) :=
    H SCNat hbdd (fun n => (n.val : ℝ)) hcont_nat
  have hmem1 : {p : ℝ × ℝ | dist p.1 p.2 < 1} ∈ uniformity ℝ :=
    Metric.dist_mem_uniformity one_pos
  have hpre : {p : SCNat × SCNat | dist (p.1.val : ℝ) (p.2.val : ℝ) < 1} ∈ uniformity SCNat :=
    huc_nat hmem1
  have hunif_eq : uniformity SCNat = ⨅ g : SCNat → UnitI,
      Filter.comap (Prod.map g g) (uniformity UnitI) := by
    exact @iInf_uniformity SCNat (SCNat → UnitI) (fun g => UniformSpace.comap g inferInstance)
  rw [hunif_eq, Filter.mem_iInf] at hpre
  obtain ⟨S, hSfin, V, hV, hsub⟩ := hpre
  let Sfin : Finset (SCNat → UnitI) := hSfin.toFinset
  have hex_eps : ∀ g : S, ∃ ε : ℝ, 0 < ε ∧
      {p : SCNat × SCNat | dist (g.1 p.1).1 (g.1 p.2).1 < ε} ⊆ V g := by
    intro g
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp (hV g)
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.mp hU
    exact ⟨ε, hε, fun p hp => hUV (hUε (by exact hp))⟩
  let eps : S → ℝ := fun g => (hex_eps g).choose
  have heps_pos : ∀ g : S, 0 < eps g := fun g => (hex_eps g).choose_spec.1
  have heps_sub : ∀ g : S,
      {p : SCNat × SCNat | dist (g.1 p.1).1 (g.1 p.2).1 < eps g} ⊆ V g :=
    fun g => (hex_eps g).choose_spec.2
  let epsFin : Sfin → ℝ := fun g => eps ⟨g.1, hSfin.mem_toFinset.mp g.2⟩
  let ε : ℝ := (Sfin.attach.image epsFin).fold min 1 id
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have hfold : ∀ (T : Finset ℝ), (∀ x ∈ T, 0 < x) → 0 < T.fold min 1 id := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s _ ih =>
        intro hpos
        rw [Finset.fold_insert_idem]
        exact lt_min (hpos a (Finset.mem_insert_self a s))
          (ih fun x hx => hpos x (Finset.mem_insert_of_mem hx))
    apply hfold
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact heps_pos _
  have hε_le : ∀ g : S, ε ≤ eps g := by
    intro g
    dsimp only [ε]
    let gf : Sfin := ⟨g.1, hSfin.mem_toFinset.mpr g.2⟩
    have hmem : eps g ∈ Sfin.attach.image epsFin :=
      Finset.mem_image.mpr ⟨gf, Finset.mem_attach Sfin gf, rfl⟩
    have hfold : ∀ (T : Finset ℝ) (y : ℝ), y ∈ T → T.fold min 1 id ≤ y := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ h; simp at h
      | insert a s _ ih =>
        intro y hy
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih y hys)
    exact hfold _ _ hmem
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hM_pos : 0 < (M : ℝ) := by
    have : 0 < 2 / ε := div_pos two_pos hε_pos
    linarith
  let bucket : SCNat → (Sfin → Fin (M + 1)) := fun n g =>
    ⟨min M ⌊(M : ℝ) * (g.1 n).1⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite bucket
  have hpair : (a, b) ∈ ⋂ g : S, V g := by
    rw [Set.mem_iInter]
    intro g
    let gf : Sfin := ⟨g.1, hSfin.mem_toFinset.mpr g.2⟩
    apply heps_sub g
    change dist (g.1 a).1 (g.1 b).1 < eps g
    rw [Real.dist_eq]
    have hb_eq : (bucket a gf).val = (bucket b gf).val := congrArg (fun f => (f gf).val) heq
    dsimp only [bucket, gf] at hb_eq
    have ha0 : 0 ≤ (M : ℝ) * (g.1 a).1 := mul_nonneg hM_pos.le (g.1 a).2.1
    have ha1 : (M : ℝ) * (g.1 a).1 ≤ (M : ℝ) := mul_le_of_le_one_right hM_pos.le (g.1 a).2.2
    have hb0 : 0 ≤ (M : ℝ) * (g.1 b).1 := mul_nonneg hM_pos.le (g.1 b).2.1
    have hb1 : (M : ℝ) * (g.1 b).1 ≤ (M : ℝ) := mul_le_of_le_one_right hM_pos.le (g.1 b).2.2
    have hfa_le : ⌊(M : ℝ) * (g.1 a).1⌋₊ ≤ M := Nat.floor_le_of_le ha1
    have hfb_le : ⌊(M : ℝ) * (g.1 b).1⌋₊ ≤ M := Nat.floor_le_of_le hb1
    rw [Nat.min_eq_right hfa_le, Nat.min_eq_right hfb_le] at hb_eq
    have hfa1 : (⌊(M : ℝ) * (g.1 a).1⌋₊ : ℝ) ≤ (M : ℝ) * (g.1 a).1 := Nat.floor_le ha0
    have hfa2 : (M : ℝ) * (g.1 a).1 < (⌊(M : ℝ) * (g.1 a).1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfb1 : (⌊(M : ℝ) * (g.1 b).1⌋₊ : ℝ) ≤ (M : ℝ) * (g.1 b).1 := Nat.floor_le hb0
    have hfb2 : (M : ℝ) * (g.1 b).1 < (⌊(M : ℝ) * (g.1 b).1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |(M : ℝ) * ((g.1 a).1 - (g.1 b).1)| ≤ 1 := by
      rw [mul_sub, abs_le]
      have hcast : (⌊(M : ℝ) * (g.1 a).1⌋₊ : ℝ) = (⌊(M : ℝ) * (g.1 b).1⌋₊ : ℝ) := by exact_mod_cast hb_eq
      constructor <;> linarith
    have habs : |(g.1 a).1 - (g.1 b).1| ≤ 1 / (M : ℝ) := by
      rw [abs_mul, abs_of_pos hM_pos] at hdiff
      exact (le_div_iff₀ hM_pos).mpr (by linarith)
    have h1M : 1 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hε_pos).mp hM
      linarith
    exact lt_of_le_of_lt habs (lt_of_lt_of_le h1M (hε_le g))
  have hdist : dist (a.val : ℝ) (b.val : ℝ) < 1 := by
    change (a, b) ∈ {p : SCNat × SCNat | dist (p.1.val : ℝ) (p.2.val : ℝ) < 1}
    rw [hsub]
    exact hpair
  rw [Real.dist_eq] at hdist
  have hval_ne : a.val ≠ b.val := fun h => hab (by cases a; cases b; simpa using h)
  have hdiff1 : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  linarith

end MO309202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309202.main) := MO309202.disproof
