import OMAStatements.S_mo_344759

open OMA.S_mo_344759

namespace OMA.S_mo_344759.Proof

private noncomputable def affineToLin {n : ℕ} (f : Point n →ᵃ[ℝ] ℝ) : Homogeneous n →ₗ[ℝ] ℝ where
  toFun p := p.1 * f 0 + f.linear p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply]
    ring

private lemma affineToLin_one {n : ℕ} (f : Point n →ᵃ[ℝ] ℝ) (x : Point n) :
    affineToLin f (1, x) = f x := by
  dsimp only [affineToLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hx : f x = f.linear x + f 0 := by
    have h := f.map_vadd (0 : Point n) x
    simpa [vadd_eq_add] using h
  linarith

private noncomputable def linToAffine {n : ℕ} (L : Homogeneous n →ₗ[ℝ] ℝ) : Point n →ᵃ[ℝ] ℝ where
  toFun x := L (1, x)
  linear := L.comp (LinearMap.inr ℝ ℝ (Point n))
  map_vadd' x v := by
    have hsplit : ((1 : ℝ), v + x) = (0, v) + (1, x) := by
      ext <;> simp
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, vadd_eq_add]
    rw [hsplit, map_add]

private lemma coordinateSum_marked {ι : Type*} {n : ℕ} (i : ι) (x : Point n) :
    coordinateSum ι n (marked i x) = (1, x) := by
  simp [coordinateSum, marked]

private lemma main_iff {ι : Type*} {n : ℕ} (A : ι → Set (Point n)) :
    (∀ f : ι → Point n →ᵃ[ℝ] ℝ,
      (∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x) →
      ∃ g : Point n →ᵃ[ℝ] ℝ, ∀ i x, x ∈ A i → g x = f i x) ↔
    pointSpan A ⊓ LinearMap.ker (coordinateSum ι n) ≤ overlapSpan A := by
  constructor
  · intro hext w hw
    by_contra hnot
    let Q := Copies ι n ⧸ overlapSpan A
    let mk : Copies ι n →ₗ[ℝ] Q := (overlapSpan A).mkQ
    let q : Q := mk w
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hnot ((Submodule.Quotient.mk_eq_zero (overlapSpan A)).mp h0)
    obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ ({q} : Set Q))
    let proj : Q →ₗ[ℝ] Submodule.span ℝ ({q} : Set Q) :=
      Submodule.projectionOnto (Submodule.span ℝ ({q} : Set Q)) T hcompl
    let coord : Submodule.span ℝ ({q} : Set Q) →ₗ[ℝ] ℝ :=
      (LinearEquiv.toSpanNonzeroSingleton ℝ Q q hq_ne).symm.toLinearMap
    let Φ : Copies ι n →ₗ[ℝ] ℝ := coord.comp (proj.comp mk)
    have hΦ_w : Φ w = 1 := by
      have hq_mem : q ∈ Submodule.span ℝ ({q} : Set Q) :=
        Submodule.subset_span (Set.mem_singleton q)
      have hproj_q : proj q = ⟨q, hq_mem⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨q, hq_mem⟩
      have hcoord_q : coord ⟨q, hq_mem⟩ = 1 := by
        have h1 : LinearEquiv.toSpanNonzeroSingleton ℝ Q q hq_ne (1 : ℝ) = ⟨q, hq_mem⟩ := by
          ext; simp [LinearEquiv.toSpanNonzeroSingleton]
        dsimp only [coord]
        rw [← h1]
        exact (LinearEquiv.toSpanNonzeroSingleton ℝ Q q hq_ne).symm_apply_apply 1
      change coord (proj q) = 1
      rw [hproj_q, hcoord_q]
    have hΦ_ov : ∀ u ∈ overlapSpan A, Φ u = 0 := by
      intro u hu
      have hmk0 : mk u = 0 := (Submodule.Quotient.mk_eq_zero (overlapSpan A)).mpr hu
      change coord (proj (mk u)) = 0
      rw [hmk0, map_zero, map_zero]
    let f : ι → Point n →ᵃ[ℝ] ℝ := fun i =>
      linToAffine (Φ.comp (Finsupp.lsingle i))
    have hcompat : ∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x := by
      intro i j x hxi hxj
      have hdiff_mem : marked i x - marked j x ∈ overlapSpan A :=
        Submodule.subset_span ⟨i, j, x, hxi, hxj, rfl⟩
      have h0 := hΦ_ov _ hdiff_mem
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    obtain ⟨g, hg⟩ := hext f hcompat
    let Ψ : Homogeneous n →ₗ[ℝ] ℝ := affineToLin g
    have hagree : ∀ u ∈ pointSpan A, Φ u = Ψ (coordinateSum ι n u) := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, x, hxi, rfl⟩
        rw [coordinateSum_marked, affineToLin_one, hg i x hxi]
        rfl
      · simp
      · intro x y _ _ hx hy
        rw [map_add, map_add, map_add, hx, hy]
      · intro c x _ hx
        rw [map_smul, map_smul, map_smul, hx]
    have h0 := hagree w hw.1
    rw [LinearMap.mem_ker.mp hw.2, map_zero, hΦ_w] at h0
    norm_num at h0
  · intro hle f hcompat
    let Φ : Copies ι n →ₗ[ℝ] ℝ := Finsupp.lsum ℝ (fun i => affineToLin (f i))
    have hΦ_marked : ∀ i x, Φ (marked i x) = f i x := by
      intro i x
      simp only [Φ, marked, Finsupp.lsum_single, affineToLin_one]
    have hΦ_ov : overlapSpan A ≤ LinearMap.ker Φ := by
      rw [overlapSpan, Submodule.span_le]
      rintro _ ⟨i, j, x, hxi, hxj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ_marked, hΦ_marked, hcompat i j x hxi hxj,
        sub_self]
    have hker : pointSpan A ⊓ LinearMap.ker (coordinateSum ι n) ≤ LinearMap.ker Φ :=
      hle.trans hΦ_ov
    let S : Submodule ℝ (Homogeneous n) := (pointSpan A).map (coordinateSum ι n)
    have hwell : ∀ (u₁ u₂ : Copies ι n), u₁ ∈ pointSpan A → u₂ ∈ pointSpan A →
        coordinateSum ι n u₁ = coordinateSum ι n u₂ → Φ u₁ = Φ u₂ := by
      intro u₁ u₂ hu₁ hu₂ heq
      have hdiff : u₁ - u₂ ∈ pointSpan A ⊓ LinearMap.ker (coordinateSum ι n) :=
        ⟨(pointSpan A).sub_mem hu₁ hu₂,
          by show coordinateSum ι n (u₁ - u₂) = 0; rw [map_sub, heq, sub_self]⟩
      have h0 : Φ (u₁ - u₂) = 0 := LinearMap.mem_ker.mp (hker hdiff)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hex_pre : ∀ y : S, ∃ u ∈ pointSpan A, coordinateSum ι n u = y.1 := fun y =>
      Submodule.mem_map.mp y.2
    let Ψ₀ : S →ₗ[ℝ] ℝ :=
      { toFun := fun y => Φ (Classical.choose (hex_pre y))
        map_add' := fun y₁ y₂ => by
          have h1 := Classical.choose_spec (hex_pre y₁)
          have h2 := Classical.choose_spec (hex_pre y₂)
          have h12 := Classical.choose_spec (hex_pre (y₁ + y₂))
          rw [← map_add]
          exact hwell _ _ h12.1 ((pointSpan A).add_mem h1.1 h2.1)
            (by rw [h12.2, map_add, h1.2, h2.2]; rfl)
        map_smul' := fun c y => by
          have hy := Classical.choose_spec (hex_pre y)
          have hcy := Classical.choose_spec (hex_pre (c • y))
          simp only [RingHom.id_apply, ← map_smul]
          exact hwell _ _ hcy.1 ((pointSpan A).smul_mem c hy.1)
            (by rw [hcy.2, map_smul, hy.2]; rfl) }
    have hΨ₀_apply : ∀ (u : Copies ι n) (hu : u ∈ pointSpan A),
        Ψ₀ ⟨coordinateSum ι n u, Submodule.mem_map_of_mem hu⟩ = Φ u := by
      intro u hu
      have hspec := Classical.choose_spec (hex_pre ⟨coordinateSum ι n u, Submodule.mem_map_of_mem hu⟩)
      exact hwell _ _ hspec.1 hu hspec.2
    obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
    let Ψ : Homogeneous n →ₗ[ℝ] ℝ := Ψ₀.comp (Submodule.projectionOnto S T hcompl)
    refine ⟨linToAffine Ψ, fun i x hxi => ?_⟩
    have hm_mem : marked i x ∈ pointSpan A := Submodule.subset_span ⟨i, x, hxi, rfl⟩
    have hproj : Submodule.projectionOnto S T hcompl (1, x) =
        ⟨coordinateSum ι n (marked i x), Submodule.mem_map_of_mem hm_mem⟩ := by
      have h1 : ((1 : ℝ), x) = (⟨coordinateSum ι n (marked i x), Submodule.mem_map_of_mem hm_mem⟩ : S).1 :=
        (coordinateSum_marked i x).symm
      rw [h1]
      exact Submodule.projectionOnto_apply_left hcompl _
    change Ψ (1, x) = f i x
    dsimp only [Ψ, LinearMap.comp_apply]
    rw [hproj, hΨ₀_apply (marked i x) hm_mem, hΦ_marked]

end OMA.S_mo_344759.Proof

theorem OMA.solution : type_of% @OMA.S_mo_344759.main := by
  intro ι n A _
  exact OMA.S_mo_344759.Proof.main_iff A
