import OMAStatements.S_mo_426045

open Metric Set

namespace OMA.S_mo_426045.Proof

private lemma part1 {X : Type} [MetricSpace X] (K : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    (x : X) :
    infDist x K < s + ε ↔ ∃ f : X → ℝ,
      LipschitzWith 1 f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ K, f y = 0) ∧ UniformError K ε f ∧ f x ≤ s := by
  constructor
  · intro hx
    let δ : ℝ := max 0 (infDist x K - s)
    have hδ_nn : 0 ≤ δ := le_max_left _ _
    have hδ_lt : δ < ε := max_lt hε (by linarith)
    let f : X → ℝ := fun y => max 0 (infDist y K - δ)
    refine ⟨f, ?_, fun y => le_max_left _ _, ?_, ⟨δ, hδ_lt, ?_⟩, ?_⟩
    · refine LipschitzWith.of_dist_le_mul (fun y z => ?_)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
      have h1 : |max 0 (infDist y K - δ) - max 0 (infDist z K - δ)| ≤
          |(infDist y K - δ) - (infDist z K - δ)| := by
        rw [abs_le]
        have hle1 : max 0 (infDist y K - δ) - max 0 (infDist z K - δ) ≤
            |(infDist y K - δ) - (infDist z K - δ)| := by
          rcases le_total 0 (infDist y K - δ) with hy | hy <;>
            rcases le_total 0 (infDist z K - δ) with hz | hz
          · rw [max_eq_right hy, max_eq_right hz]; exact le_abs_self _
          · rw [max_eq_right hy, max_eq_left hz]
            have := le_abs_self ((infDist y K - δ) - (infDist z K - δ))
            linarith
          · rw [max_eq_left hy, max_eq_right hz]
            have := abs_nonneg ((infDist y K - δ) - (infDist z K - δ))
            linarith
          · rw [max_eq_left hy, max_eq_left hz]
            have := abs_nonneg ((infDist y K - δ) - (infDist z K - δ))
            linarith
        have hle2 : max 0 (infDist z K - δ) - max 0 (infDist y K - δ) ≤
            |(infDist y K - δ) - (infDist z K - δ)| := by
          rcases le_total 0 (infDist y K - δ) with hy | hy <;>
            rcases le_total 0 (infDist z K - δ) with hz | hz
          · rw [max_eq_right hy, max_eq_right hz]
            have := neg_le_abs ((infDist y K - δ) - (infDist z K - δ))
            linarith
          · rw [max_eq_right hy, max_eq_left hz]
            have := abs_nonneg ((infDist y K - δ) - (infDist z K - δ))
            linarith
          · rw [max_eq_left hy, max_eq_right hz]
            have := neg_le_abs ((infDist y K - δ) - (infDist z K - δ))
            linarith
          · rw [max_eq_left hy, max_eq_left hz]
            have := abs_nonneg ((infDist y K - δ) - (infDist z K - δ))
            linarith
        exact ⟨by linarith, hle1⟩
      have h2 : |(infDist y K - δ) - (infDist z K - δ)| = |infDist y K - infDist z K| := by
        ring_nf
      have h3 : |infDist y K - infDist z K| ≤ dist y z := by
        rw [abs_le]
        have ha := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := K)
        have hb := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := K)
        rw [dist_comm z y] at hb
        constructor <;> linarith
      linarith
    · intro y hy
      dsimp only [f]
      rw [Metric.infDist_zero_of_mem hy]
      exact max_eq_left (by linarith)
    · intro y
      dsimp only [f]
      have hy_nn : 0 ≤ infDist y K := Metric.infDist_nonneg
      rw [abs_le]
      constructor
      · have : infDist y K - δ ≤ max 0 (infDist y K - δ) := le_max_right _ _
        linarith
      · have : max 0 (infDist y K - δ) ≤ infDist y K := max_le hy_nn (by linarith)
        linarith
    · dsimp only [f, δ]
      exact max_le hs (by linarith [le_max_right (0 : ℝ) (infDist x K - s)])
  · rintro ⟨f, _, _, _, ⟨δ, hδ_lt, hδ⟩, hfx⟩
    have h1 := (abs_le.mp (hδ x)).1
    linarith

private lemma part2 {X : Type} [MetricSpace X] (K Y : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    Safe K Y s ε ↔ {x | infDist x K < s + ε} ⊆ Y := by
  constructor
  · intro hsafe x hx
    obtain ⟨f, hlip, hnn, _, herr, hfx⟩ := (part1 K hs hε x).mp hx
    exact hsafe f hlip.continuous.lowerSemicontinuous hnn herr ⟨x, hfx⟩ hfx
  · intro hsub f _ _ herr _ x hfx
    change f x ≤ s at hfx
    rcases herr with ⟨δ, hδ_lt, hδ⟩
    have h1 := (abs_le.mp (hδ x)).1
    exact hsub (show infDist x K < s + ε by linarith)

private lemma main_proof : ∀ (X : Type) [MetricSpace X] (K : Set X) (s ε : ℝ), 0 ≤ s → 0 < ε →
    (∀ x : X, infDist x K < s + ε ↔ ∃ f : X → ℝ,
      LipschitzWith 1 f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ K, f y = 0) ∧ UniformError K ε f ∧ f x ≤ s) ∧
    (∀ Y : Set X, Safe K Y s ε ↔ {x | infDist x K < s + ε} ⊆ Y) ∧
    (∀ Y : Set X, let r := sSup ((fun y => infDist y K) '' Y)
      0 < r → (Safe K Y (r / 2) (r / 2) ↔ {x | infDist x K < r} ⊆ Y)) := by
  intro X _ K s ε hs hε
  refine ⟨part1 K hs hε, fun Y => part2 K Y hs hε, fun Y hr => ?_⟩
  have h := part2 K Y (by linarith : 0 ≤ sSup ((fun y => infDist y K) '' Y) / 2)
    (by linarith : 0 < sSup ((fun y => infDist y K) '' Y) / 2)
  simpa [add_halves] using h

end OMA.S_mo_426045.Proof

theorem OMA.solution : type_of% @OMA.S_mo_426045.main :=
  OMA.S_mo_426045.Proof.main_proof
