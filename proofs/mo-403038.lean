import OMAStatements.S_mo_403038
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace OMA.S_mo_403038.Proof

open Polynomial

private noncomputable def ca : ℝ := -1 / 6250
private noncomputable def cb : ℝ := 11 / 500
private noncomputable def cc : ℝ := 5533 / 100000
private noncomputable def cd : ℝ := -21449 / 100000
private noncomputable def ce : ℝ := -20307 / 20000
private noncomputable def cf : ℝ := -63641 / 50000
private noncomputable def cg : ℝ := 489 / 100000

private noncomputable def P : Polynomial ℝ :=
  X ^ 2 + (X ^ 2 + 1) *
    (C ca * X ^ 8 + C cb * X ^ 6 + C cc * X ^ 5 + C cd * X ^ 4 +
      C ce * X ^ 3 + C cf * X ^ 2 + C cg)

private lemma eval_P (x : ℝ) : P.eval x = family ca cb cc cd ce cf cg x := by
  simp [P, family]

private lemma P_natDegree_le : P.natDegree ≤ 10 := by
  unfold P
  compute_degree!

private lemma P_ne_zero : P ≠ 0 := by
  intro h0
  have h1 : P.eval (-11) = 0 := by rw [h0]; simp
  rw [eval_P] at h1
  norm_num [family, ca, cb, cc, cd, ce, cf, cg] at h1

private noncomputable def pts (i : Fin 11) : ℝ :=
  match i.1 with
  | 0 => -11
  | 1 => -579 / 100
  | 2 => -187 / 100
  | 3 => -8 / 5
  | 4 => -111 / 100
  | 5 => -19 / 25
  | 6 => -11 / 25
  | 7 => -1 / 20
  | 8 => 52 / 25
  | 9 => 41 / 5
  | _ => 14

private lemma pts_strictMono : StrictMono pts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
  all_goals norm_num [pts]

private lemma exists_root_of_sign_change {u v : ℝ} (huv : u < v)
    (hsign : (P.eval u < 0 ∧ 0 < P.eval v) ∨ (0 < P.eval u ∧ P.eval v < 0)) :
    ∃ r, u < r ∧ r < v ∧ P.eval r = 0 := by
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc u v) := P.continuous.continuousOn
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (P.eval u) (P.eval v) := ⟨hu.le, hv.le⟩
    obtain ⟨r, ⟨hru, hrv⟩, hr0⟩ := intermediate_value_Icc huv.le hcont hmem
    have hru' : u < r := lt_of_le_of_ne hru (by rintro rfl; linarith)
    have hrv' : r < v := lt_of_le_of_ne hrv (by rintro rfl; linarith)
    exact ⟨r, hru', hrv', hr0⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (P.eval v) (P.eval u) := ⟨hv.le, hu.le⟩
    obtain ⟨r, ⟨hru, hrv⟩, hr0⟩ := intermediate_value_Icc' huv.le hcont hmem
    have hru' : u < r := lt_of_le_of_ne hru (by rintro rfl; linarith)
    have hrv' : r < v := lt_of_le_of_ne hrv (by rintro rfl; linarith)
    exact ⟨r, hru', hrv', hr0⟩

private lemma exists_root_between (j : Fin 10) :
    ∃ r, pts j.castSucc < r ∧ r < pts j.succ ∧ P.eval r = 0 := by
  have hlt : pts j.castSucc < pts j.succ := pts_strictMono (by simp [Fin.lt_def])
  apply exists_root_of_sign_change hlt
  fin_cases j
  · left; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · right; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · left; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · right; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · left; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · right; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · left; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · right; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · left; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]
  · right; simp only [eval_P]; constructor <;> norm_num [pts, family, ca, cb, cc, cd, ce, cf, cg]

private lemma main_proof : ∃ a b c d e f g : ℝ, a < 0 ∧ 0 < g ∧
    ∃ r : Fin 10 → ℝ, Function.Injective r ∧
      ∀ x : ℝ, family a b c d e f g x = 0 ↔ ∃ j, r j = x := by
  choose r hr_lo hr_hi hr_zero using exists_root_between
  have hr_mono : StrictMono r := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_def]
      exact Nat.succ_le_of_lt hij
    exact lt_trans (hr_hi i) (lt_of_le_of_lt (pts_strictMono.monotone hle) (hr_lo j))
  have hr_inj : Function.Injective r := hr_mono.injective
  refine ⟨ca, cb, cc, cd, ce, cf, cg, by norm_num [ca], by norm_num [cg], r, hr_inj, ?_⟩
  have hsub : Finset.univ.image r ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P_ne_zero]
    exact hr_zero j
  have hcard_le : P.roots.toFinset.card ≤ (Finset.univ.image r).card := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
    calc P.roots.toFinset.card
        ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 10 := P_natDegree_le
  have heq_set : Finset.univ.image r = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  intro x
  rw [← eval_P]
  change P.IsRoot x ↔ ∃ j, r j = x
  rw [← Polynomial.mem_roots P_ne_zero, ← Multiset.mem_toFinset, ← heq_set, Finset.mem_image]
  simp

end OMA.S_mo_403038.Proof

theorem OMA.solution : type_of% @OMA.S_mo_403038.main :=
  OMA.S_mo_403038.Proof.main_proof
