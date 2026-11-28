import OMAStatements.S_mo_193467

open Matrix Finset

namespace OMA.S_mo_193467.Proof

private lemma part1 (n : ℕ) (a b c : Vec n) (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i) (hc_pos : ∀ i, 0 < c i)
    (hs : strongBounds a b c) :
    ((∀ i j, a i = a j) ∨ (∀ i j, b i = b j)) ∧ c = aligned a b ∧ realizes a b c := by
  have hsum_eq : ∑ i : Fin n, a i * b i.rev = ∑ i : Fin n, a i * b i := by
    have h1 := hs.2.1
    have h2 := hs.2.2
    unfold opposite at h1
    unfold aligned at h2
    linarith
  have hdiff_sum : ∑ i : Fin n, (a i - a i.rev) * (b i - b i.rev) = 0 := by
    have hrev_a : ∑ i : Fin n, a i.rev * b i.rev = ∑ i : Fin n, a i * b i :=
      Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    have hrev_ab : ∑ i : Fin n, a i.rev * b i = ∑ i : Fin n, a i * b i.rev :=
      Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp)
    have hexp : ∑ i : Fin n, (a i - a i.rev) * (b i - b i.rev) =
        (∑ i : Fin n, a i * b i) - (∑ i : Fin n, a i * b i.rev) -
        (∑ i : Fin n, a i.rev * b i) + (∑ i : Fin n, a i.rev * b i.rev) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hexp, hrev_a, hrev_ab, hsum_eq]
    ring
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (a i - a i.rev) * (b i - b i.rev) := by
    intro i _
    rcases le_total i i.rev with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (ha hle)) (sub_nonneg.mpr (hb hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hle)) (sub_nonpos.mpr (hb hle))
  have hconst : (∀ i j, a i = a j) ∨ (∀ i j, b i = b j) := by
    cases n with
    | zero =>
      left; intro i; exact i.elim0
    | succ m =>
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_sum 0 (Finset.mem_univ 0)
      have hrev0 : (0 : Fin (m + 1)).rev = Fin.last m := by
        ext; simp [Fin.rev]
      rw [hrev0] at h0
      rcases mul_eq_zero.mp h0 with ha0 | hb0
      · left
        have heq : a 0 = a (Fin.last m) := sub_eq_zero.mp ha0
        have hall : ∀ i : Fin (m + 1), a i = a 0 := fun i =>
          le_antisymm (ha (Fin.zero_le i)) (heq ▸ ha (Fin.le_last i))
        intro i j; rw [hall i, hall j]
      · right
        have heq : b 0 = b (Fin.last m) := sub_eq_zero.mp hb0
        have hall : ∀ i : Fin (m + 1), b i = b 0 := fun i =>
          le_antisymm (hb (Fin.zero_le i)) (heq ▸ hb (Fin.le_last i))
        intro i j; rw [hall i, hall j]
  have hpref_eq : ∀ k : ℕ, prefixSum c k = prefixSum (aligned a b) k := by
    intro k
    apply le_antisymm (hs.1.2 k)
    rcases hconst with ha_c | hb_c
    · let S : Finset (Fin n) := (univ.filter (fun i : Fin n => i.val < k)).map Fin.revPerm.toEmbedding
      have hScard : S.card = (univ.filter (fun i : Fin n => i.val < k)).card :=
        Finset.card_map _
      have hS_sum : ∑ i ∈ S, opposite a b i = prefixSum (aligned a b) k := by
        dsimp only [S, prefixSum, opposite, aligned]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev, ha_c i.rev i]
      have hle := hs.1.1 S
      rw [hS_sum, hScard] at hle
      have hcard_le : (univ.filter (fun i : Fin n => i.val < k)).card ≤ k := by
        have hsub : (univ.filter (fun i : Fin n => i.val < k)).image Fin.val ⊆ Finset.range k := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        have hinj : (univ.filter (fun i : Fin n => i.val < k)).card =
            ((univ.filter (fun i : Fin n => i.val < k)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        rw [hinj]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hmono : prefixSum c (univ.filter (fun i : Fin n => i.val < k)).card ≤ prefixSum c k := by
        unfold prefixSum
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (hc_pos i).le)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact le_trans hle hmono
    · let S : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < k)
      have hS_sum : ∑ i ∈ S, opposite a b i = prefixSum (aligned a b) k := by
        dsimp only [S, prefixSum, opposite, aligned]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hb_c i.rev i]
      have hle := hs.1.1 S
      rw [hS_sum] at hle
      have hcard_le : S.card ≤ k := by
        have hsub : S.image Fin.val ⊆ Finset.range k := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        have hinj : S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        rw [hinj]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hmono : prefixSum c S.card ≤ prefixSum c k := by
        unfold prefixSum
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (hc_pos i).le)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact le_trans hle hmono
  have hc_eq : c = aligned a b := by
    ext i
    have hstep : ∀ (x : Vec n), prefixSum x (i.val + 1) - prefixSum x i.val = x i := by
      intro x
      unfold prefixSum
      have hfilt : univ.filter (fun j : Fin n => j.val < i.val + 1) =
          insert i (univ.filter (fun j : Fin n => j.val < i.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : i ∉ univ.filter (fun j : Fin n => j.val < i.val) := by
        simp
      rw [hfilt, Finset.sum_insert hnot]
      ring
    rw [← hstep c, ← hstep (aligned a b), hpref_eq (i.val + 1), hpref_eq i.val]
  refine ⟨hconst, hc_eq, ?_⟩
  rw [hc_eq]
  refine ⟨1, fun t => ?_⟩
  simp only [Submonoid.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]
  have hmat : t • (1 : Mat n) - Matrix.diagonal (fun i => a i * b i) =
      Matrix.diagonal (fun i => t - aligned a b i) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      aligned, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, Matrix.det_diagonal]

private lemma part2 :
    Antitone leftSpec ∧ Antitone rightSpec ∧ Antitone productSpec ∧
      (∀ i, 0 < leftSpec i) ∧ (∀ i, 0 < rightSpec i) ∧ (∀ i, 0 < productSpec i) ∧
      weakBounds leftSpec rightSpec productSpec ∧
      logBounds leftSpec rightSpec productSpec ∧ ¬ realizes leftSpec rightSpec productSpec := by
  have hanti_l : Antitone leftSpec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [leftSpec] at hij ⊢ <;> norm_num
  have hanti_r : Antitone rightSpec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [rightSpec] at hij ⊢ <;> norm_num
  have hanti_p : Antitone productSpec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [productSpec] at hij ⊢ <;> norm_num
  have hpos_l : ∀ i, 0 < leftSpec i := fun i => by fin_cases i <;> norm_num [leftSpec]
  have hpos_r : ∀ i, 0 < rightSpec i := fun i => by fin_cases i <;> norm_num [rightSpec]
  have hpos_p : ∀ i, 0 < productSpec i := fun i => by fin_cases i <;> norm_num [productSpec]
  have hweak : weakBounds leftSpec rightSpec productSpec := by
    constructor
    · intro S
      have hcard_le : S.card ≤ 3 := by simpa using Finset.card_le_univ S
      have hopp : ∀ i : Fin 3, opposite leftSpec rightSpec i = ![9, 3, 4] i := by
        intro i; fin_cases i <;> norm_num [opposite, leftSpec, rightSpec, Fin.rev]
      have hsum_eq : ∑ i ∈ S, opposite leftSpec rightSpec i =
          (if (0 : Fin 3) ∈ S then (9 : ℝ) else 0) +
          (if (1 : Fin 3) ∈ S then (3 : ℝ) else 0) +
          (if (2 : Fin 3) ∈ S then (4 : ℝ) else 0) := by
        have h1 : ∑ i ∈ S, opposite leftSpec rightSpec i =
            ∑ i : Fin 3, if i ∈ S then opposite leftSpec rightSpec i else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, Fin.sum_univ_three]
        simp [hopp]
      have hcard_eq : S.card =
          (if (0 : Fin 3) ∈ S then 1 else 0) +
          (if (1 : Fin 3) ∈ S then 1 else 0) +
          (if (2 : Fin 3) ∈ S then 1 else 0) := by
        have h1 : S.card = ∑ i : Fin 3, if i ∈ S then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1, Fin.sum_univ_three]
      rw [hsum_eq, hcard_eq]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;>
        simp [h0, h1, h2, prefixSum, productSpec, Finset.sum_filter, Fin.sum_univ_three] <;>
        norm_num
    · intro k
      by_cases hk : k < 3
      · interval_cases k <;>
          simp [prefixSum, productSpec, aligned, leftSpec, rightSpec, Finset.sum_filter,
            Fin.sum_univ_three] <;> norm_num
      · have hfilt : (univ.filter (fun i : Fin 3 => i.val < k)) = univ := by
          ext i; simp; omega
        simp [prefixSum, hfilt, productSpec, aligned, leftSpec, rightSpec, Fin.sum_univ_three]
        norm_num
  have hlog : logBounds leftSpec rightSpec productSpec := by
    refine ⟨?_, ?_, ?_⟩
    · intro S
      have hopp : ∀ i : Fin 3, opposite leftSpec rightSpec i = ![9, 3, 4] i := by
        intro i; fin_cases i <;> norm_num [opposite, leftSpec, rightSpec, Fin.rev]
      have hprod_eq : ∏ i ∈ S, opposite leftSpec rightSpec i =
          (if (0 : Fin 3) ∈ S then (9 : ℝ) else 1) *
          (if (1 : Fin 3) ∈ S then (3 : ℝ) else 1) *
          (if (2 : Fin 3) ∈ S then (4 : ℝ) else 1) := by
        have h1 : ∏ i ∈ S, opposite leftSpec rightSpec i =
            ∏ i : Fin 3, if i ∈ S then opposite leftSpec rightSpec i else 1 := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
        rw [h1, Fin.prod_univ_three]
        simp [hopp]
      have hcard_eq : S.card =
          (if (0 : Fin 3) ∈ S then 1 else 0) +
          (if (1 : Fin 3) ∈ S then 1 else 0) +
          (if (2 : Fin 3) ∈ S then 1 else 0) := by
        have h1 : S.card = ∑ i : Fin 3, if i ∈ S then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1, Fin.sum_univ_three]
      rw [hprod_eq, hcard_eq]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;>
        simp [h0, h1, h2, prefixProd, productSpec, Finset.prod_filter, Fin.prod_univ_three] <;>
        norm_num
    · intro k
      by_cases hk : k < 3
      · interval_cases k <;>
          simp [prefixProd, productSpec, aligned, leftSpec, rightSpec, Finset.prod_filter,
            Fin.prod_univ_three] <;> norm_num
      · have hfilt : (univ.filter (fun i : Fin 3 => i.val < k)) = univ := by
          ext i; simp; omega
        simp [prefixProd, hfilt, productSpec, aligned, leftSpec, rightSpec, Fin.prod_univ_three]
        norm_num
    · simp [productSpec, aligned, leftSpec, rightSpec, Fin.prod_univ_three]
      norm_num
  have hnot : ¬ realizes leftSpec rightSpec productSpec := by
    rintro ⟨O, hO⟩
    have h4 := hO 4
    have hO_mul : (O : Mat 3) * (O : Mat 3)ᵀ = 1 := by
      have h := Unitary.coe_mul_star_self O
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    let u0 := (O : Mat 3) 0 0
    let u1 := (O : Mat 3) 1 0
    let u2 := (O : Mat 3) 2 0
    have hdiag : (O : Mat 3) * Matrix.diagonal leftSpec * (O : Mat 3)ᵀ =
        1 + (8 : ℝ) • Matrix.vecMulVec ![u0, u1, u2] ![u0, u1, u2] := by
      have hsplit : Matrix.diagonal leftSpec =
          (1 : Mat 3) + (8 : ℝ) • Matrix.diagonal ![1, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [leftSpec] <;> norm_num
      rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hO_mul]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
          Matrix.vecMulVec_apply, u0, u1, u2] <;> ring
    rw [hdiag] at h4
    have hlhs : ((4 : ℝ) • (1 : Mat 3) -
        (1 + (8 : ℝ) • Matrix.vecMulVec ![u0, u1, u2] ![u0, u1, u2]) *
          Matrix.diagonal rightSpec).det = -96 * u0 ^ 2 := by
      have hmat : (4 : ℝ) • (1 : Mat 3) -
          (1 + (8 : ℝ) • Matrix.vecMulVec ![u0, u1, u2] ![u0, u1, u2]) *
            Matrix.diagonal rightSpec =
          !![-32 * u0 * u0, -24 * u0 * u1, -8 * u0 * u2;
             -32 * u1 * u0, 1 - 24 * u1 * u1, -8 * u1 * u2;
             -32 * u2 * u0, -24 * u2 * u1, 3 - 8 * u2 * u2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, rightSpec,
            Fin.sum_univ_three] <;> ring
      rw [hmat, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      ring
    have hrhs : (∏ i : Fin 3, ((4 : ℝ) - productSpec i)) = 40 := by
      simp [Fin.prod_univ_three, productSpec]
      norm_num
    rw [hlhs, hrhs] at h4
    nlinarith [sq_nonneg u0]
  exact ⟨hanti_l, hanti_r, hanti_p, hpos_l, hpos_r, hpos_p, hweak, hlog, hnot⟩

private lemma rot2_realizes (a b c : Vec 2) (s r : ℝ) (hsr : s ^ 2 + r ^ 2 = 1)
    (htr : (s ^ 2 * a 0 + r ^ 2 * a 1) * b 0 + (r ^ 2 * a 0 + s ^ 2 * a 1) * b 1 = c 0 + c 1)
    (hprod : c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1)) :
    realizes a b c := by
  let Omat : Mat 2 := !![s, -r; r, s]
  have hO_unit : Omat ∈ unitary (Mat 2) := by
    rw [Unitary.mem_iff]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Omat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Fin.sum_univ_two, star_trivial, Fin.zero_eta, Fin.mk_one,
          ↓reduceIte, zero_ne_one, one_ne_zero] <;>
        nlinarith [hsr]
  refine ⟨⟨Omat, hO_unit⟩, fun t => ?_⟩
  have hstar : star Omat = Omatᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  show (t • (1 : Mat 2) - Omat * Matrix.diagonal a * star Omat * Matrix.diagonal b).det =
    ∏ i : Fin 2, (t - c i)
  rw [hstar, Matrix.det_fin_two, Fin.prod_univ_two]
  simp only [Omat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_two, smul_eq_mul,
    Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hdet1 : (s ^ 2 + r ^ 2) ^ 2 = 1 := by rw [hsr]; ring
  linear_combination (-t) * htr + (a 0 * a 1 * (b 0 * b 1)) * hdet1 - hprod

private lemma part3 (a b c : Vec 2) (ha : Antitone a) (hb : Antitone b) :
    realizes a b c ↔ c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1) ∧
      a 0 * b 1 + a 1 * b 0 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ a 0 * b 0 + a 1 * b 1 := by
  constructor
  · rintro ⟨O, hO⟩
    have hO_mul : (O : Mat 2) * (O : Mat 2)ᵀ = 1 := by
      have h := Unitary.coe_mul_star_self O
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hO_mul' : (O : Mat 2)ᵀ * (O : Mat 2) = 1 := by
      have h := Unitary.coe_star_mul_self O
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    let x := (O : Mat 2) 0 0
    let y := (O : Mat 2) 0 1
    let z := (O : Mat 2) 1 0
    let w := (O : Mat 2) 1 1
    have h00 : x ^ 2 + y ^ 2 = 1 := by
      have := congr_fun (congr_fun hO_mul 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] at this
      dsimp only [x, y]; nlinarith
    have h11 : z ^ 2 + w ^ 2 = 1 := by
      have := congr_fun (congr_fun hO_mul 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] at this
      dsimp only [z, w]; nlinarith
    have hc00 : x ^ 2 + z ^ 2 = 1 := by
      have := congr_fun (congr_fun hO_mul' 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] at this
      dsimp only [x, z]; nlinarith
    have hdetO : (x * w - y * z) ^ 2 = 1 := by
      have hdet := congrArg Matrix.det hO_mul
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, Matrix.det_fin_two] at hdet
      dsimp only [x, y, z, w]; nlinarith
    have h0 := hO 0
    have h1 := hO 1
    have hpoly : ∀ t : ℝ,
        (t • (1 : Mat 2) - ((O : Mat 2) * Matrix.diagonal a * (O : Mat 2)ᵀ) * Matrix.diagonal b).det =
          t ^ 2 - (((x ^ 2 * a 0 + y ^ 2 * a 1) * b 0 + (z ^ 2 * a 0 + w ^ 2 * a 1) * b 1)) * t +
            (x * w - y * z) ^ 2 * (a 0 * a 1) * (b 0 * b 1) := by
      intro t
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
      dsimp only [x, y, z, w]
      ring
    have h0' := hpoly 0
    have h1' := hpoly 1
    simp only [Fin.prod_univ_two] at h0 h1
    rw [h0', hdetO] at h0
    rw [h1', hdetO] at h1
    have hprod : c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1) := by linarith
    have hsum : c 0 + c 1 = (x ^ 2 * a 0 + y ^ 2 * a 1) * b 0 + (z ^ 2 * a 0 + w ^ 2 * a 1) * b 1 := by
      linarith
    have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
    have hz2 : z ^ 2 = 1 - x ^ 2 := by linarith
    have hw2 : w ^ 2 = x ^ 2 := by linarith
    rw [hy2, hz2, hw2] at hsum
    have hsum2 : c 0 + c 1 = x ^ 2 * (a 0 * b 0 + a 1 * b 1) + (1 - x ^ 2) * (a 0 * b 1 + a 1 * b 0) := by
      linarith
    have ha01 : a 1 ≤ a 0 := ha (by decide : (0 : Fin 2) ≤ 1)
    have hb01 : b 1 ≤ b 0 := hb (by decide : (0 : Fin 2) ≤ 1)
    have hdiff_nn : 0 ≤ (a 0 * b 0 + a 1 * b 1) - (a 0 * b 1 + a 1 * b 0) := by
      have : (a 0 * b 0 + a 1 * b 1) - (a 0 * b 1 + a 1 * b 0) = (a 0 - a 1) * (b 0 - b 1) := by ring
      rw [this]
      exact mul_nonneg (by linarith) (by linarith)
    have hx_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hx_le1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    refine ⟨hprod, by nlinarith, by nlinarith⟩
  · rintro ⟨hprod, hlo, hhi⟩
    set D := (a 0 * b 0 + a 1 * b 1) - (a 0 * b 1 + a 1 * b 0)
    let p : ℝ := if D = 0 then 1 else (c 0 + c 1 - (a 0 * b 1 + a 1 * b 0)) / D
    have hp0 : 0 ≤ p := by
      dsimp only [p]
      split_ifs with hD
      · norm_num
      · have hD_pos : 0 < D := lt_of_le_of_ne (by linarith) (Ne.symm hD)
        exact div_nonneg (by linarith) hD_pos.le
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      split_ifs with hD
      · norm_num
      · have hD_pos : 0 < D := lt_of_le_of_ne (by linarith) (Ne.symm hD)
        rw [div_le_one hD_pos]
        linarith
    have hp_sum : p * (a 0 * b 0 + a 1 * b 1) + (1 - p) * (a 0 * b 1 + a 1 * b 0) = c 0 + c 1 := by
      dsimp only [p]
      split_ifs with hD
      · linarith
      · have : p * (a 0 * b 0 + a 1 * b 1) + (1 - p) * (a 0 * b 1 + a 1 * b 0) =
            (a 0 * b 1 + a 1 * b 0) + p * D := by ring
        dsimp only [p] at this
        simp only [hD, ↓reduceIte] at this
        field_simp [hD]
        dsimp only [D]
        ring
    let s := Real.sqrt p
    let r := Real.sqrt (1 - p)
    have hs2 : s ^ 2 = p := Real.sq_sqrt hp0
    have hr2 : r ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    refine rot2_realizes a b c s r (by linarith) ?_ hprod
    rw [hs2, hr2]
    linarith [hp_sum]

private lemma main_proof :
    (∀ (n : ℕ) (a b c : Vec n), Antitone a → Antitone b → Antitone c →
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, 0 < c i) → strongBounds a b c →
      ((∀ i j, a i = a j) ∨ (∀ i j, b i = b j)) ∧ c = aligned a b ∧ realizes a b c) ∧
    (Antitone leftSpec ∧ Antitone rightSpec ∧ Antitone productSpec ∧
      (∀ i, 0 < leftSpec i) ∧ (∀ i, 0 < rightSpec i) ∧ (∀ i, 0 < productSpec i) ∧
      weakBounds leftSpec rightSpec productSpec ∧
      logBounds leftSpec rightSpec productSpec ∧ ¬ realizes leftSpec rightSpec productSpec) ∧
    (∀ (a b c : Vec 2), Antitone a → Antitone b →
      (realizes a b c ↔ c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1) ∧
        a 0 * b 1 + a 1 * b 0 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ a 0 * b 0 + a 1 * b 1)) :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_193467.Proof

theorem OMA.solution : type_of% @OMA.S_mo_193467.main :=
  OMA.S_mo_193467.Proof.main_proof
