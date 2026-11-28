import OMAStatements.S_mo_181224

namespace OMA.P_mo_181224

open OMA.S_mo_181224

private theorem pairAdjacency_pow_eq_card_walks {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ)
    (i j : Fin n) :
    ((pairAdjacency E) ^ k) i j =
      (((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
        w 0 = i ∧ w (Fin.last k) = j ∧ ∀ m : Fin k, adjacentPair w m ∈ E).card : ℤ) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hfilt : ((Finset.univ : Finset (Fin 1 → Fin n)).filter fun w =>
          w 0 = i ∧ w (Fin.last 0) = i ∧ ∀ m : Fin 0, adjacentPair w m ∈ E) = {fun _ => i} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩
          funext x
          fin_cases x
          exact h0
        · rintro rfl
          exact ⟨rfl, rfl, fun m => Fin.elim0 m⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · rw [if_neg hij]
      have hfilt : ((Finset.univ : Finset (Fin 1 → Fin n)).filter fun w =>
          w 0 = i ∧ w (Fin.last 0) = j ∧ ∀ m : Fin 0, adjacentPair w m ∈ E) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hij (hw.1.symm.trans hw.2.1)
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep : ∑ r : Fin n, ((pairAdjacency E) ^ k) i r * pairAdjacency E r j =
        ∑ r : Fin n,
          (((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
            w 0 = i ∧ w (Fin.last k) = r ∧ ∀ m : Fin k, adjacentPair w m ∈ E).card : ℤ) *
          (if (r, j) ∈ E then 1 else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih r]
      rfl
    rw [hstep]
    have hcard_eq :
        ((Finset.univ : Finset (Fin (k + 2) → Fin n)).filter fun w =>
          w 0 = i ∧ w (Fin.last (k + 1)) = j ∧ ∀ m : Fin (k + 1), adjacentPair w m ∈ E).card =
        ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => (r, j) ∈ E),
          ((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
            w 0 = i ∧ w (Fin.last k) = r ∧ ∀ m : Fin k, adjacentPair w m ∈ E).card := by
      have hbi := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin (k + 2) → Fin n)).filter fun w =>
          w 0 = i ∧ w (Fin.last (k + 1)) = j ∧ ∀ m : Fin (k + 1), adjacentPair w m ∈ E)
        (t := (Finset.univ : Finset (Fin n)).filter (fun r => (r, j) ∈ E))
        (f := fun w => w (Fin.last k).castSucc)
        (fun w hw => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hlast := hw.2.2 (Fin.last k)
          have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
          simpa [adjacentPair, hsucc, hw.2.1] using hlast)
      rw [hbi]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrE : (r, j) ∈ E := (Finset.mem_filter.mp hr).2
      refine Finset.card_bij
        (fun w _ => fun x : Fin (k + 1) => w x.castSucc) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨hw.1.1, hw.2, fun m => ?_⟩
        exact hw.1.2.2 m.castSucc
      · intro w1 hw1 w2 hw2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        funext x
        refine Fin.lastCases ?_ (fun y => congr_fun heq y) x
        rw [hw1.1.2.1, hw2.1.2.1]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let w : Fin (k + 2) → Fin n := Fin.snoc u j
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · simpa [w] using hu.1
          · simp [w]
          · intro m
            refine Fin.lastCases ?_ ?_ m
            · have h1 : w (Fin.last k).castSucc = u (Fin.last k) := by simp [w]
              have h2 : w (Fin.last k).succ = j := by simp [w]
              simp only [adjacentPair, h1, h2, hu.2.1]
              exact hrE
            · intro m'
              have h1 : w m'.castSucc.castSucc = u m'.castSucc := by simp [w]
              have h2 : w m'.castSucc.succ = u m'.succ := by
                have hcast : m'.castSucc.succ = m'.succ.castSucc := Fin.ext rfl
                dsimp only [w]
                rw [hcast, Fin.snoc_castSucc]
              simp only [adjacentPair, h1, h2]
              exact hu.2.2 m'
          · simpa [w] using hu.2.1
        · funext x; simp [w]
    rw [hcard_eq, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring

private theorem sum_pairAdjacency_pow_eq {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, ((pairAdjacency E) ^ k) i j =
      (((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
        ∀ m : Fin k, adjacentPair w m ∈ E).card : ℤ) := by
  simp_rw [pairAdjacency_pow_eq_card_walks]
  simp_rw [← Nat.cast_sum]
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      ((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
        w 0 = i ∧ w (Fin.last k) = j ∧ ∀ m : Fin k, adjacentPair w m ∈ E).card =
      ((Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
        ∀ m : Fin k, adjacentPair w m ∈ E).card := by
    rw [← Fintype.sum_prod_type']
    symm
    have hbi := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
        ∀ m : Fin k, adjacentPair w m ∈ E)
      (t := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun w => (w 0, w (Fin.last k)))
      (fun _ _ => Finset.mem_univ _)
    rw [hbi]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨i, j⟩
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  rw [h1]

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ D ∈ s.powerset, (-1 : ℤ) ^ D.card = if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · rw [if_neg hs]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let t := s.erase a
    have hst : s = insert a t := (Finset.insert_erase ha).symm
    have hat : a ∉ t := Finset.notMem_erase a s
    rw [hst, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun D hD => ?_
        have haD : a ∉ D := fun h => hat (Finset.mem_powerset.mp hD h)
        rw [Finset.card_insert_of_notMem haD, pow_succ]
        ring
      · intro D1 hD1 D2 hD2 heq
        have ha1 : a ∉ D1 := fun h => hat (Finset.mem_powerset.mp hD1 h)
        have ha2 : a ∉ D2 := fun h => hat (Finset.mem_powerset.mp hD2 h)
        have := congr_arg (fun X => X.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro X hX1 hX2
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hX2
      exact hat (Finset.mem_powerset.mp hX1 (Finset.mem_insert_self a D))

private theorem inner_ie_eq {n : ℕ} (T : Finset (Fin n × Fin n)) :
    ∑ D ∈ T.powerset, (-1 : ℤ) ^ D.card *
      ∑ i : Fin n, ∑ j : Fin n, ((pairAdjacency (T \ D)) ^ T.card) i j =
    (((Finset.univ : Finset (Fin (T.card + 1) → Fin n)).filter fun w =>
      Function.Injective (adjacentPair w) ∧ Finset.univ.image (adjacentPair w) = T).card : ℤ) := by
  classical
  simp_rw [sum_pairAdjacency_pow_eq]
  have hswap :
      ∑ D ∈ T.powerset, (-1 : ℤ) ^ D.card *
        (((Finset.univ : Finset (Fin (T.card + 1) → Fin n)).filter fun w =>
          ∀ m : Fin T.card, adjacentPair w m ∈ T \ D).card : ℤ) =
      ∑ w : Fin (T.card + 1) → Fin n,
        ∑ D ∈ T.powerset,
          if ∀ m : Fin T.card, adjacentPair w m ∈ T \ D then (-1 : ℤ) ^ D.card else 0 := by
    have h1 : ∀ D ∈ T.powerset,
        (-1 : ℤ) ^ D.card *
          (((Finset.univ : Finset (Fin (T.card + 1) → Fin n)).filter fun w =>
            ∀ m : Fin T.card, adjacentPair w m ∈ T \ D).card : ℤ) =
        ∑ w : Fin (T.card + 1) → Fin n,
          if ∀ m : Fin T.card, adjacentPair w m ∈ T \ D then (-1 : ℤ) ^ D.card else 0 := by
      intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ w : Fin (T.card + 1) → Fin n,
      (∑ D ∈ T.powerset,
        if ∀ m : Fin T.card, adjacentPair w m ∈ T \ D then (-1 : ℤ) ^ D.card else 0) =
      if Function.Injective (adjacentPair w) ∧ Finset.univ.image (adjacentPair w) = T then 1 else 0 := by
    intro w
    set I : Finset (Fin n × Fin n) := Finset.univ.image (adjacentPair w)
    by_cases hsub : I ⊆ T
    · have hfilt : T.powerset.filter (fun D => ∀ m : Fin T.card, adjacentPair w m ∈ T \ D) =
          (T \ I).powerset := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff]
        constructor
        · rintro ⟨hDT, hall⟩ x hxD
          refine ⟨hDT hxD, fun hxI => ?_⟩
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hxI
          exact (hall m).2 hxD
        · intro hD
          refine ⟨fun x hx => (hD hx).1, fun m => ?_⟩
          have hmI : adjacentPair w m ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ m)
          exact ⟨hsub hmI, fun hmD => (hD hmD).2 hmI⟩
      rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow]
      have hiff : T \ I = ∅ ↔ Function.Injective (adjacentPair w) ∧ I = T := by
        constructor
        · intro hemp
          have hIT : I = T := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hcard : I.card = (Finset.univ : Finset (Fin T.card)).card := by
            rw [hIT, Finset.card_univ, Fintype.card_fin]
          have hinj : Function.Injective (adjacentPair w) := by
            have := Finset.card_image_iff.mp hcard
            intro a b hab
            exact this (Finset.mem_univ a) (Finset.mem_univ b) hab
          exact ⟨hinj, hIT⟩
        · rintro ⟨_, hIT⟩
          rw [hIT, Finset.sdiff_self]
      by_cases h : T \ I = ∅
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · have hzero : ∑ D ∈ T.powerset,
          (if ∀ m : Fin T.card, adjacentPair w m ∈ T \ D then (-1 : ℤ) ^ D.card else 0) = 0 := by
        refine Finset.sum_eq_zero fun D _ => ?_
        rw [if_neg]
        intro hall
        apply hsub
        intro x hx
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_sdiff.mp (hall m)).1
      rw [hzero, if_neg]
      rintro ⟨_, hIT⟩
      exact hsub (hIT ▸ Finset.Subset.refl T)
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem proof :
    ∀ n : ℕ, (wordCount n : ℤ) = 1 +
      ∑ T ∈ (Finset.univ : Finset (Fin n × Fin n)).powerset,
        ∑ D ∈ T.powerset, (-1 : ℤ) ^ D.card *
          ∑ i : Fin n, ∑ j : Fin n, ((pairAdjacency (T \ D)) ^ T.card) i j := by
  classical
  intro n
  unfold wordCount
  simp_rw [inner_ie_eq]
  push_cast
  congr 1
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  have hgroup := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n × Fin n)).powerset)
    (t := Finset.range (n * n + 1))
    (g := fun T : Finset (Fin n × Fin n) => T.card)
    (f := fun T => ((Finset.univ : Finset (Fin (T.card + 1) → Fin n)).filter fun w =>
      Function.Injective (adjacentPair w) ∧ Finset.univ.image (adjacentPair w) = T).card)
    (fun T _ => by
      rw [Finset.mem_range]
      have hle : T.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_le_univ T
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
      omega)
  rw [← hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun w =>
      Function.Injective (adjacentPair w))
    (t := ((Finset.univ : Finset (Fin n × Fin n)).powerset).filter fun T => T.card = k)
    (f := fun w => Finset.univ.image (adjacentPair w))
    (fun w hw => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset,
        Finset.subset_univ, true_and] at hw ⊢
      rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin])
  rw [hpart]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTk : T.card = k := (Finset.mem_filter.mp hT).2
  subst hTk
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end OMA.P_mo_181224

theorem OMA.solution : type_of% @OMA.S_mo_181224.main := OMA.P_mo_181224.proof
