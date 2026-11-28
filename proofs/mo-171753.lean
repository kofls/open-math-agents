import OMAStatements.S_mo_171753

open Finset

namespace OMA.S_mo_171753.Proof

private lemma biUnion_mem_of_union_closed {n : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F) :
    ∀ (G : Finset (Finset (Fin n))), G.Nonempty → (∀ s ∈ G, s ∈ F) →
      G.biUnion id ∈ F := by
  intro G
  induction G using Finset.induction_on with
  | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
  | @insert a s has ih =>
    intro _ hmem
    by_cases hs : s.Nonempty
    · rw [Finset.biUnion_insert]
      exact hF a (hmem a (Finset.mem_insert_self a s)) (s.biUnion id)
        (ih hs (fun x hx => hmem x (Finset.mem_insert_of_mem hx)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hmem a (Finset.mem_singleton_self a)

private lemma exists_separating_clause {n : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F) {t : Finset (Fin n)} (ht : t ∉ F) :
    ∃ c : CoHornClause n, (∀ s ∈ F, SatisfiesCoHorn s c) ∧ ¬ SatisfiesCoHorn t c := by
  classical
  let G : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ F ∧ s ⊆ t)
  by_cases hG : G.Nonempty
  · let U : Finset (Fin n) := G.biUnion id
    have hUF : U ∈ F := biUnion_mem_of_union_closed hF G hG (fun s hs => (Finset.mem_filter.mp hs).2.1)
    have hUt : U ⊆ t := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨s, hs, his⟩
      exact (Finset.mem_filter.mp hs).2.2 his
    have hUne : U ≠ t := fun h => ht (h ▸ hUF)
    have hsub : ¬ t ⊆ U := fun h => hUne (Finset.Subset.antisymm hUt h)
    rw [Finset.not_subset] at hsub
    obtain ⟨j, hjt, hjU⟩ := hsub
    refine ⟨⟨tᶜ, some j⟩, ?_, ?_⟩
    · intro s hs
      by_contra hnot
      simp only [SatisfiesCoHorn, not_or, not_exists, not_and] at hnot
      obtain ⟨hpos, hneg⟩ := hnot
      have hst : s ⊆ t := by
        intro i hi
        by_contra hit
        exact hpos i (Finset.mem_compl.mpr hit) hi
      have hjs : j ∈ s := by
        by_contra hnj
        exact hneg j rfl hnj
      have hsG : s ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hst⟩
      have hjU' : j ∈ U := Finset.mem_biUnion.mpr ⟨s, hsG, hjs⟩
      exact hjU hjU'
    · simp only [SatisfiesCoHorn, not_or, not_exists, not_and]
      refine ⟨fun i hi hit => (Finset.mem_compl.mp hi) hit, fun i hi hnot => ?_⟩
      cases hi
      exact hnot hjt
  · refine ⟨⟨tᶜ, none⟩, ?_, ?_⟩
    · intro s hs
      by_contra hnot
      simp only [SatisfiesCoHorn, not_or, not_exists, not_and] at hnot
      obtain ⟨hpos, _⟩ := hnot
      have hst : s ⊆ t := by
        intro i hi
        by_contra hit
        exact hpos i (Finset.mem_compl.mpr hit) hi
      have hsG : s ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hst⟩
      exact hG ⟨s, hsG⟩
    · simp only [SatisfiesCoHorn, not_or, not_exists, not_and]
      exact ⟨fun i hi hit => (Finset.mem_compl.mp hi) hit, fun _ hi _ => by cases hi⟩

private lemma main_proof : ∀ (n : ℕ) (F : Set (Finset (Fin n))),
    (∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F) →
      ∃ clauses : List (CoHornClause n),
        ∀ s : Finset (Fin n), (∀ c ∈ clauses, SatisfiesCoHorn s c) ↔ s ∈ F := by
  classical
  intro n F hF
  let bad : Finset (Finset (Fin n)) := Finset.univ.filter (fun t => t ∉ F)
  have hsep : ∀ t ∈ bad, ∃ c : CoHornClause n,
      (∀ s ∈ F, SatisfiesCoHorn s c) ∧ ¬ SatisfiesCoHorn t c :=
    fun t ht => exists_separating_clause hF (Finset.mem_filter.mp ht).2
  choose f hf using hsep
  let clauses : List (CoHornClause n) := bad.attach.toList.map (fun t => f t.1 t.2)
  refine ⟨clauses, fun s => ?_⟩
  constructor
  · intro hall
    by_contra hsF
    have hs_bad : s ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsF⟩
    have hc_mem : f s hs_bad ∈ clauses := by
      dsimp only [clauses]
      rw [List.mem_map]
      exact ⟨⟨s, hs_bad⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact (hf s hs_bad).2 (hall (f s hs_bad) hc_mem)
  · intro hsF c hc
    dsimp only [clauses] at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨⟨t, ht⟩, _, rfl⟩
    exact (hf t ht).1 s hsF

end OMA.S_mo_171753.Proof

theorem OMA.solution : type_of% @OMA.S_mo_171753.main :=
  OMA.S_mo_171753.Proof.main_proof
