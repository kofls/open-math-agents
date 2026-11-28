import OMAStatements.S_mo_322734

namespace OMA.S_mo_322734.Proof

private def E0 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

private def c3 : Fin 3 → Fin 3 := id

private def c2 : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0

private lemma ne_of_unique_in_neighbor {n k : ℕ} {E : Finset (Fin n × Fin n)}
    {c : Fin n → Fin k} (hc : majorityColouring E c) {u v : Fin n}
    (huniq : E.filter (fun e => e.2 = v) = {(u, v)}) : c u ≠ c v := by
  intro heq
  have hv := hc v
  have hsub : E.filter (fun e => e.2 = v ∧ c e.1 = c v) = {(u, v)} := by
    rw [← Finset.filter_filter, huniq]
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, heq⟩
  rw [huniq, hsub, Finset.card_singleton] at hv
  omega

private lemma main_proof :
    ∃ n : ℕ, ∃ E : Finset (Fin n × Fin n),
      (∀ x : Fin n, (x, x) ∉ E) ∧
      ∃ a b : Fin n, a ≠ b ∧ (a, b) ∉ E ∧
        ∃ k l : ℕ, IsLeast (permittedColourCounts E) k ∧
          IsLeast (permittedColourCounts (insert (a, b) E)) l ∧ l < k := by
  refine ⟨3, E0, by decide, 1, 0, by decide, by decide, 3, 2, ?_, ?_, by decide⟩
  · refine ⟨⟨by decide, c3, by unfold majorityColouring; decide⟩, ?_⟩
    rintro m ⟨_, c, hc⟩
    have h01 : c 0 ≠ c 1 := ne_of_unique_in_neighbor hc (by decide)
    have h12 : c 1 ≠ c 2 := ne_of_unique_in_neighbor hc (by decide)
    have h20 : c 2 ≠ c 0 := ne_of_unique_in_neighbor hc (by decide)
    have hcard : ({c 0, c 1, c 2} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h20.symm]
    have hle : ({c 0, c 1, c 2} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    simpa [hcard] using hle
  · refine ⟨⟨by decide, c2, by unfold majorityColouring; decide⟩, ?_⟩
    rintro m ⟨_, c, hc⟩
    have h01 : c 0 ≠ c 1 := ne_of_unique_in_neighbor hc (by decide)
    have hcard : ({c 0, c 1} : Finset (Fin m)).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp [h01]
    have hle : ({c 0, c 1} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    simpa [hcard] using hle

end OMA.S_mo_322734.Proof

theorem OMA.solution : type_of% @OMA.S_mo_322734.main :=
  OMA.S_mo_322734.Proof.main_proof
