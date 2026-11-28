import OMAStatements.S_mo_488756

namespace OMA.S_mo_488756.Proof

private lemma fragmented_subset {α β : Type*} [DecidableEq α] [LE β]
    {w : α → α → β} {t : Finset α} (ht : Fragmented w t) :
    ∀ {u : Finset α}, u ⊆ t → Fragmented w u := by
  induction ht with
  | empty =>
    intro u hu
    rw [Finset.subset_empty.mp hu]
    exact Fragmented.empty
  | @delete s v hcan hrest ih =>
    intro u hu
    by_cases hv : v ∈ u
    · have hsub : u.erase v ⊆ s.erase v := Finset.erase_subset_erase v hu
      have hcan_u : CanDelete w u v := by
        refine ⟨hv, fun x hx a ha b hb hab => ?_⟩
        exact hcan.2 x (hsub hx) a (hsub ha) b (hsub hb) hab
      exact Fragmented.delete hcan_u (ih hsub)
    · have hsub : u ⊆ s.erase v := Finset.subset_erase.mpr ⟨hu, hv⟩
      exact ih hsub

private lemma main_proof : ∀ {α β : Type*} [DecidableEq α] [LinearOrder β],
    ∀ (w : α → α → β), (∀ x y, w x y = w y x) →
    ∀ (s : Finset α) (a : α), ¬ Fragmented w s → ¬ Fragmented w (insert a s) := by
  intro α β _ _ w _ s a hnot hins
  exact hnot (fragmented_subset hins (Finset.subset_insert a s))

end OMA.S_mo_488756.Proof

theorem OMA.solution : type_of% @OMA.S_mo_488756.main :=
  OMA.S_mo_488756.Proof.main_proof
