import OMAStatements.S_mo_312425

open CategoryTheory

namespace OMA.S_mo_312425.Proof

universe u

private lemma inv_of_adj {U V : RelCat.{u}} (A : U ⟶ V) (B : V ⟶ U)
    (h1 : RelCat.Hom.rel (𝟙 U) ⊆ (A ≫ B).rel) (h2 : (B ≫ A).rel ⊆ RelCat.Hom.rel (𝟙 V)) :
    B = RelCat.Hom.ofRel A.rel.inv := by
  apply RelCat.Hom.ext
  ext ⟨y, x⟩
  change (y, x) ∈ B.rel ↔ (x, y) ∈ A.rel
  constructor
  · intro hyx
    have hxx : (x, x) ∈ (A ≫ B).rel := h1 (show (x, x) ∈ RelCat.Hom.rel (𝟙 U) from rfl)
    rcases hxx with ⟨y', hxy', hy'x⟩
    have hyy' : (y, y') ∈ (B ≫ A).rel := ⟨x, hyx, hxy'⟩
    have heq : y = y' := h2 hyy'
    subst heq
    exact hxy'
  · intro hxy
    have hxx : (x, x) ∈ (A ≫ B).rel := h1 (show (x, x) ∈ RelCat.Hom.rel (𝟙 U) from rfl)
    rcases hxx with ⟨y', hxy', hy'x⟩
    have hy'y : (y', y) ∈ (B ≫ A).rel := ⟨x, hy'x, hxy⟩
    have heq : y' = y := h2 hy'y
    subst heq
    exact hy'x

private lemma map_graph_inv (F : RelCat.{u} ⥤ RelCat.{u})
    (hmono : ∀ {X Y : RelCat.{u}} {R S : X ⟶ Y},
      R.rel ⊆ S.rel → (F.map R).rel ⊆ (F.map S).rel)
    {X Y : RelCat.{u}} (f : X → Y) :
    let G : X ⟶ Y := RelCat.Hom.ofRel {(x, y) | f x = y}
    F.map (RelCat.Hom.ofRel G.rel.inv) = RelCat.Hom.ofRel (F.map G).rel.inv := by
  intro G
  have h1 : RelCat.Hom.rel (𝟙 X) ⊆ (G ≫ RelCat.Hom.ofRel G.rel.inv).rel := by
    rintro ⟨x1, x2⟩ hx
    change x1 = x2 at hx
    subst hx
    exact ⟨f x1, rfl, rfl⟩
  have h2 : (RelCat.Hom.ofRel G.rel.inv ≫ G).rel ⊆ RelCat.Hom.rel (𝟙 Y) := by
    rintro ⟨y1, y2⟩ ⟨x, h1', h2'⟩
    change f x = y1 at h1'
    change f x = y2 at h2'
    change y1 = y2
    rw [← h1', h2']
  have hF1 : RelCat.Hom.rel (𝟙 (F.obj X)) ⊆ (F.map G ≫ F.map (RelCat.Hom.ofRel G.rel.inv)).rel := by
    rw [← F.map_id, ← F.map_comp]
    exact hmono h1
  have hF2 : (F.map (RelCat.Hom.ofRel G.rel.inv) ≫ F.map G).rel ⊆ RelCat.Hom.rel (𝟙 (F.obj Y)) := by
    rw [← F.map_id, ← F.map_comp]
    exact hmono h2
  exact inv_of_adj (F.map G) (F.map (RelCat.Hom.ofRel G.rel.inv)) hF1 hF2

private lemma main_proof : ∀ (F : RelCat.{u} ⥤ RelCat.{u}),
    (∀ {X Y : RelCat.{u}} {R S : X ⟶ Y},
      R.rel ⊆ S.rel → (F.map R).rel ⊆ (F.map S).rel) →
    ∀ {X Y : RelCat.{u}} (R : X ⟶ Y),
      F.map (RelCat.Hom.ofRel R.rel.inv) =
        RelCat.Hom.ofRel (F.map R).rel.inv := by
  intro F hmono X Y R
  let Z : RelCat.{u} := {p : X × Y // p ∈ R.rel}
  let p1 : Z → X := fun z => z.1.1
  let p2 : Z → Y := fun z => z.1.2
  let P1 : Z ⟶ X := RelCat.Hom.ofRel {(z, x) | p1 z = x}
  let P2 : Z ⟶ Y := RelCat.Hom.ofRel {(z, y) | p2 z = y}
  have hR : R = RelCat.Hom.ofRel P1.rel.inv ≫ P2 := by
    apply RelCat.Hom.ext
    ext ⟨x, y⟩
    change (x, y) ∈ R.rel ↔ ∃ z : Z, p1 z = x ∧ p2 z = y
    constructor
    · intro hxy
      exact ⟨⟨(x, y), hxy⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨x', y'⟩, hxy'⟩, hx, hy⟩
      dsimp only [p1, p2] at hx hy
      subst hx; subst hy
      exact hxy'
  have hRinv : RelCat.Hom.ofRel R.rel.inv = RelCat.Hom.ofRel P2.rel.inv ≫ P1 := by
    apply RelCat.Hom.ext
    ext ⟨y, x⟩
    change (x, y) ∈ R.rel ↔ ∃ z : Z, p2 z = y ∧ p1 z = x
    constructor
    · intro hxy
      exact ⟨⟨(x, y), hxy⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨x', y'⟩, hxy'⟩, hy, hx⟩
      dsimp only [p1, p2] at hx hy
      subst hx; subst hy
      exact hxy'
  rw [hRinv, hR, F.map_comp, F.map_comp]
  rw [map_graph_inv F hmono p1, map_graph_inv F hmono p2]
  apply RelCat.Hom.ext
  ext ⟨y, x⟩
  change (∃ z, (z, y) ∈ (F.map P2).rel ∧ (z, x) ∈ (F.map P1).rel) ↔
    ∃ z, (z, x) ∈ (F.map P1).rel ∧ (z, y) ∈ (F.map P2).rel
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩

end OMA.S_mo_312425.Proof

theorem OMA.solution : type_of% @OMA.S_mo_312425.main :=
  OMA.S_mo_312425.Proof.main_proof
