import OMAStatements.S_mo_315869

/-!
Disproof of MathOverflow 315869 (`mo-315869`):
Take `R = ℤ`, `M = ℤ`, `N = ℤ × ZMod 2`, and the injective `ℤ`-linear map
`f : ℤ →ₗ[ℤ] ℤ × ZMod 2` given by `f(k) = (2 * k, 0)`.
Then `1 ⊗ₜ (0, 1) ≠ 0` in `ℤ ⊗[ℤ] (ℤ × ZMod 2)` (since `TensorProduct.lid` maps it
to `(0, 1) ≠ 0`), whereas `(TensorProduct.map f id) (1 ⊗ₜ (0, 1)) = (2, 0) ⊗ₜ (0, 1)
= (2 • (1, 0)) ⊗ₜ (0, 1) = (1, 0) ⊗ₜ (2 • (0, 1)) = (1, 0) ⊗ₜ (0, 0) = 0`.
-/

namespace MO315869
open scoped TensorProduct

lemma disproof : ¬ (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N], ∀ f : M →ₗ[R] N, Function.Injective f →
    Function.Injective (TensorProduct.map f (LinearMap.id : N →ₗ[R] N))) := by
  intro h
  let N := ℤ × ZMod 2
  let f : ℤ →ₗ[ℤ] N :=
    { toFun := fun k => (2 * k, 0)
      map_add' := fun a b => Prod.ext (by change 2 * (a + b) = 2 * a + 2 * b; ring) (by change (0 : ZMod 2) = 0 + 0; simp)
      map_smul' := fun r a => Prod.ext (by change 2 * (r * a) = r * (2 * a); ring) (by change (0 : ZMod 2) = r • 0; simp) }
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : 2 * a = 2 * b := congrArg Prod.fst hab
    omega
  have hmap_inj := h ℤ ℤ N f hf_inj
  let z : ℤ ⊗[ℤ] N := (1 : ℤ) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ZMod 2))
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 := congrArg (TensorProduct.lid ℤ N) hz0
    simp only [z, TensorProduct.lid_tmul, one_smul, map_zero] at h1
    have h2 : (1 : ZMod 2) = 0 := congrArg Prod.snd h1
    exact one_ne_zero h2
  have hz_zero : TensorProduct.map f (LinearMap.id : N →ₗ[ℤ] N) z = 0 := by
    change f 1 ⊗ₜ[ℤ] ((0 : ℤ), (1 : ZMod 2)) = 0
    have hf1 : f 1 = (2 : ℤ) • ((1 : ℤ), (0 : ZMod 2)) := by
      ext <;> simp [f]
    rw [hf1, TensorProduct.smul_tmul]
    have h2n : (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 := by
      ext
      · simp
      · change (2 : ℤ) • (1 : ZMod 2) = 0
        decide
    rw [h2n, TensorProduct.tmul_zero]
  exact hz_ne (hmap_inj (hz_zero.trans (map_zero _).symm))

end MO315869

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315869.main) := MO315869.disproof
