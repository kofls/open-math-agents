import OMAStatements.S_mo_105026

open OMA.S_mo_105026

namespace Mo105026Disproof

inductive S4
  | zero
  | b
  | a
  | one
  deriving DecidableEq

def S4.add : S4 → S4 → S4
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .a, _ => .a
  | _, .a => .a
  | .b, .b => .b

def S4.mul : S4 → S4 → S4
  | .one, y => y
  | x, .one => x
  | _, _ => .zero

instance : Zero S4 := ⟨.zero⟩
instance : One S4 := ⟨.one⟩
instance : Add S4 := ⟨S4.add⟩
instance : Mul S4 := ⟨S4.mul⟩

instance : Nontrivial S4 := ⟨⟨.zero, .one, by decide⟩⟩

instance : CommSemiring S4 where
  add := S4.add
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  zero := .zero
  zero_add := by intro x; cases x <;> rfl
  add_zero := by intro x; cases x <;> rfl
  nsmul := nsmulRec
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  mul := S4.mul
  left_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  right_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_mul := by intro x; cases x <;> rfl
  mul_zero := by intro x; cases x <;> rfl
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one := .one
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  mul_comm := by intro x y; cases x <;> cases y <;> rfl

lemma prime_subtractive (P : Ideal S4) (hP : P.IsPrime) : IsSubtractive P := by
  have hone : S4.one ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have ha : S4.a ∈ P := by
    have h0 : S4.a * S4.a ∈ P := P.zero_mem
    exact (hP.mem_or_mem h0).elim id id
  have hb : S4.b ∈ P := by
    have h0 : S4.b * S4.b ∈ P := P.zero_mem
    exact (hP.mem_or_mem h0).elim id id
  intro x y hxy _
  cases y with
  | zero => exact P.zero_mem
  | b => exact hb
  | a => exact ha
  | one =>
    have h1 : x + S4.one = S4.one := by cases x <;> rfl
    rw [h1] at hxy
    exact False.elim (hone hxy)

def badIdeal : Ideal S4 where
  carrier := {x | x = S4.zero ∨ x = S4.a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [S4.add, HAdd.hAdd, Add.add]
  smul_mem' := by
    rintro c x (rfl | rfl) <;> cases c <;> simp [smul_eq_mul, S4.mul, HMul.hMul, Mul.mul]

lemma not_subtractive_badIdeal : ¬ IsSubtractive badIdeal := by
  intro h
  have hba : S4.a + S4.b ∈ badIdeal := Or.inr rfl
  have ha : S4.a ∈ badIdeal := Or.inr rfl
  have hb : S4.b ∈ badIdeal := h S4.a S4.b hba ha
  rcases hb with h | h <;> cases h

end Mo105026Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105026.main) := by
  intro h
  exact Mo105026Disproof.not_subtractive_badIdeal
    (h Mo105026Disproof.S4 Mo105026Disproof.prime_subtractive Mo105026Disproof.badIdeal)
