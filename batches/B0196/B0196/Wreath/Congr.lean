module

public import B0196.Wreath.Lift

@[expose] public section

namespace B0196

open Statements

noncomputable section

namespace restrictedWreath

variable {A B : Type*} [Group A] [Group B]

def congr (e : A ≃* B) : restrictedWreath A ≃* restrictedWreath B where
  toFun g := ⟨⟨e ∘ (g : A ≀ᵣ Multiplicative ℤ).left, (g : A ≀ᵣ Multiplicative ℤ).right⟩,
    g.2.subset fun x hx => by simpa [Function.mem_mulSupport] using hx⟩
  invFun g := ⟨⟨e.symm ∘ (g : B ≀ᵣ Multiplicative ℤ).left, (g : B ≀ᵣ Multiplicative ℤ).right⟩,
    g.2.subset fun x hx => by simpa [Function.mem_mulSupport] using hx⟩
  left_inv g := by
    ext x
    · simp
    · rfl
  right_inv g := by
    ext x
    · simp
    · rfl
  map_mul' g h := by
    ext x
    · simp
    · rfl

@[simp]
theorem congr_left (e : A ≃* B) (g : restrictedWreath A) :
    ((congr e g : restrictedWreath B) : B ≀ᵣ Multiplicative ℤ).left =
      e ∘ (g : A ≀ᵣ Multiplicative ℤ).left := rfl

@[simp]
theorem congr_right (e : A ≃* B) (g : restrictedWreath A) :
    ((congr e g : restrictedWreath B) : B ≀ᵣ Multiplicative ℤ).right =
      (g : A ≀ᵣ Multiplicative ℤ).right := rfl

theorem congr_single (e : A ≃* B) (k : Multiplicative ℤ) (a : A) :
    congr e (single k a) = single k (e a) := by
  ext x
  · by_cases hx : x = k
    · subst hx
      simp
    · simp [Pi.mulSingle_eq_of_ne hx]
  · rfl

theorem congr_shiftHom (e : A ≃* B) (q : Multiplicative ℤ) :
    congr e (shiftHom q) = shiftHom q := by
  ext x
  · simp
  · rfl

def equivOfSubsingleton [Subsingleton A] : restrictedWreath A ≃* Multiplicative ℤ where
  toFun g := (g : A ≀ᵣ Multiplicative ℤ).right
  invFun := shiftHom
  left_inv g := by
    ext x
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end restrictedWreath

end

end B0196
