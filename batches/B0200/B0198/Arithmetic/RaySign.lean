module

public import B0198.Arithmetic.SupportIdeal

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def signValue (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

theorem signValue_add (x y : ZMod 2) : signValue (x + y) = signValue x * signValue y := by
  have he (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  rcases he x with rfl | rfl <;> rcases he y with rfl | rfl <;>
    simp [signValue, show (1 : ZMod 2) + 1 = 0 by decide]

theorem signValue_sq (x : ZMod 2) : signValue x ^ 2 = 1 := by
  unfold signValue
  split <;> norm_num

variable (m : IntegralIdeal K) (f : IntegralIdeal K → ZMod 2)
  (hf : ∀ I J, f (I * J) = f I + f J)

noncomputable def raySign (m : IntegralIdeal K) (f : IntegralIdeal K → ZMod 2)
    (hf : ∀ I J, f (I * J) = f I + f J) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if h : I ≠ 0 then
    if IsCoprime I m.val then signValue (f ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩) else 0
    else 0
  map_zero' := by simp
  map_one' := by
    have h1 : f 1 = 0 := by simpa using hf 1 1
    rw [dite_eq_left one_ne_zero, ite_eq_left isCoprime_one_left]
    change signValue (f 1) = _
    simp [h1, signValue]
  map_mul' := by
    intro I J
    by_cases hi : I = 0
    · simp [hi]
    by_cases hj : J = 0
    · simp [hj]
    rw [dite_eq_left (mul_ne_zero hi hj), dite_eq_left hi, dite_eq_left hj]
    let A : IntegralIdeal K := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
    let B : IntegralIdeal K := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
    have he : IsCoprime (I * J) m.val ↔ IsCoprime I m.val ∧ IsCoprime J m.val :=
      ⟨fun h => ⟨h.of_mul_left_left, h.of_mul_left_right⟩, fun h => h.1.mul_left h.2⟩
    rw [he]
    by_cases hI : IsCoprime I m.val
    · by_cases hJ : IsCoprime J m.val
      · rw [ite_eq_left ⟨hI, hJ⟩, ite_eq_left hI, ite_eq_left hJ]
        change signValue (f (A * B)) = signValue (f A) * signValue (f B)
        rw [hf, signValue_add]
      · simp [hJ]
    · simp [hI]

theorem raySign_apply (I : IntegralIdeal K) :
    raySign m f hf I.val = if IsCoprime I.val m.val then signValue (f I) else 0 := by
  simp only [raySign, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    dite_eq_left (nonZeroDivisors.coe_ne_zero I)]

noncomputable def signCharacter (hf : ∀ I J, f (I * J) = f I + f J)
    (hp : ∀ (x : 𝓞 K) (hx : x ≠ 0), x - 1 ∈ m.val →
      (∀ σ : K →+* ℝ, 0 < σ x.val) → f (principalIdeal x hx) = 0) : RayCharacter K where
  modulus := m
  value := raySign m f hf
  norm_eq I h := by
    rw [raySign_apply, ite_eq_left h, signValue]
    split <;> simp
  vanishes I h := by rw [raySign_apply, ite_eq_right h]
  principal x hx hm hs := by
    have hc : IsCoprime (principalIdeal x hx).val m.val := Ideal.isCoprime_iff_exists.mpr
      ⟨x, Ideal.subset_span (by simp), -(x - 1), m.val.neg_mem hm, by ring⟩
    change raySign m f hf (principalIdeal x hx).val = _
    rw [raySign_apply, ite_eq_left hc, hp x hx hm hs]
    simp [signValue]

end B0198.Arithmetic
