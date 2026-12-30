module

public import B0192.Descent.Uniqueness
public import B0192.Descent.Transversal
public import B0192.GraphRing.UniversalProperty

@[expose] public section

namespace B0192

universe u

variable {D S : Type*} [DivisionRing D] [Ring S]

theorem exists_additive_extension {F : Subfield D} {ι : Type*} [Fintype ι]
    {v : ι → D} (hv : LinearIndependent F v) (hs : Submodule.span F (Set.range v) = ⊤)
    (ρ : F →+* S) (w : ι → S) :
    ∃ T : D →+ S, ∀ (c : F) (a : ι), T (c.val * v a) = ρ c * w a := by
  classical
  let b := Module.Basis.mk hv (le_of_eq hs.symm)
  let t (x : D) := ∑ a, ρ (b.repr x a) * w a
  have hadd : ∀ x y, t (x + y) = t x + t y := by
    intro x y
    simp only [t, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  refine ⟨AddMonoidHom.mk' t hadd, fun c a => ?_⟩
  have hb : b a = v a := Module.Basis.mk_apply _ _ _
  change t (c • v a) = _
  rw [← hb]
  unfold t
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem map_mul_of_division_generators [IsDedekindFiniteMonoid S] (T : D →+ S)
    (h1 : T 1 = 1) {A : Set D} (hs : Subfield.closure A = ⊤)
    (hm : ∀ x ∈ A, ∀ y, T (y * x) = T y * T x) :
    ∀ x y, T (x * y) = T x * T y := by
  intro x y
  have hy : y ∈ Subfield.closure A := by rw [hs]; exact Subfield.mem_top _
  induction hy using Subfield.closure_induction generalizing x with
  | mem a ha => exact hm a ha x
  | one => simp [h1]
  | add a c _ _ ha hc => rw [mul_add, map_add, ha, hc, map_add, mul_add]
  | neg a _ ha => rw [mul_neg, map_neg, ha, map_neg, mul_neg]
  | mul a c _ _ ha hc => rw [← mul_assoc, hc, ha, hc a, mul_assoc]
  | inv a _ ha =>
    by_cases h0 : a = 0
    · simp [h0]
    have hp : T a⁻¹ * T a = 1 := by rw [← ha, inv_mul_cancel₀ h0, h1]
    have hh := ha (x * a⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ h0, mul_one] at hh
    conv_rhs => rw [hh, mul_assoc, mul_eq_one_comm.mp hp, mul_one]

end B0192
