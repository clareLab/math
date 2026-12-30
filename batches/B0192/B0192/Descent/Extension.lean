module

public import B0192.Propositions
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

namespace B0192

variable {D E : Type*} [DivisionRing D] [DivisionRing E]

theorem exists_addMonoidHom_of_basis {F : Subfield D} {ι : Type*} [Fintype ι]
    {v : ι → D} (hv : LinearIndependent F v) (hs : Submodule.span F (Set.range v) = ⊤)
    (ρ : F →+* E) (w : ι → E) :
    ∃ T : D →+ E, ∀ (c : F) (a : ι), T (c.val * v a) = ρ c * w a := by
  classical
  have he : ∀ x : D, ∃ f : ι → F, ∑ a, f a • v a = x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (by rw [hs]; exact Submodule.mem_top)
  choose c hc using he
  let t (x : D) := ∑ a, ρ (c x a) * w a
  have hadd : ∀ x y, t (x + y) = t x + t y := by
    intro x y
    have e : ∀ a, c (x + y) a = c x a + c y a :=
      (Fintype.linearIndependent_iffₛ.1 hv) _ (fun a => c x a + c y a) (by
        simp only [add_smul, Finset.sum_add_distrib, hc])
    simp only [t, e, map_add, add_mul, Finset.sum_add_distrib]
  refine ⟨AddMonoidHom.mk' t hadd, fun b a => ?_⟩
  have e : ∀ k, c (b.val * v a) k = if k = a then b else 0 :=
    (Fintype.linearIndependent_iffₛ.1 hv) _ (fun k => if k = a then b else 0) (by
      rw [hc, Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]; rfl
      · intro k _ hka
        simp [hka]
      · simp)
  change t (b.val * v a) = _
  unfold t
  rw [Finset.sum_eq_single a]
  · rw [e, ite_eq_left rfl]
  · intro k _ hka
    simp [e, hka]
  · simp

theorem map_mul_of_generators (T : D →+ E) (h1 : T 1 = 1) {S : Set D}
    (hs : Subfield.closure S = ⊤) (hm : ∀ x ∈ S, ∀ y, T (y * x) = T y * T x) :
    ∀ x y, T (x * y) = T x * T y := by
  have h : ∀ a ∈ Subfield.closure S, ∀ b, T (b * a) = T b * T a := by
    intro a ha
    induction ha using Subfield.closure_induction with
    | mem a ha => exact hm a ha
    | one => simp [h1]
    | add a c _ _ ha hc => intro b; rw [mul_add, map_add, ha, hc, map_add, mul_add]
    | neg a _ ha => intro b; rw [mul_neg, map_neg, ha, map_neg, mul_neg]
    | mul a c _ _ ha hc => intro b; rw [← mul_assoc, hc, ha, hc a, mul_assoc]
    | inv a _ ha =>
      intro b
      by_cases h0 : a = 0
      · simp [h0]
      have hp : T a⁻¹ * T a = 1 := by rw [← ha, inv_mul_cancel₀ h0, h1]
      apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hp)
      rw [← ha, mul_assoc, inv_mul_cancel₀ h0, mul_one, mul_assoc, hp, mul_one]
  exact fun x y => h y (by rw [hs]; exact Subfield.mem_top _) x

end B0192
