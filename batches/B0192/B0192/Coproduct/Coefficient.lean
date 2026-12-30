module

public import B0192.Coproduct.Length

@[expose] public section

noncomputable section

namespace B0192.LeftBasis

universe u

open Finsupp

variable {E D W S : Type u} [Ring E] [Ring D] {f : E →+* D}
  (β : LeftBasis f) (σ : W ≃ S × Option β.B)

theorem coordEquiv_of_vanishing (v : W →₀ E) (s : S)
    (h : ∀ t, v (σ.symm (s, some t)) = 0) :
    β.coordEquiv σ v s = f (v (σ.symm (s, none))) := by
  apply β.repr.injective
  ext o
  have he : β.repr (β.coordEquiv σ v s) o = v (σ.symm (s, o)) := by
    simp [coordEquiv, Finsupp.domCongr, Finsupp.equivMapDomain_apply]
  rw [he, ← mul_one (f _), β.repr_mul, β.repr_one, smul_single, smul_eq_mul, mul_one]
  cases o with
  | none => simp
  | some t => simp [h]

theorem coordEquiv_sum_act {κ : Type*} [Fintype κ] (a : κ → D) (v : κ → W →₀ E) (s : S)
    (h : ∀ i t, v i (σ.symm (s, some t)) = 0) :
    β.coordEquiv σ (∑ i, β.actHom σ (a i) (v i)) s =
      ∑ i, a i * f (v i (σ.symm (s, none))) := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [actHom_apply, act_apply, AddEquiv.apply_symm_apply, mapRange_apply,
    coordEquiv_of_vanishing _ _ _ _ (h i)]

end B0192.LeftBasis
