module

public import B0176.Series.Generation
public import B0176.Series.Equivalences
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

universe u v w z

variable {k : Type u} [Field k] {X : Type w} [Fintype X] {V : Type v} [AddCommGroup V]
  [Module k V] {E : Type z} [AddCommGroup E] [Module k E]
  (ψ : Series k X →+* Module.End k V) (hψ : ∀ a z, ψ (C a) z = a • z)
  (H : X → E →ₗ[k] V)

def triangularAction (f : Series k X) : Module.End k (V × E) :=
  LinearMap.prod ((ψ f ∘ₗ LinearMap.fst k V E) +
    ∑ x, ψ (rightQuotient x f) ∘ₗ H x ∘ₗ LinearMap.snd k V E)
    (f.coeff [] • LinearMap.snd k V E)

theorem triangularAction_apply (f : Series k X) (z : V × E) :
    triangularAction ψ H f z =
      (ψ f z.1 + ∑ x, ψ (rightQuotient x f) (H x z.2), f.coeff [] • z.2) := by
  simp [triangularAction]

omit [Fintype X] in
theorem rightQuotient_C (x : X) (a : k) : rightQuotient x (C a) = 0 := by
  ext w
  simp [coeff_rightQuotient, coeff_C]

include hψ in
theorem triangularAction_C (a : k) (z : V × E) :
    triangularAction ψ H (C a) z = a • z := by
  rw [triangularAction_apply]
  simp [rightQuotient_C, coeff_C, hψ]
  rfl

include hψ in
theorem triangularAction_mul (f g : Series k X) :
    triangularAction ψ H (f * g) = triangularAction ψ H f * triangularAction ψ H g := by
  refine LinearMap.ext fun z => ?_
  have he : (f * g).coeff [] = f.coeff [] * g.coeff [] := map_mul constantCoeff f g
  simp only [mul_apply_eq_comp, triangularAction_apply, rightQuotient_mul, map_add, map_mul, he,
    LinearMap.add_apply, Finset.sum_add_distrib, map_sum, map_smul, hψ, mul_smul, add_assoc]

def triangularExtension : Series k X →+* Module.End k (V × E) where
  toFun := triangularAction ψ H
  map_zero' := by
    refine LinearMap.ext fun z => ?_
    have h0 : ∀ x : X, rightQuotient x (0 : Series k X) = 0 := fun _ => rfl
    simp [triangularAction_apply, h0]
  map_one' := by
    refine LinearMap.ext fun z => ?_
    have h1 : (1 : Series k X) = C 1 := by
      ext w
      simp [coeff_C, coeff_one]
    rw [h1, triangularAction_C ψ hψ, one_smul]
    rfl
  map_add' f g := by
    refine LinearMap.ext fun z => ?_
    have ha : ∀ x, rightQuotient x (f + g) = rightQuotient x f + rightQuotient x g := fun _ =>
      rfl
    simp only [LinearMap.add_apply, triangularAction_apply, ha, map_add, coeff_add, add_smul,
      Finset.sum_add_distrib, Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_mul' := triangularAction_mul ψ hψ H

theorem triangularExtension_apply (f : Series k X) (z : V × E) :
    triangularExtension ψ hψ H f z =
      (ψ f z.1 + ∑ x, ψ (rightQuotient x f) (H x z.2), f.coeff [] • z.2) :=
  triangularAction_apply ψ H f z

theorem triangularExtension_zero (n : ℕ)
    (hn : ∀ f : Series k X, (∀ w : List X, w.length < n → f.coeff w = 0) → ψ f = 0)
    (f : Series k X) (hf : ∀ w : List X, w.length < n + 1 → f.coeff w = 0) :
    triangularExtension ψ hψ H f = 0 := by
  have he : ∀ x, ψ (rightQuotient x f) = 0 := fun x => hn _ fun w hw =>
    hf (w ++ [x]) (by simp [hw])
  refine LinearMap.ext fun z => ?_
  rw [triangularExtension_apply, hn f (fun w hw => hf w (by omega)), hf [] (by simp)]
  simp [he]

end B0183.Series
