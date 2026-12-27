module

public import B0064.Spectral.Projection
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

namespace B0064

open B0040 TensorProduct

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem nontrivial_tensorProduct [Nontrivial A] [Nontrivial B] : Nontrivial (A ⊗[ℂ] B) :=
  (Algebra.TensorProduct.includeLeft_injective (R := ℂ) (S := ℂ) (A := A) (B := B)
    (algebraMap ℂ B).injective).nontrivial

noncomputable def blockElement (p : ℕ) (D : A) (β : ℕ → B) : A ⊗[ℂ] B :=
  ∑ k ∈ Finset.range p, spectralIdempotent p (ω p) D k ⊗ₜ[ℂ] β k

variable {p : ℕ} {D : A}

theorem blockElement_congr {β β' : ℕ → B} (h : ∀ k < p, β k = β' k) :
    blockElement p D β = blockElement p D β' :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

theorem blockElement_mul (hp : 0 < p) (hD : D ^ p = 1) (β β' : ℕ → B) :
    blockElement p D β * blockElement p D β' = blockElement p D (β * β') := by
  rw [blockElement, blockElement, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have e : ∀ l ∈ Finset.range p, (spectralIdempotent p (ω p) D k ⊗ₜ[ℂ] β k) *
      (spectralIdempotent p (ω p) D l ⊗ₜ[ℂ] β' l) =
      if k = l then spectralIdempotent p (ω p) D k ⊗ₜ[ℂ] (β k * β' k) else 0 := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [Algebra.TensorProduct.tmul_mul_tmul, spectralIdempotent_mul hp (ω_prim hp) hD hk hl]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hkl, ite_eq_right hkl, TensorProduct.zero_tmul]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq (Finset.range p) k,
    ite_eq_left (Finset.mem_range.mpr hk), Pi.mul_apply]

theorem blockElement_one (hp : 0 < p) : blockElement p D (1 : ℕ → B) = 1 := by
  simp only [blockElement, Pi.one_apply]
  rw [← TensorProduct.sum_tmul, sum_spectralIdempotent hp (ω_prim hp),
    Algebra.TensorProduct.one_def]

noncomputable def blockHom (hp : 0 < p) (hD : D ^ p = 1) : (ℕ → B) →* A ⊗[ℂ] B where
  toFun := blockElement p D
  map_one' := blockElement_one hp
  map_mul' β β' := (blockElement_mul hp hD β β').symm

theorem blockHom_apply (hp : 0 < p) (hD : D ^ p = 1) (β : ℕ → B) :
    blockHom hp hD β = blockElement p D β := rfl

theorem blockElement_pow (hp : 0 < p) (hD : D ^ p = 1) (β : ℕ → B) (N : ℕ) :
    blockElement p D β ^ N = blockElement p D (β ^ N) := by
  rw [← blockHom_apply hp hD, ← map_pow, blockHom_apply]

theorem blockElement_algebraMap (c : ℕ → ℂ) :
    blockElement p D (fun k => algebraMap ℂ B (c k)) =
      Algebra.TensorProduct.includeLeft (S := ℂ) (spectralSum p (ω p) D c) := by
  rw [Algebra.TensorProduct.includeLeft_apply, spectralSum, TensorProduct.sum_tmul, blockElement]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem commute_includeLeft_blockElement {a : A} (ha : Commute a D) (β : ℕ → B) :
    Commute (Algebra.TensorProduct.includeLeft (S := ℂ) a : A ⊗[ℂ] B) (blockElement p D β) := by
  rw [Algebra.TensorProduct.includeLeft_apply]
  refine Commute.sum_right _ _ _ fun k _ => ?_
  show _ * _ = _ * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    (commute_spectralIdempotent ha k).eq]

theorem commute_blockElement (hp : 0 < p) (hD : D ^ p = 1) {β β' : ℕ → B}
    (h : ∀ k < p, Commute (β k) (β' k)) : Commute (blockElement p D β) (blockElement p D β') := by
  show _ * _ = _ * _
  rw [blockElement_mul hp hD, blockElement_mul hp hD]
  exact blockElement_congr fun k hk => (h k hk).eq

end B0064
