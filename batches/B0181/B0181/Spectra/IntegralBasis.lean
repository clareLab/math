module

public import B0181.Spectra.Exchange
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Module DifferencePolynomial

variable {A K : Type} [CommRing A] [Field K] {m : ℕ} (b : Basis (Fin m) ℤ A)

def coordinatePolynomial (z : A) : DifferencePolynomial m 1 :=
  sumList (fun i => mul (const (b.repr z i)) (var i)) Finset.univ.toList

def coordinateMap (x : Fin m → K) : A →ₗ[ℤ] K := b.constr ℤ x

theorem coordinateMap_apply (x : Fin m → K) (i : Fin m) : coordinateMap b x (b i) = x i :=
  b.constr_basis ℤ x i

theorem eval_coordinatePolynomial (σ : Fin 1 → K ≃+* K) (x : Fin m → K) (z : A) :
    (coordinatePolynomial b z).eval σ x = coordinateMap b x z := by
  rw [coordinatePolynomial, eval_sumList, Finset.sum_map_toList]
  conv_rhs => rw [← b.sum_repr z, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval, eval, eval, map_smul,
    coordinateMap_apply, zsmul_eq_mul]

theorem eq_of_eq_basis {f g : A →+ K} (h : ∀ i, f (b i) = g (b i)) (z : A) : f z = g z := by
  rw [← b.sum_repr z, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, h]

theorem coordinateMap_hom (φ : A →+* K) (z : A) :
    coordinateMap b (φ ∘ b) z = φ z :=
  eq_of_eq_basis b (f := (coordinateMap b (φ ∘ b)).toAddMonoidHom) (g := φ.toAddMonoidHom)
    (coordinateMap_apply b _) z

def ringEquations (u : A →+* A) : List (DifferencePolynomial m 1) :=
  add (coordinatePolynomial b 1) (const (-1)) ::
    ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun t =>
      add (coordinatePolynomial b (b t.1 * b t.2)) (neg (mul (var t.1) (var t.2)))) ++
    (Finset.univ.toList.map fun i =>
      add (coordinatePolynomial b (u (b i))) (neg (apply 0 (var i))))

theorem eval_ringEquations (u : A →+* A) (σ : Fin 1 → K ≃+* K) (x : Fin m → K) :
    (∀ f ∈ ringEquations b u, f.eval σ x = 0) ↔
      coordinateMap b x 1 = 1 ∧ (∀ i j, coordinateMap b x (b i * b j) = x i * x j) ∧
        ∀ i, coordinateMap b x (u (b i)) = σ 0 (x i) := by
  simp only [ringEquations, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  simp [eval, eval_coordinatePolynomial, ← sub_eq_add_neg, sub_eq_zero, and_assoc]

theorem map_mul_of_map_basis (x : Fin m → K)
    (h : ∀ i j, coordinateMap b x (b i * b j) = x i * x j) (z w : A) :
    coordinateMap b x (z * w) = coordinateMap b x z * coordinateMap b x w := by
  have he (i : Fin m) : coordinateMap b x (b i * w) = x i * coordinateMap b x w := by
    rw [← b.sum_repr w, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, h, map_smul, coordinateMap_apply, mul_smul_comm]
  rw [← b.sum_repr z, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, he, map_smul, coordinateMap_apply, smul_mul_assoc]

def endomorphismSpectrum (u : A →+* A) : Set ℕ :=
  {p | p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
    (φ : A →+* L) (σ : L ≃+* L), ∀ z, φ (u z) = σ (φ z)}

include b in
theorem isExistentialSpectrum_endomorphism (u : A →+* A) :
    IsExistentialSpectrum (endomorphismSpectrum u) := by
  refine ⟨⟨m, 1, ringEquations b u, []⟩, ?_⟩
  ext p
  rw [DifferenceSystem.mem_spectrum_mk]
  constructor
  · rintro ⟨hp, L, _, _, _, σ, x, he, -⟩
    obtain ⟨h₁, hm, hu⟩ := (eval_ringEquations b u σ x).mp he
    let φ : A →+* L :=
      { (coordinateMap b x).toAddMonoidHom with
        map_one' := h₁
        map_mul' := map_mul_of_map_basis b x hm }
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, φ, σ 0, ?_⟩
    apply eq_of_eq_basis b (f := (φ.comp u).toAddMonoidHom)
      (g := ((σ 0).toRingHom.comp φ).toAddMonoidHom)
    intro i
    change coordinateMap b x (u (b i)) = σ 0 (coordinateMap b x (b i))
    rw [hu, coordinateMap_apply]
  · rintro ⟨hp, L, _, _, _, φ, σ, hu⟩
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, fun _ => σ, φ ∘ b, ?_, by simp⟩
    rw [eval_ringEquations]
    simp [coordinateMap_hom, hu]

end B0181
