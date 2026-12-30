module

public import B0194.Groups.MatrixDistance
public import B0194.Groups.ProjectiveStabilizers

@[expose] public noncomputable section

namespace B0194.ProjectiveGeneralLinearGroupTwo

open Matrix MixedDeterminant Multiplicative

variable {k : Type*} [Field k] {R : Subring k}

theorem coefficient_eq_of_projection_eq {A B : GeneralLinearGroup (Fin 2) k}
    (h : projection k A = projection k B) (i j r t : Fin 2) :
    coefficient A i j r t = coefficient B i j r t := by
  obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center _)).mp h
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  simp only [coefficient, _root_.mul_inv_rev, ← map_inv, Units.val_mul,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_assoc, ← mul_assoc (u : k), Units.mul_inv, one_mul]

def restrictEntries (A : GeneralLinearGroup (Fin 2) k) (h : A ∈ entriesSubgroup R) :
    GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j => ⟨A.val i j, h.1 i j⟩
  inv := Matrix.of fun i j => ⟨(A⁻¹).val i j, h.2 i j⟩
  val_inv := by
    ext i j
    have he := Matrix.ext_iff.mpr A.val_inv i j
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using he
  inv_val := by
    ext i j
    have he := Matrix.ext_iff.mpr A.inv_val i j
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using he

theorem map_coefficient (A : GeneralLinearGroup (Fin 2) R) (i j r t : Fin 2) :
    R.subtype (coefficient A i j r t) =
      coefficient (GeneralLinearGroup.map R.subtype A) i j r t := by
  rw [coefficient, coefficient, map_mul, ← map_inv]
  rfl

variable {L : Subgroup (ProjectiveGeneralLinearGroupTwo k)}

theorem finite_stabilizers_of_valuations
    (f : L → GeneralLinearGroup (Fin 2) k) (hf : ∀ a, projection k (f a) = a.val)
    (hr : ∀ a, f a ∈ entriesSubgroup R)
    {n : ℕ} (v : Fin n → Valuation R (WithZero (Multiplicative ℤ)))
    (hs : ∀ b : Fin n → WithZero (Multiplicative ℤ), {z : R | ∀ i, v i z ≤ b i}.Finite) :
    HasFiniteStabilizerImages (MonoidHom.id L) := by
  classical
  let F := fun a => restrictEntries (f a) (hr a)
  have he (a : L) : GeneralLinearGroup.map R.subtype (F a) = f a := Units.ext rfl
  have hc (a b : L) (i j r t : Fin 2) : coefficient ((F a)⁻¹ * F b) i j r t =
      coefficient (F (a⁻¹ * b)) i j r t := by
    apply R.subtype_injective
    rw [map_coefficient, map_coefficient, map_mul, map_inv, he, he, he]
    apply coefficient_eq_of_projection_eq
    rw [map_mul, map_inv, hf, hf, hf]
    rfl
  choose T hT using fun i => exists_tree_of_coefficients (v i) F hc
  refine ⟨n, T, ?_⟩
  intro M hm
  choose x hx using hm
  choose b hb using fun i => hT i (x i)
  rw [Subgroup.map_id]
  refine finite_of_conjugation_entries f hf M
    ((hs (fun i => ↑(ofAdd (b i)))).image R.subtype) ?_
  intro a ha i j r t
  refine ⟨coefficient (F a) i r t j, fun l => hb l a (hx l ha) i r t j, ?_⟩
  rw [map_coefficient, he]
  rfl

end B0194.ProjectiveGeneralLinearGroupTwo
