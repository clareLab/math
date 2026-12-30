module

public import B0194.Rank.InvariantRows
public import B0194.Rank.ProjectedRelations
public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

variable {M D H : Type*} [Group M] [DivisionRing D] [Group H] {V : Subgroup M}
  (φ : MonoidAlgebra ℂ M →+* D) (c : M) (i : H →* V)

def conjugateInclusion (V : Subgroup M) (c : M) : V →* M :=
  (MulAut.conj c⁻¹).toMonoidHom.comp V.subtype

theorem conjugateInclusion_mul (t : V) :
    t.val * c = c * conjugateInclusion V c t := by
  change _ = c * (c⁻¹ * t.val * (c⁻¹)⁻¹)
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]

theorem mapDomain_conjugateInclusion (z : MonoidAlgebra ℂ V) :
    φ (MonoidAlgebra.mapDomain V.subtype z) * φ (MonoidAlgebra.single c 1) =
      φ (MonoidAlgebra.single c 1) * φ (MonoidAlgebra.mapDomain (conjugateInclusion V c) z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z w hz hw =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, map_add,
      add_mul, mul_add, hz, hw]
  | single t x =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, ← map_mul, ← map_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    exact congrArg (fun g => φ (MonoidAlgebra.single g x)) (conjugateInclusion_mul c t)

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (hi : Function.Injective i)
  (he : ∀ m n (A : Mat (MonoidAlgebra ℂ M) m n), vnRank A = rowRank (A.map φ))
  (hc : ∀ t : V, Commute t.val c ↔ t ∈ i.range)

include hc he in
theorem rowRelations_stable
    (A : Matrix ι κ (MonoidAlgebra ℂ V)) (B : Matrix ι μ (MonoidAlgebra ℂ V))
    (W : InvariantSubspace κ H) (hw : induced hi W = projectedKernel A B) :
    let ψ := φ.comp (MonoidAlgebra.mapDomainRingHom ℂ V.subtype)
    ∀ v ∈ rowRelations (A.map ψ) (B.map ψ),
      (fun j => v j * φ (MonoidAlgebra.single c 1)) ∈ rowRelations (A.map ψ) (B.map ψ) := by
  let f := V.subtype
  let g := conjugateInclusion V c
  have hf : Function.Injective f := V.subtype_injective
  have hg : Function.Injective g := (MulAut.conj c⁻¹).injective.comp hf
  have heq : f.comp i = g.comp i := by
    refine MonoidHom.ext fun t => ?_
    have ht := (hc (i t)).mpr ⟨t, rfl⟩
    exact mul_left_cancel (ht.eq.symm.trans (conjugateInclusion_mul c (i t)))
  have hh : induced hf (projectedKernel A B) = induced hg (projectedKernel A B) := by
    rw [← hw, induced_induced, induced_induced]
    exact induced_congr _ _ heq W
  rw [induced_projectedKernel, induced_projectedKernel,
    projectedKernel_eq_iff_rowRelations φ he] at hh
  dsimp only
  intro v hv
  apply hh.ge
  exact rowRelations_mul_right _ _ _ _ _ (fun a b => mapDomain_conjugateInclusion φ c (A a b))
    (fun a b => mapDomain_conjugateInclusion φ c (B a b)) hv

end B0194
