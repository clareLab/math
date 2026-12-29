module

public import B0188.ProP.FoxComplex

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R
local notation "π" => quotientEvaluation R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

local notation "Y" => kernelDifference R b
local notation "z" => sectionDifference R t

namespace Presentation

variable {D} (P : Presentation D)

abbrev augmentation (R : Type u) [Field R] (U : OpenNormalSubgroup G) :=
  mapDomainAlgHom R R (1 : GroupQuotient U →* Unit)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker] in
theorem augmentation_groupElement (U : OpenNormalSubgroup G) (g : G) :
    augmentation R U (π U (groupElement R g)) = 1 := by
  rw [quotientEvaluation_groupElement, augmentation, mapDomainAlgHom_apply, mapDomain_single]
  rfl

theorem augmentation_boundary (a : A) (d : X → A) :
    augmentation R P.U (π P.U (P.boundary a d)) = 0 := by
  simp only [boundary, sectionDifference, kernelDifference, map_add, map_sum, map_mul, map_sub,
    map_one, augmentation_groupElement, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

theorem exists_mul_sectionDifference (ht : Continuous t) (x : A) :
    let ψ := mapDomainAlgHom R R (1 : Unit →* GroupQuotient P.U)
    ∃ a : A, π P.U (D.proj x) = π P.U (a * z) + ψ (augmentation R P.U (π P.U x)) := by
  intro ψ
  refine completedGroupAlgebra_induction
    (fun y => ∃ a : A, π P.U (D.proj y) = π P.U (a * z) +
      ψ (augmentation R P.U (π P.U y))) ?_ ⟨0, by simp⟩ ?_ ?_ ?_ x
  · obtain ⟨V, hv⟩ := D.continuous_proj P.U
    refine ⟨V ⊓ P.U, fun u v e ⟨a, ha⟩ => ⟨a, ?_⟩⟩
    have hh : π P.U (D.proj u) = π P.U (D.proj v) :=
      hv u v (quotientEvaluation_eq_of_le inf_le_left e)
    rw [← hh, ← quotientEvaluation_eq_of_le inf_le_right e, ha]
  · intro g
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr
      (padic_section_mem_zpowers t ht P.U (f g))
    let l := groupElement R (t (Multiplicative.ofAdd 1))
    refine ⟨∑ i ∈ Finset.range n, l ^ i, ?_⟩
    rw [D.proj_apply, augmentation_groupElement, map_one, sectionDifference, geom_sum_mul l n,
      map_sub, map_pow, map_one, sub_add_cancel, quotientEvaluation_groupElement]
    unfold l
    rw [quotientEvaluation_groupElement, single_pow, one_pow]
    exact congrArg (fun y => single y (1 : R)) hn.symm
  · rintro x y ⟨a, ha⟩ ⟨c, hc⟩
    refine ⟨a + c, ?_⟩
    simp only [map_add, ha, hc, add_mul]
    abel
  · rintro r y ⟨a, ha⟩
    refine ⟨r • a, ?_⟩
    rw [map_smul, map_smul, ha, smul_add, smul_mul_assoc, map_smul, map_smul, map_smul,
      map_smul]

theorem exists_boundary (ht : Continuous t) (x : A)
    (hx : augmentation R P.U (π P.U x) = 0) :
    ∃ (a : A) (d : X → A), π P.U (P.boundary a d) = π P.U x := by
  obtain ⟨a, ha⟩ := P.exists_mul_sectionDifference ht x
  rw [hx, map_zero, add_zero] at ha
  refine ⟨a, fun i => D.deriv i x, ?_⟩
  have hh := D.expansion P.U P.I P.generators x
  rw [map_add, ha] at hh
  rw [boundary, map_add]
  exact hh.symm

end Presentation

end FoxDerivatives

end B0188
