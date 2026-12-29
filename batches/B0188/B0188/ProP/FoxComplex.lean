module

public import B0188.ProP.FoxRelations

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

structure Presentation (D : FoxDerivatives f t he hp hG b) where
  U : OpenNormalSubgroup G
  V : OpenNormalSubgroup G
  I : Finset X
  J : Finset X
  le : V ≤ U
  subset : I ⊆ J
  generators : ∀ i, (b.generators i).val ∉ U → i ∈ I
  relations : ∀ j, (b.generators j).val ∉ V → j ∈ J
  deriv : ∀ i ∈ I, ∀ a c : A, π V a = π V c → π U (D.deriv i a) = π U (D.deriv i c)

theorem exists_presentation (U : OpenNormalSubgroup G) (I J : Finset X) :
    ∃ P : Presentation D, P.U = U ∧ I ⊆ P.I ∧ J ⊆ P.J := by
  classical
  let indices := fun W => (b.converges (subgroupIntersection f.ker W)).toFinset
  obtain ⟨V, hv, hd⟩ := D.exists_deriv_quotient U (I ∪ indices U)
  refine ⟨⟨U, V, I ∪ indices U, I ∪ indices U ∪ J ∪ indices V, hv, ?_, ?_, ?_, hd⟩,
    rfl, Finset.subset_union_left, ?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · intro i hi
    apply Finset.mem_union_right
    unfold indices
    rw [Set.Finite.mem_toFinset]
    exact hi
  · intro i hi
    apply Finset.mem_union_right
    unfold indices
    rw [Set.Finite.mem_toFinset]
    exact hi
  · exact Finset.subset_union_right.trans Finset.subset_union_left

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker] in
theorem kernelDifference_eq_zero (U : OpenNormalSubgroup G) (i : X)
    (hi : (b.generators i).val ∈ U) : π U (Y i) = 0 := by
  have heq : QuotientGroup.mk' U.toSubgroup (b.generators i).val = 1 :=
    by rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]; exact hi
  rw [kernelDifference, map_sub, quotientEvaluation_groupElement, heq, ← one_def,
    map_one, sub_self]

namespace Presentation

variable {D} (P : Presentation D)

def boundary (a : A) (d : X → A) : A := a * z + ∑ i ∈ P.I, d i * Y i

def firstComponent (c : X → A) : A := ∑ j ∈ P.J, c j * Y j

def secondComponent (c : X → A) (i : X) : A :=
  -(∑ j ∈ P.J, c j * D.deriv i (Y j * z))

theorem secondComponent_eq (c : X → A) (i : X) :
    P.secondComponent c i = -D.deriv i (P.firstComponent c * z) := by
  rw [secondComponent, firstComponent, D.deriv_kernelSum_mul]

theorem boundary_eq_zero (c : X → A) :
    π P.U (P.boundary (P.firstComponent c) (P.secondComponent c)) = 0 := by
  have hx := D.expansion P.U P.I P.generators (P.firstComponent c * z)
  rw [D.proj_mul, firstComponent, D.proj_kernelSum, zero_mul, zero_add] at hx
  rw [boundary, map_add, firstComponent, hx, ← map_add]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_zero, map_zero]
  intro i _
  rw [secondComponent_eq]
  change D.deriv i (P.firstComponent c * z) * Y i + -D.deriv i (P.firstComponent c * z) * Y i = 0
  rw [← add_mul, add_neg_cancel, zero_mul]

theorem kernelSum_eq (I : Finset X) (hi : P.I ⊆ I) (c : X → A) :
    π P.U (∑ i ∈ I, c i * Y i) = π P.U (∑ i ∈ P.I, c i * Y i) := by
  rw [map_sum, map_sum]
  refine (Finset.sum_subset hi fun i _ h => ?_).symm
  have hmem := not_not.mp (mt (P.generators i) h)
  rw [map_mul, kernelDifference_eq_zero P.U i hmem, mul_zero]

theorem firstComponent_eq (Q : Presentation D) (hj : P.J ⊆ Q.J) (c : X → A) :
    π P.U (Q.firstComponent c) = π P.U (P.firstComponent c) :=
  (P.kernelSum_eq Q.J (P.subset.trans hj) c).trans (P.kernelSum_eq P.J P.subset c).symm

theorem secondComponent_congr (Q : Presentation D) (hj : P.J ⊆ Q.J) (c : X → A)
    (i : X) (hi : i ∈ P.I) :
    π P.U (Q.secondComponent c i) = π P.U (P.secondComponent c i) := by
  rw [Q.secondComponent_eq, P.secondComponent_eq, map_neg, map_neg]
  apply congrArg Neg.neg
  apply P.deriv i hi
  rw [map_mul, map_mul, firstComponent, firstComponent, map_sum, map_sum]
  congr 1
  refine (Finset.sum_subset hj fun j _ h => ?_).symm
  have hmem := not_not.mp (mt (P.relations j) h)
  rw [map_mul, kernelDifference_eq_zero P.V j hmem, mul_zero]

theorem boundary_congr (Q : Presentation D) (hi : P.I ⊆ Q.I) (a : A) (d : X → A) :
    π P.U (Q.boundary a d) = π P.U (P.boundary a d) := by
  rw [boundary, boundary, map_add, map_add, P.kernelSum_eq Q.I hi]

end Presentation

end FoxDerivatives

end B0188
