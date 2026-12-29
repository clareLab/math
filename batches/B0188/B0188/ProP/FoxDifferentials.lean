module

public import B0188.ProP.FoxAugmentation
public import B0188.ProP.FoxHomology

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

local notation "B" => MonoidAlgebra R (GroupQuotient P.U)

def differentialOne : (Option P.I → B) →ₗ[B] B where
  toFun x := x none * π P.U z + ∑ i : P.I, x (some i) * π P.U (Y i.val)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

def differentialTwo : (P.J → B) →ₗ[B] (Option P.I → B) where
  toFun x
    | none => ∑ j : P.J, x j * π P.U (Y j.val)
    | some i => -(∑ j : P.J, x j * π P.U (D.deriv i.val (Y j.val * z)))
  map_add' x y := by
    funext l
    cases l <;> simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
  map_smul' a x := by
    funext l
    cases l <;>
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum, mul_assoc]

def coordinatesOne (a : A) (d : X → A) : Option P.I → B
  | none => π P.U a
  | some i => π P.U (d i.val)

def coordinatesTwo (c : X → A) : P.J → B := fun j => π P.U (c j.val)

theorem differentialOne_apply (a : A) (d : X → A) :
    P.differentialOne (P.coordinatesOne a d) = π P.U (P.boundary a d) := by
  change π P.U a * π P.U z + (∑ i : P.I, π P.U (d i.val) * π P.U (Y i.val)) = _
  simp only [boundary, map_add, map_sum, map_mul]
  exact congrArg (_ + ·) (Finset.sum_attach P.I (fun i => π P.U (d i) * π P.U (Y i)))

theorem differentialTwo_apply (c : X → A) :
    P.differentialTwo (P.coordinatesTwo c) =
      P.coordinatesOne (P.firstComponent c) (P.secondComponent c) := by
  funext l
  cases l with
  | none =>
    change (∑ j : P.J, π P.U (c j.val) * π P.U (Y j.val)) = π P.U (P.firstComponent c)
    simp only [firstComponent, map_sum, map_mul]
    exact Finset.sum_attach P.J (fun j => π P.U (c j) * π P.U (Y j))
  | some i =>
    change -(∑ j : P.J, π P.U (c j.val) * π P.U (D.deriv i.val (Y j.val * z))) =
      π P.U (P.secondComponent c i.val)
    simp only [secondComponent, map_neg, map_sum, map_mul]
    exact congrArg Neg.neg (Finset.sum_attach P.J
      (fun j => π P.U (c j) * π P.U (D.deriv i.val (Y j * z))))

theorem exists_coordinates (x : B) : ∃ a : A, π P.U a = x := by
  choose r hr using QuotientGroup.mk'_surjective P.U.toSubgroup
  refine ⟨∑ g ∈ x.coeff.support, x.coeff g • groupElement R (r g), ?_⟩
  simp only [map_sum, map_smul, quotientEvaluation_groupElement, hr]
  exact (eq_sum_smul_single x).symm

theorem exists_coordinatesOne (x : Option P.I → B) :
    ∃ (a : A) (d : X → A), P.coordinatesOne a d = x := by
  classical
  choose y hy using fun i => P.exists_coordinates (x i)
  refine ⟨y none, fun i => if h : i ∈ P.I then y (some ⟨i, h⟩) else 0, ?_⟩
  funext i
  cases i with
  | none => exact hy none
  | some i => simp only [coordinatesOne, dite_eq_left i.property, hy]

theorem exists_coordinatesTwo (x : P.J → B) :
    ∃ c : X → A, P.coordinatesTwo c = x := by
  classical
  choose y hy using fun j => P.exists_coordinates (x j)
  refine ⟨fun j => if h : j ∈ P.J then y ⟨j, h⟩ else 0, ?_⟩
  funext j
  simp only [coordinatesTwo, dite_eq_left j.property, hy]

theorem differentialOne_differentialTwo (c : P.J → B) :
    P.differentialOne (P.differentialTwo c) = 0 := by
  obtain ⟨c, rfl⟩ := P.exists_coordinatesTwo c
  rw [P.differentialTwo_apply, P.differentialOne_apply, P.boundary_eq_zero]

theorem mem_range_differentialOne_iff (ht : Continuous t) (x : B) :
    x ∈ LinearMap.range P.differentialOne ↔ augmentation R P.U x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, d, rfl⟩ := P.exists_coordinatesOne y
    rw [P.differentialOne_apply, P.augmentation_boundary]
  · obtain ⟨a, rfl⟩ := P.exists_coordinates x
    intro ha
    obtain ⟨l, d, h⟩ := P.exists_boundary ht a ha
    exact ⟨P.coordinatesOne l d, (P.differentialOne_apply l d).trans h⟩

end Presentation

end FoxDerivatives

end B0188
