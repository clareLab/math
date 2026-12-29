module

public import B0188.ProP.FoxDifferentials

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

namespace Presentation

variable {D} (P : Presentation D)

structure Refinement (P Q : Presentation D) : Prop where
  le : Q.U ≤ P.U
  generators : P.I ⊆ Q.I
  relations : P.J ⊆ Q.J

namespace Refinement

variable {P Q : Presentation D} (h : Refinement P Q)

local notation "B" => MonoidAlgebra R (GroupQuotient P.U)
local notation "C" => MonoidAlgebra R (GroupQuotient Q.U)

def one : (Option Q.I → C) →ₗ[R] (Option P.I → B) :=
  LinearMap.pi fun i => (quotientAlgebraMap R h.le).toLinearMap ∘ₗ
    LinearMap.proj (Option.map (fun x : P.I => (⟨x.val, h.generators x.property⟩ : Q.I)) i)

def two : (Q.J → C) →ₗ[R] (P.J → B) :=
  LinearMap.pi fun i => (quotientAlgebraMap R h.le).toLinearMap ∘ₗ
    LinearMap.proj (⟨i.val, h.relations i.property⟩ : Q.J)

theorem one_coordinatesOne (a : A) (d : X → A) :
    h.one (Q.coordinatesOne a d) = P.coordinatesOne a d := by
  funext i
  cases i with
  | none => exact quotientEvaluation_compatible R h.le a
  | some i => exact quotientEvaluation_compatible R h.le (d i.val)

theorem two_coordinatesTwo (c : X → A) :
    h.two (Q.coordinatesTwo c) = P.coordinatesTwo c :=
  funext fun j => quotientEvaluation_compatible R h.le (c j.val)

theorem one_smul (a : C) (x : Option Q.I → C) :
    h.one (a • x) = quotientAlgebraMap R h.le a • h.one x := by
  funext i
  cases i <;> exact map_mul (quotientAlgebraMap R h.le) a _

theorem two_smul (a : C) (x : Q.J → C) :
    h.two (a • x) = quotientAlgebraMap R h.le a • h.two x := by
  funext j
  exact map_mul (quotientAlgebraMap R h.le) a _

theorem differentialOne_comm (x : Option Q.I → C) :
    quotientAlgebraMap R h.le (Q.differentialOne x) = P.differentialOne (h.one x) := by
  obtain ⟨a, d, rfl⟩ := Q.exists_coordinatesOne x
  rw [h.one_coordinatesOne, Q.differentialOne_apply, P.differentialOne_apply,
    quotientEvaluation_compatible, P.boundary_congr Q h.generators]

theorem differentialTwo_comm (x : Q.J → C) :
    h.one (Q.differentialTwo x) = P.differentialTwo (h.two x) := by
  obtain ⟨c, rfl⟩ := Q.exists_coordinatesTwo x
  rw [h.two_coordinatesTwo, Q.differentialTwo_apply, P.differentialTwo_apply,
    h.one_coordinatesOne]
  funext i
  cases i with
  | none => exact P.firstComponent_eq Q h.relations c
  | some i => exact P.secondComponent_congr Q h.relations c i.val i.property

end Refinement

theorem exists_homology_zero [CharP R p] (hf : Continuous (t.comp f)) (ht : Continuous t)
    (S : Set (OpenNormalSubgroup G)) (hS : ∀ W, ∃ U ∈ S, U ≤ W) :
    ∃ (Q : Presentation D) (h : Refinement P Q), Q.U ∈ S ∧
      (∀ x ∈ LinearMap.ker Q.differentialOne, h.one x ∈ LinearMap.range P.differentialTwo) ∧
      (∀ x ∈ LinearMap.ker Q.differentialTwo, h.two x = 0) := by
  obtain ⟨Q, hq, hu, hi, hj, h₁, h₂⟩ := P.exists_presentation_refinement hf ht S hS
  let h : Refinement P Q := ⟨hu, hi, hj⟩
  refine ⟨Q, h, hq, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, d, rfl⟩ := Q.exists_coordinatesOne x
    rw [LinearMap.mem_ker, Q.differentialOne_apply] at hx
    obtain ⟨c, ha, hd⟩ := h₁ a d hx
    refine ⟨P.coordinatesTwo c, ?_⟩
    rw [P.differentialTwo_apply, h.one_coordinatesOne]
    funext i
    cases i with
    | none => exact ha
    | some i => exact hd i.val i.property
  · intro x hx
    obtain ⟨c, rfl⟩ := Q.exists_coordinatesTwo x
    rw [LinearMap.mem_ker, Q.differentialTwo_apply] at hx
    rw [h.two_coordinatesTwo]
    exact funext fun j => h₂ c (congrFun hx none) j.val j.property

end Presentation

end FoxDerivatives

end B0188
