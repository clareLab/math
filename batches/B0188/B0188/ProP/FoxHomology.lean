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

theorem exists_refinement [CharP R p] (hf : Continuous (t.comp f)) (ht : Continuous t) :
    ∃ W : OpenNormalSubgroup G, W ≤ P.U ∧
      (∀ (Q : Presentation D), Q.U ≤ W → P.I ⊆ Q.I → ∀ (a : A) (d : X → A),
        π Q.U (Q.boundary a d) = 0 →
          π P.U (P.firstComponent (fun i => D.deriv i a)) = π P.U a ∧
          ∀ i ∈ P.I, π P.U (P.secondComponent (fun j => D.deriv j a) i) = π P.U (d i)) ∧
      (∀ (Q : Presentation D), Q.U ≤ W → P.J ⊆ Q.J → ∀ c : X → A,
        π Q.U (Q.firstComponent c) = 0 → ∀ j ∈ P.J, π P.U (c j) = 0) := by
  obtain ⟨L, hl, hproj⟩ := D.exists_proj_quotient hf ht P.V
  obtain ⟨M, _, hder⟩ := D.exists_deriv_quotient P.U P.J
  refine ⟨L ⊓ M, inf_le_left.trans (hl.trans P.le), ?_, ?_⟩
  · intro Q hQ hI a d hc
    have e : π L (Q.boundary a d) = 0 := by
      rw [← quotientEvaluation_compatible R (hQ.trans inf_le_left), hc, map_zero]
    have ha := hproj a _ (D.proj_kernelSum Q.I d) e
    have hsum : π P.V (P.firstComponent (fun j => D.deriv j a)) = π P.V a := by
      have hh := D.expansion P.V P.J P.relations a
      rw [map_add, ha, zero_add] at hh
      exact hh.symm
    refine ⟨quotientEvaluation_eq_of_le P.le hsum, fun i hi => ?_⟩
    have hd := P.deriv i hi (Q.boundary a d) 0 (by
      rw [← quotientEvaluation_compatible R hl, e, map_zero, map_zero])
    rw [boundary, map_add, D.deriv_kernelSum Q.I d i (hI hi), map_add, map_zero,
      map_zero] at hd
    rw [P.secondComponent_eq, map_neg, P.deriv i hi _ (a * z) (by rw [map_mul, hsum, map_mul])]
    exact (eq_neg_of_add_eq_zero_right hd).symm
  · intro Q hQ hJ c hc j hj
    have hd := hder j hj (Q.firstComponent c) 0 (by
      rw [← quotientEvaluation_compatible R (hQ.trans inf_le_right), hc, map_zero, map_zero])
    rw [firstComponent, D.deriv_kernelSum Q.J c j (hJ hj), map_zero, map_zero] at hd
    exact hd

theorem exists_presentation_refinement [CharP R p] (hf : Continuous (t.comp f))
    (ht : Continuous t)
    (S : Set (OpenNormalSubgroup G)) (hS : ∀ W, ∃ U ∈ S, U ≤ W) :
    ∃ Q : Presentation D, Q.U ∈ S ∧ Q.U ≤ P.U ∧ P.I ⊆ Q.I ∧ P.J ⊆ Q.J ∧
      (∀ (a : A) (d : X → A), π Q.U (Q.boundary a d) = 0 →
        ∃ c : X → A, π P.U (P.firstComponent c) = π P.U a ∧
          ∀ i ∈ P.I, π P.U (P.secondComponent c i) = π P.U (d i)) ∧
      (∀ c : X → A, π Q.U (Q.firstComponent c) = 0 → ∀ j ∈ P.J, π P.U (c j) = 0) := by
  obtain ⟨W, hw, h₁, h₂⟩ := P.exists_refinement hf ht
  obtain ⟨U, hu, hle⟩ := hS W
  obtain ⟨Q, hq, hi, hj⟩ := D.exists_presentation U P.I P.J
  have h : Q.U ≤ W := hq.le.trans hle
  exact ⟨Q, hq.symm ▸ hu, h.trans hw, hi, hj,
    fun a d hc => ⟨_, h₁ Q h hi a d hc⟩, h₂ Q h hj⟩

end Presentation

end FoxDerivatives

end B0188
