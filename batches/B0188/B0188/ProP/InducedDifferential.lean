module

public import B0188.ProP.InducedProjection
public import B0188.LinearAlgebra.GradedTransition

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
  {t : Multiplicative ℤ_[p] →* H} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
  {D : FoxDerivatives f t he hp hH b}

namespace FoxDerivatives.Presentation

variable (P : Presentation D) (n : ℕ)


variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] [NeZero n] [CharP R p]
  (hn : p = n + 1) (ht : Continuous t)

def inducedDifferential (hn : p = n + 1) (ht : Continuous t) :
    GradedDifferential R n R (P.inducedSpace n) where
  proj := (P.expandedGrading n).projection (G ⧸ H)
  d := tensorDifferential (G ⧸ H) (P.expandedDifferential n)
  aug := P.tensorAugmentation n (G ⧸ H)
  bound := Fintype.card (G ⧸ H) * (n + 1)
  idem := (P.expandedGrading n).projection_idem
  bounded m hm := (P.expandedGrading n).projection_zero m hm
  nilpotent := (congrArg (fun j : ℕ =>
    tensorDifferential (G ⧸ H) (P.expandedDifferential n) ^ j) hn.symm).trans
      (P.tensorDifferential_eq_zero (G ⧸ H) hn)
  lower := P.tensorProjection_pow n (G ⧸ H)
  bottom := P.differential_tensorProjection_zero n (G ⧸ H)
  aug_d := P.tensorAugmentation_differential n (G ⧸ H) ht
  onto z := by
    obtain ⟨x, hx, he⟩ := P.exists_projection_unit n
    exact ⟨z • x, by rw [map_smul, hx], by rw [map_smul, he, smul_eq_mul, mul_one]⟩

namespace Refinement

variable {P Q : Presentation D} (h : Refinement P Q)

def inducedTransition (hn : p = n + 1) (ht : Continuous t) :
    (Q.inducedDifferential n hn ht).Transition (P.inducedDifferential n hn ht) where
  map := PiTensorProduct.map fun _ : G ⧸ H => h.expandedMap n
  comm x := (LinearMap.congr_fun (h.tensorDifferential_comm (n := n) (G ⧸ H)) x).symm
  projection m x := (P.tensorProjection_map n (G ⧸ H) h m x).symm
  augmentation := P.tensorAugmentation_refinement n (G ⧸ H) h

end Refinement

theorem exists_vanishing_transition (hf : Continuous (t.comp f)) (hG : IsProPGroup p G)
    (U : OpenNormalSubgroup G) :
    ∃ (V : OpenNormalSubgroup G) (Q : Presentation D) (h : Refinement P Q),
      V ≤ U ∧ Q.U = subgroupIntersection H V ∧ (h.inducedTransition n hn ht).Vanishes := by
  obtain ⟨V, Q, h, hv, hq, hh⟩ := P.exists_induced_refinement n hn hf ht hG U
  refine ⟨V, Q, h, hv, hq, ?_⟩
  rintro m (_ | r) ha _ x hx hd he
  · exact absurd ha (Nat.lt_irrefl _)
  have hz : PiTensorProduct.map (fun _ : G ⧸ H => P.expandedProjection Q n) x = 0 := by
    by_cases hm : m = 0
    · exact P.tensorProjection_eq_zero n (G ⧸ H) Q x (he hm)
    rw [← hx]
    exact P.expandedProjection_tensorProjection n (G ⧸ H) Q (Nat.pos_of_ne_zero hm) x
  rw [Nat.succ_sub_succ_eq_sub]
  exact hh r x hd hz

end FoxDerivatives.Presentation

end B0188
