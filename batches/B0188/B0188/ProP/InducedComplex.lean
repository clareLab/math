module

public import B0188.ProP.ExpandedAction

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

abbrev inducedSpace := PiTensorProduct R (fun _ : G ⧸ H => P.expandedSpace n)

def inducedAction : G →* Module.End R (P.inducedSpace n) :=
  tensorInduction H (P.expandedAction n)

omit [CompactSpace G] in
theorem inducedAction_kernel (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H)
    (hU : P.U = subgroupIntersection H U) (g : G) (hg : g ∈ U) :
    P.inducedAction n g = 1 := by
  refine tensorInduction_kernel H _ U.toSubgroup hu (fun x hx => ?_) g hg
  apply P.expandedAction_eq_one
  rw [hU]
  exact hx

def quotientAction (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H)
    (hU : P.U = subgroupIntersection H U) :
    GroupQuotient U →* Module.End R (P.inducedSpace n) :=
  QuotientGroup.lift U.toSubgroup (P.inducedAction n)
    (fun g hg => P.inducedAction_kernel n U hu hU g hg)

omit [CompactSpace G] in
theorem inducedAction_refinement {Q : Presentation D} (h : Refinement P Q) (g : G) :
    PiTensorProduct.map (fun _ : G ⧸ H => h.expandedMap n) ∘ₗ Q.inducedAction n g =
    P.inducedAction n g ∘ₗ PiTensorProduct.map (fun _ : G ⧸ H => h.expandedMap n) :=
  tensorInduction_map H _ _ _ (h.expandedMap_action n) g

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] [NeZero n]

omit [CompactSpace G] in
theorem inducedAction_differential (g : G) :
    tensorDifferential (G ⧸ H) (P.expandedDifferential n) ∘ₗ P.inducedAction n g =
    P.inducedAction n g ∘ₗ tensorDifferential (G ⧸ H) (P.expandedDifferential n) :=
  tensorInduction_differential H _ _ (P.expandedAction_differential n) g

theorem exists_induced_refinement [CharP R p] (hn : p = n + 1)
    (hf : Continuous (t.comp f)) (ht : Continuous t) (hG : IsProPGroup p G)
    (U : OpenNormalSubgroup G) :
    ∃ (V : OpenNormalSubgroup G) (Q : Presentation D) (h : Refinement P Q),
      V ≤ U ∧ Q.U = subgroupIntersection H V ∧
      ∀ (r : ℕ) (x : Q.inducedSpace n),
        (tensorDifferential (G ⧸ H) (Q.expandedDifferential n) ^ (r + 1)) x = 0 →
        PiTensorProduct.map (fun _ : G ⧸ H => P.expandedProjection Q n) x = 0 →
        PiTensorProduct.map (fun _ : G ⧸ H => h.expandedMap n) x ∈
          LinearMap.range (tensorDifferential (G ⧸ H) (P.expandedDifferential n) ^ (n - r)) := by
  let S := {L : OpenNormalSubgroup H | ∃ V ≤ U, L = subgroupIntersection H V}
  have hs : ∀ L, ∃ M ∈ S, M ≤ L := by
    intro L
    obtain ⟨W, hw⟩ := IsProPGroup.subgroup_basis H hG L (L.isOpen.mem_nhds (one_mem L))
    refine ⟨subgroupIntersection H (W ⊓ U), ⟨_, inf_le_right, rfl⟩, ?_⟩
    exact (subgroupIntersection_mono H inf_le_left).trans hw
  obtain ⟨Q, h, ⟨V, hv, hV⟩, hh⟩ := P.exists_tensor_refinement (G ⧸ H) hn hf ht S hs
  exact ⟨V, Q, h, hv, hV, hh⟩

end FoxDerivatives.Presentation

end B0188
