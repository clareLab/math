module

public import B0079.Code.Valid
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {F J J' : Type*} [Field F] [DecidableEq J] [DecidableEq J']

def relabelTransmission (σ : J ≃ J') (t : N.Transmission F J) : N.Transmission F J' :=
  ⟨t.edge, t.forward, t.codingVector ∘ σ.symm⟩

theorem funLeft_symm_single (σ : J ≃ J') (j : J) :
    LinearMap.funLeft F F σ.symm (Pi.single j 1) = Pi.single (σ j) 1 := by
  funext x
  simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

theorem relabel_mem_knowledge {owner : J → N.S} {owner' : J' → N.S} (σ : J ≃ J')
    (hσ : ∀ j, owner' (σ j) = owner j) {l : List (N.Transmission F J)} {v : N.V}
    {x : J → F} (hx : x ∈ N.knowledge owner l v) :
    x ∘ σ.symm ∈ N.knowledge owner' (l.map (relabelTransmission σ)) v := by
  refine B0079.Network.map_mem_knowledge (LinearMap.funLeft F F σ.symm) (fun j hj => ?_)
    (fun t ht htv => ?_) hx
  · rw [funLeft_symm_single]
    exact Submodule.subset_span (Or.inl ⟨σ j, by rw [hσ, hj], rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨relabelTransmission σ t, List.mem_map_of_mem ht, htv, rfl⟩)

theorem isLinearCode_relabel {owner : J → N.S} {owner' : J' → N.S} (σ : J ≃ J')
    (hσ : ∀ j, owner' (σ j) = owner j) {C : List (N.Transmission F J)}
    (hC : N.IsLinearCode owner C) :
    N.IsLinearCode owner' (C.map (relabelTransmission σ)) := by
  refine B0079.Network.isLinearCode_of_validAfter
    (B0079.Network.ValidAfter.map _ fun l₁ t l₂ h => ?_) fun j' => ?_
  · rw [List.nil_append]
    exact relabel_mem_knowledge σ hσ (hC.1 l₁ t l₂ h)
  · have h := relabel_mem_knowledge σ hσ (hC.2 (σ.symm j'))
    have h1 : (Pi.single (σ.symm j') 1 : J → F) ∘ σ.symm = Pi.single j' 1 := by
      have := funLeft_symm_single (F := F) σ (σ.symm j')
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [h1, ← hσ, Equiv.apply_symm_apply] at h
    exact h

omit [Field F] [DecidableEq J] [DecidableEq J'] in
theorem load_relabel (σ : J ≃ J') (C : List (N.Transmission F J)) (e : N.E) :
    N.load (C.map (relabelTransmission σ)) e = N.load C e := by
  unfold load
  rw [List.countP_map]
  rfl

end Network

end B0126
