module

public import B0079.Network.Subdivision
public import B0079.Graph.Cover

@[expose] public section

namespace B0079

open B0073

namespace Subdivision

variable {N : Network} {L : ℕ}

theorem segTail_ne_segHead (hL : 1 ≤ L) (σ : Segment N L) : segTail N L σ ≠ segHead N L σ := by
  obtain ⟨b, r⟩ := σ
  unfold segTail segHead
  by_cases h0 : r.val = 0
  · rw [dite_eq_left h0, dite_eq_left (by omega : r.val < L)]
    cases b <;> simp [start]
  · rw [dite_eq_right h0]
    by_cases hL' : r.val < L
    · rw [dite_eq_left hL']
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
      omega
    · rw [dite_eq_right hL']
      cases b <;> simp [finish]

theorem segHead_ne_leaf (σ : Segment N L) (i : N.S) : segHead N L σ ≠ .inr (.inr i) := by
  obtain ⟨b, r⟩ := σ
  unfold segHead
  split_ifs
  · simp
  · cases b <;> simp [finish]

theorem segTail_eq_leaf_iff (σ : Segment N L) (i : N.S) :
    segTail N L σ = .inr (.inr i) ↔ σ = (.inr i, 0) := by
  obtain ⟨b, r⟩ := σ
  unfold segTail
  constructor
  · intro h
    by_cases h0 : r.val = 0
    · rw [dite_eq_left h0] at h
      cases b with
      | inl e => simp [start] at h
      | inr s =>
        simp only [start, Sum.inr.injEq] at h
        rw [h]
        exact Prod.ext rfl (Fin.ext (by simp [h0]))
    · rw [dite_eq_right h0] at h
      simp at h
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [start]

theorem collapse_segHead (σ : Segment N L) : collapse N L (segHead N L σ) = segHead N L σ := by
  obtain ⟨b, r⟩ := σ
  unfold segHead
  split_ifs
  · rfl
  · cases b <;> rfl

end Subdivision

namespace Amplification

open Subdivision

variable {N₀ : Network} {L : ℕ} {Nin : Network} {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]

abbrev Left (Nin : Network) (Q : Type) := Nin.S × Q

abbrev Right (N₀ : Network) (L : ℕ) (Q : Type) := Segment N₀ L × Q

abbrev Joint (N₀ : Network) (L : ℕ) (Nin : Network) (Q : Type) := Left Nin Q × Segment N₀ L

abbrev Vtx (N₀ : Network) (L : ℕ) (Nin : Network) (Q : Type) :=
  (Left Nin Q × Vertex N₀ L) ⊕ (Right N₀ L Q × Nin.V)

abbrev Edge (N₀ : Network) (L : ℕ) (Nin : Network) (Q : Type) :=
  (Right N₀ L Q × Nin.E) ⊕ (Joint N₀ L Nin Q × Bool)

def jointRight (g : Nin.S × Segment N₀ L → Q) (ω : Joint N₀ L Nin Q) : Right N₀ L Q :=
  (ω.2, ω.1.2 * g (ω.1.1, ω.2))

def edgeEnds (g : Nin.S × Segment N₀ L → Q) :
    Edge N₀ L Nin Q → Vtx N₀ L Nin Q × Vtx N₀ L Nin Q
  | .inl (w, f) => (.inr (w, (Nin.ends f).1), .inr (w, (Nin.ends f).2))
  | .inr (ω, true) => (.inl (ω.1, segTail N₀ L ω.2), .inr (jointRight g ω, Nin.src ω.1.1))
  | .inr (ω, false) => (.inr (jointRight g ω, Nin.snk ω.1.1), .inl (ω.1, segHead N₀ L ω.2))

instance instDecidableEqVertex : DecidableEq (Vertex N₀ L) := inferInstance

instance instDecidableEqVtx : DecidableEq (Vtx N₀ L Nin Q) :=
  @instDecidableEqSum _ _
    (@instDecidableEqProd _ _ (@instDecidableEqProd _ _ (Network.decEqS Nin) inferInstance)
      instDecidableEqVertex)
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq (Right N₀ L Q)) (Network.decEqV Nin))

instance instDecidableEqSegment : DecidableEq (Segment N₀ L) := inferInstance

instance instDecidableEqEdge : DecidableEq (Edge N₀ L Nin Q) :=
  @instDecidableEqSum _ _
    (@instDecidableEqProd _ _ (@instDecidableEqProd _ _ instDecidableEqSegment inferInstance)
      (Network.decEqE Nin))
    (@instDecidableEqProd _ _ (@instDecidableEqProd _ _
      (@instDecidableEqProd _ _ (Network.decEqS Nin) inferInstance) instDecidableEqSegment)
      inferInstance)

instance instFintypeSegment : Fintype (Segment N₀ L) := inferInstance

instance instFintypeVertex : Fintype (Vertex N₀ L) := inferInstance

instance instDecidableEqJoint : DecidableEq (Joint N₀ L Nin Q) :=
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ (Network.decEqS Nin) inferInstance)
    instDecidableEqSegment

instance instFintypeJoint : Fintype (Joint N₀ L Nin Q) :=
  @instFintypeProd _ _ (@instFintypeProd _ _ (Network.fintypeS Nin) inferInstance)
    instFintypeSegment

instance instDecidableEqRight : DecidableEq (Right N₀ L Q) :=
  @instDecidableEqProd _ _ instDecidableEqSegment inferInstance

instance instFintypeRight : Fintype (Right N₀ L Q) :=
  @instFintypeProd _ _ instFintypeSegment inferInstance

instance instDecidableEqSide : DecidableEq (Left Nin Q ⊕ Right N₀ L Q) :=
  @instDecidableEqSum _ _ (@instDecidableEqProd _ _ (Network.decEqS Nin) inferInstance)
    instDecidableEqRight

instance instFintypeSide : Fintype (Left Nin Q ⊕ Right N₀ L Q) :=
  @instFintypeSum _ _ (@instFintypeProd _ _ (Network.fintypeS Nin) inferInstance)
    instFintypeRight

abbrev network (g : Nin.S × Segment N₀ L → Q) : Network where
  V := Vtx N₀ L Nin Q
  E := Edge N₀ L Nin Q
  S := Left Nin Q × N₀.S
  ends := edgeEnds g
  cap _ := 1
  src s := .inl (s.1, .inr (.inr s.2))
  snk s := .inl (s.1, .inl (N₀.snk s.2))

theorem isSimple (hL : 1 ≤ L) (hin : Nin.IsSimple) (g : Nin.S × Segment N₀ L → Q) :
    (network g).IsSimple := by
  refine ⟨fun e => ?_, fun e f h => ?_⟩
  · change Edge N₀ L Nin Q at e
    rcases e with ⟨w, f⟩ | ⟨ω, _ | _⟩
    · simpa [network, edgeEnds] using hin.1 f
    · simp [network, edgeEnds]
    · simp [network, edgeEnds]
  · change Edge N₀ L Nin Q at e f
    simp only [network] at h
    rcases e with ⟨w, e⟩ | ⟨⟨u, σ⟩, _ | _⟩ <;> rcases f with ⟨w', f⟩ | ⟨⟨u', σ'⟩, _ | _⟩ <;>
      simp only [edgeEnds, jointRight, Prod.mk.injEq, Prod.swap_prod_mk, Sum.inr.injEq,
        Sum.inl.injEq, reduceCtorEq, false_and, and_false, or_false, false_or] at h
    · obtain ⟨⟨rfl, h1⟩, -, h2⟩ | ⟨⟨rfl, h1⟩, -, h2⟩ := h
      · rw [hin.2 e f (Or.inl (Prod.ext h1 h2))]
      · rw [hin.2 e f (Or.inr (Prod.ext h1 h2))]
    all_goals first
      | (refine congrArg Sum.inr (Prod.ext (Prod.ext ?_ ?_) rfl) <;> tauto)
      | (exfalso
         have h1 : σ = σ' := by tauto
         subst h1
         have h2 : segTail N₀ L σ = segHead N₀ L σ ∨ segHead N₀ L σ = segTail N₀ L σ := by
           tauto
         rcases h2 with h2 | h2
         · exact segTail_ne_segHead hL σ h2
         · exact segTail_ne_segHead hL σ h2.symm)

end Amplification

end B0079
