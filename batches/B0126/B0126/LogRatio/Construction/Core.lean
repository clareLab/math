module

public import B0073.Code.Contraction
public import B0126.LogRatio.Construction.Properties

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
abbrev CoreEdge : Type := CoreBaseEdge p k ⊕ (PathIndex p k × Fin (pathLength k))

variable (p k) in
def edgeOfCore : CoreEdge p k → Edge p k
  | .inl x => .inl x
  | .inr y => .inr (.inl y)

variable (p k) in
def coreEdge : Edge p k → Option (CoreEdge p k)
  | .inl x => some (.inl x)
  | .inr (.inl y) => some (.inr y)
  | .inr (.inr _) => none

variable (p k) in
def coreVertex : Vertex p k → Vertex p k
  | .inl x => .inl x
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl y)) => .inr (.inr (.inl y))
  | .inr (.inr (.inr (d, b))) => .inl (if b then earlyEnd p k d else lateEnd p k d)

variable (p k) in
def coreNetwork : Network where
  V := Vertex p k
  E := CoreEdge p k
  S := Demand p k
  ends e := edgeEnds p k (edgeOfCore p k e)
  cap _ := 1
  src d := .inl (earlyEnd p k d)
  snk d := .inl (lateEnd p k d)

theorem coreVertex_pathVertex (π : PathIndex p k) (t : ℕ) :
    coreVertex p k (pathVertex p k π t) = pathVertex p k π t := by
  unfold pathVertex
  split_ifs <;> rfl

theorem coreEdge_eq_some_iff (e : Edge p k) (e' : CoreEdge p k) :
    coreEdge p k e = some e' ↔ e = edgeOfCore p k e' := by
  rcases e with x | y | z <;> rcases e' with x' | y' <;>
    simp [coreEdge, edgeOfCore]

theorem achievesRate_core {K : Type*} [Field K] {m n : ℕ}
    (h : (network p k).AchievesRate K m n) : (coreNetwork p k).AchievesRate K m n := by
  obtain ⟨C, hC, hload⟩ := h
  refine ⟨C.flatMap (Network.contractTransmission (N' := coreNetwork p k) (coreEdge p k)),
    Network.isLinearCode_contract (ψ := coreVertex p k) (fun e e' he => ?_) (fun e he => ?_)
      (fun _ => rfl) (fun _ => rfl) hC, fun e' => ?_⟩
  · have he' := (coreEdge_eq_some_iff e e').mp he
    subst he'
    rcases e' with x | ⟨π, t⟩
    · rfl
    · show (pathVertex p k π t, pathVertex p k π (t + 1)) =
        (coreVertex p k (pathVertex p k π t), coreVertex p k (pathVertex p k π (t + 1)))
      rw [coreVertex_pathVertex, coreVertex_pathVertex]
  · rcases e with x | y | ⟨d, b⟩
    · exact absurd he (by simp [coreEdge])
    · exact absurd he (by simp [coreEdge])
    · cases b <;> rfl
  · exact (le_of_eq (Network.load_contract (N := network p k) (N' := coreNetwork p k)
      (φ := coreEdge p k) (edgeOfCore p k) coreEdge_eq_some_iff C e')).trans (hload _)

theorem card_coreEdge :
    Fintype.card (coreNetwork p k).E =
      Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k := by
  show Fintype.card (CoreEdge p k) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

end

end Construction

end B0126.LogRatio
