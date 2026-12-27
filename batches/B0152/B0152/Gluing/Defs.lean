module

public import B0073.Statements.Main
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0152

open B0073

structure GluingData where
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  layer : I → Network
  hub : ∀ i, (layer i).V
  copies : I → ℕ
  sessions : ℕ
  base : I
  baseDemand : Fin sessions → Fin (copies base) × (layer base).S

attribute [instance] GluingData.fintypeI GluingData.decEqI

namespace GluingData

variable (G : GluingData)

abbrev Vertex : Type :=
  Unit ⊕ (Σ i, Fin (G.copies i) × {v : (G.layer i).V // v ≠ G.hub i}) ⊕ (Fin G.sessions × Bool)

abbrev Edge : Type :=
  (Σ i, Fin (G.copies i) × ((G.layer i).E ⊕ (G.layer i).S)) ⊕
    (Σ i, Fin G.sessions × Fin (G.copies i) × (G.layer i).S × Bool)

abbrev Stage : Type := ∀ i, Fin G.sessions → Option (Fin (G.copies i) × (G.layer i).S)

abbrev Assignment : Type :=
  ∀ i : {i // i ≠ G.base}, Fin G.sessions → Fin (G.copies i.1) × (G.layer i.1).S

abbrev CoreEdge : Type :=
  (Σ i, Fin (G.copies i) × (G.layer i).E) ⊕ ({i // i ≠ G.base} × Fin G.sessions × Bool)

variable {G}

def copy (i : G.I) (x : Fin (G.copies i)) (v : (G.layer i).V) : G.Vertex :=
  if h : v = G.hub i then .inl () else .inr (.inl ⟨i, x, ⟨v, h⟩⟩)

def leaf (m : Fin G.sessions) (b : Bool) : G.Vertex := .inr (.inr (m, b))

def baseSource (m : Fin G.sessions) : G.Vertex :=
  copy G.base (G.baseDemand m).1 ((G.layer G.base).src (G.baseDemand m).2)

def baseTarget (m : Fin G.sessions) : G.Vertex :=
  copy G.base (G.baseDemand m).1 ((G.layer G.base).snk (G.baseDemand m).2)

def edgeEnds : G.Edge → G.Vertex × G.Vertex
  | .inl ⟨i, x, a⟩ =>
    (copy i x ((G.layer i).augmentedEnds a).1, copy i x ((G.layer i).augmentedEnds a).2)
  | .inr ⟨i, m, x, d, true⟩ => (baseSource m, copy i x ((G.layer i).src d))
  | .inr ⟨i, m, x, d, false⟩ => (baseTarget m, copy i x ((G.layer i).snk d))

def IsPresent (τ : G.Stage) : G.Edge → Prop
  | .inl ⟨_, _, .inl _⟩ => True
  | .inl ⟨i, x, .inr d⟩ => ∀ m, τ i m ≠ some (x, d)
  | .inr ⟨i, m, x, d, _⟩ => τ i m = some (x, d)

def present (τ : G.Stage) : Set G.Edge := {s | IsPresent τ s}

def attachSource (σ : G.Assignment) (i : {i // i ≠ G.base}) (m : Fin G.sessions) : G.Vertex :=
  copy i.1 (σ i m).1 ((G.layer i.1).src (σ i m).2)

def attachTarget (σ : G.Assignment) (i : {i // i ≠ G.base}) (m : Fin G.sessions) : G.Vertex :=
  copy i.1 (σ i m).1 ((G.layer i.1).snk (σ i m).2)

def coreEnds (σ : G.Assignment) : G.CoreEdge → G.Vertex × G.Vertex
  | .inl ⟨i, x, e⟩ => (copy i x ((G.layer i).ends e).1, copy i x ((G.layer i).ends e).2)
  | .inr (i, m, true) => (baseSource m, attachSource σ i m)
  | .inr (i, m, false) => (baseTarget m, attachTarget σ i m)

variable (G) in
abbrev coreNetwork (σ : G.Assignment) : Network where
  V := G.Vertex
  E := G.CoreEdge
  S := Fin G.sessions
  ends := coreEnds σ
  cap _ := 1
  src := baseSource
  snk := baseTarget

def networkEnds (σ : G.Assignment) : G.CoreEdge ⊕ (Fin G.sessions × Bool) → G.Vertex × G.Vertex
  | .inl e => coreEnds σ e
  | .inr (m, true) => (leaf m true, baseSource m)
  | .inr (m, false) => (baseTarget m, leaf m false)

variable (G) in
abbrev network (σ : G.Assignment) : Network where
  V := G.Vertex
  E := G.CoreEdge ⊕ (Fin G.sessions × Bool)
  S := Fin G.sessions
  ends := networkEnds σ
  cap _ := 1
  src m := leaf m true
  snk m := leaf m false

def finalStage (σ : G.Assignment) : G.Stage :=
  fun i m => if h : i = G.base then none else some (σ ⟨i, h⟩ m)

def edgeOfCore (σ : G.Assignment) : G.CoreEdge ⊕ Fin G.sessions → G.Edge
  | .inl (.inl ⟨i, x, e⟩) => .inl ⟨i, x, .inl e⟩
  | .inl (.inr (i, m, b)) => .inr ⟨i.1, m, (σ i m).1, (σ i m).2, b⟩
  | .inr m => .inl ⟨G.base, (G.baseDemand m).1, .inr (G.baseDemand m).2⟩

theorem copy_hub (i : G.I) (x : Fin (G.copies i)) : copy i x (G.hub i) = .inl () := by
  simp [copy]

theorem copy_of_ne {i : G.I} (x : Fin (G.copies i)) {v : (G.layer i).V} (h : v ≠ G.hub i) :
    copy i x v = .inr (.inl ⟨i, x, ⟨v, h⟩⟩) := by
  simp [copy, h]

theorem copy_eq_hub_iff {i : G.I} {x : Fin (G.copies i)} {v : (G.layer i).V} :
    copy i x v = .inl () ↔ v = G.hub i := by
  by_cases h : v = G.hub i
  · simp [copy, h]
  · simp [copy, h]

theorem copy_ne_leaf (i : G.I) (x : Fin (G.copies i)) (v : (G.layer i).V) (m : Fin G.sessions)
    (b : Bool) : copy i x v ≠ leaf m b := by
  unfold copy leaf
  split_ifs <;> simp

theorem eq_of_copy_eq {i i' : G.I} {x : Fin (G.copies i)} {x' : Fin (G.copies i')}
    {v : (G.layer i).V} {v' : (G.layer i').V} (hv : v ≠ G.hub i)
    (h : copy i x v = copy i' x' v') : i = i' := by
  by_cases hv' : v' = G.hub i'
  · rw [copy_of_ne x hv, hv', copy_hub] at h
    simp at h
  · rw [copy_of_ne x hv, copy_of_ne x' hv'] at h
    simp only [Sum.inr.injEq, Sum.inl.injEq] at h
    exact (Sigma.mk.inj_iff.1 h).1

theorem copy_inj {i : G.I} {x x' : Fin (G.copies i)} {v v' : (G.layer i).V} (hv : v ≠ G.hub i)
    (h : copy i x v = copy i x' v') : x = x' ∧ v = v' := by
  by_cases hv' : v' = G.hub i
  · rw [copy_of_ne x hv, hv', copy_hub] at h
    simp at h
  · rw [copy_of_ne x hv, copy_of_ne x' hv'] at h
    simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      Prod.mk.injEq, Subtype.mk.injEq] at h
    exact h

theorem copy_injective (i : G.I) (x : Fin (G.copies i)) : Function.Injective (copy i x) := by
  intro v v' h
  by_cases hv : v = G.hub i
  · have h' := h
    rw [hv, copy_hub] at h'
    rw [hv, (copy_eq_hub_iff.1 h'.symm)]
  · exact (copy_inj hv h).2

theorem edgeEnds_edgeOfCore (σ : G.Assignment) (a : G.CoreEdge ⊕ Fin G.sessions) :
    edgeEnds (edgeOfCore σ a) = (coreNetwork G σ).augmentedEnds a := by
  rcases a with (⟨i, x, e⟩ | ⟨i, m, b⟩) | m
  · rfl
  · cases b <;> rfl
  · rfl

theorem edgeOfCore_injective (σ : G.Assignment) (hσ : Function.Injective G.baseDemand) :
    Function.Injective (edgeOfCore σ) := by
  intro a a' h
  rcases a with (⟨i, x, e⟩ | ⟨⟨i, hi⟩, m, b⟩) | m <;>
    rcases a' with (⟨i', x', e'⟩ | ⟨⟨i', hi'⟩, m', b'⟩) | m' <;>
    simp only [edgeOfCore, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Sigma.mk.inj_iff] at h
  · obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨rfl, h⟩ := h
    simp at h
  · obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    rfl
  · obtain ⟨rfl, h⟩ := h
    simp at h
  · obtain ⟨-, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq] at h
    have : G.baseDemand m = G.baseDemand m' := Prod.ext h.1 h.2
    rw [hσ this]

theorem isPresent_edgeOfCore (σ : G.Assignment) (a : G.CoreEdge ⊕ Fin G.sessions) :
    IsPresent (finalStage σ) (edgeOfCore σ a) := by
  rcases a with (⟨i, x, e⟩ | ⟨⟨i, hi⟩, m, b⟩) | m
  · trivial
  · show finalStage σ i m = some ((σ ⟨i, hi⟩ m).1, (σ ⟨i, hi⟩ m).2)
    simp [finalStage, hi]
  · intro m'
    simp [finalStage]

end GluingData

end B0152
