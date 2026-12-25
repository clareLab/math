module

public import B0082.Graph.Tree
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace B0082

open SimpleGraph

variable {V : Type}

def edgeSubdivision (G : SimpleGraph V) (u₀ v₀ : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(u₀, v₀)
    | none, some b => b = u₀ ∨ b = v₀
    | some a, none => a = u₀ ∨ a = v₀
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h.1⟩

open Classical in
noncomputable def edgeSubdivisionWeight (w : V → V → ℝ) (u₀ v₀ : V) (σ : ℝ) :
    Option V → Option V → ℝ
  | some a, some b => w a b
  | none, some b => if b = u₀ then σ * w u₀ v₀ else (1 - σ) * w u₀ v₀
  | some a, none => if a = u₀ then σ * w u₀ v₀ else (1 - σ) * w u₀ v₀
  | none, none => 0

variable {G : SimpleGraph V} {w : V → V → ℝ}

theorem edgeSubdivision_weight_pos (hw : IsEdgeWeight G w)
    (d₀ : G.Dart) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∀ x y, (edgeSubdivision G d₀.fst d₀.snd).Adj x y →
      0 < edgeSubdivisionWeight w d₀.fst d₀.snd σ x y ∧
        edgeSubdivisionWeight w d₀.fst d₀.snd σ x y =
          edgeSubdivisionWeight w d₀.fst d₀.snd σ y x := by
  have hω := (hw _ _ d₀.adj).1
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => exact h.elim
    | some b =>
      refine ⟨?_, rfl⟩
      simp only [edgeSubdivisionWeight]
      split_ifs
      · positivity
      · exact mul_pos (by linarith) hω
  | some a =>
    cases y with
    | none =>
      refine ⟨?_, rfl⟩
      simp only [edgeSubdivisionWeight]
      split_ifs
      · positivity
      · exact mul_pos (by linarith) hω
    | some b => exact hw a b h.1

theorem edgeSubdivision_reachable (d₀ : G.Dart) :
    ∀ {a b : V}, G.Reachable a b →
      (edgeSubdivision G d₀.fst d₀.snd).Reachable (some a) (some b) := by
  intro a b ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons a c b h p ih =>
    refine Reachable.trans ?_ ih
    by_cases he : s(a, c) = s(d₀.fst, d₀.snd)
    · have hac : (a = d₀.fst ∨ a = d₀.snd) ∧ (c = d₀.fst ∨ c = d₀.snd) := by
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h1, Or.inr h2⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
      have r1 : (edgeSubdivision G d₀.fst d₀.snd).Reachable (some a) none :=
        Adj.reachable (G := edgeSubdivision G d₀.fst d₀.snd) (u := some a) (v := none) hac.1
      have r2 : (edgeSubdivision G d₀.fst d₀.snd).Reachable none (some c) :=
        Adj.reachable (G := edgeSubdivision G d₀.fst d₀.snd) (u := none) (v := some c) hac.2
      exact r1.trans r2
    · exact Adj.reachable (G := edgeSubdivision G d₀.fst d₀.snd) (u := some a) (v := some c)
        ⟨h, he⟩

theorem edgeSubdivision_connected (hG : G.Connected) (d₀ : G.Dart) :
    (edgeSubdivision G d₀.fst d₀.snd).Connected := by
  have h0 : ∀ x : Option V, (edgeSubdivision G d₀.fst d₀.snd).Reachable (some d₀.fst) x := by
    intro x
    cases x with
    | none =>
      exact Adj.reachable (G := edgeSubdivision G d₀.fst d₀.snd) (u := some d₀.fst)
        (v := none) (Or.inl rfl)
    | some b => exact edgeSubdivision_reachable d₀ (hG.preconnected _ _)
  have : Nonempty (Option V) := ⟨none⟩
  exact ⟨fun x y => (h0 x).symm.trans (h0 y)⟩

def edgeSubdivisionHom (G : SimpleGraph V) (u₀ v₀ : V) :
    (edgeSubdivision G u₀ v₀).induce {x : Option V | x.isSome} →g G.deleteEdges {s(u₀, v₀)} where
  toFun x := x.1.get x.2
  map_rel' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    cases x with
    | none => exact absurd hx (by simp)
    | some a =>
      cases y with
      | none => exact absurd hy (by simp)
      | some b =>
        rw [deleteEdges_adj]
        exact ⟨h.1, by simpa using h.2⟩

theorem edgeSubdivisionHom_injective (G : SimpleGraph V) (u₀ v₀ : V) :
    Function.Injective (edgeSubdivisionHom G u₀ v₀) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  change x.get hx = y.get hy at h
  show x = y
  rw [← Option.some_get hx, ← Option.some_get hy, h]

theorem dartWalkLength_map_induce (d₀ : G.Dart) (σ : ℝ) {a b : Option V}
    (m : (edgeSubdivision G d₀.fst d₀.snd).Walk a b)
    (hm : ∀ x ∈ m.support, x ∈ {x : Option V | x.isSome}) :
    dartWalkLength w ((m.induce {x : Option V | x.isSome} hm).map
        (edgeSubdivisionHom G d₀.fst d₀.snd)) =
      dartWalkLength (edgeSubdivisionWeight w d₀.fst d₀.snd σ) m := by
  unfold dartWalkLength
  rw [Walk.darts_map, Walk.darts_induce, List.map_map, List.map_map]
  conv_rhs => rw [← List.attach_map_val (l := m.darts)]
  congr 1
  apply List.map_congr_left
  rintro ⟨⟨⟨x, y⟩, h⟩, hd⟩ _
  have hx := hm _ (Walk.dart_fst_mem_support_of_mem_darts m hd)
  have hy := hm _ (Walk.dart_snd_mem_support_of_mem_darts m hd)
  cases x with
  | none => exact absurd hx (by simp)
  | some a =>
    cases y with
    | none => exact absurd hy (by simp)
    | some b => rfl

end B0082
