module

public import B0073.Statements.Main

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

variable (N : Network)

def IsTerminal (v : N.V) : Prop := ∃ i, N.src i = v ∨ N.snk i = v

abbrev Dart : Type := N.E × Bool

def tail (π : Dart N) : N.V := if π.2 then (N.ends π.1).1 else (N.ends π.1).2

abbrev NonterminalDart : Type := {π : Dart N // ¬IsTerminal N (tail N π)}

def dartCount : ℕ := Fintype.card (Dart N)

def dartRank : Dart N ≃ Fin (dartCount N) := Fintype.equivFin (Dart N)

abbrev DartPair : Type :=
  {x : NonterminalDart N × Dart N // tail N x.2 = tail N x.1.1 ∧ x.2 ≠ x.1.1}

abbrev DegreeReductionVertex : Type :=
  {v : N.V // IsTerminal N v} ⊕ NonterminalDart N ⊕ (NonterminalDart N × Fin (dartCount N) × Bool)

abbrev DegreeReductionEdge : Type :=
  N.E ⊕ DartPair N ⊕ (NonterminalDart N × Fin (dartCount N) × Bool)

def dartImage (π : Dart N) : DegreeReductionVertex N :=
  if h : IsTerminal N (tail N π) then .inl ⟨tail N π, h⟩ else .inr (.inl ⟨π, h⟩)

def predecessor (π : NonterminalDart N) (i : Fin (dartCount N)) (b : Bool) :
    DegreeReductionVertex N :=
  if h : i.val = 0 then .inr (.inl π)
  else .inr (.inr (π, ⟨i.val - 1, by have := i.isLt; omega⟩, b))

theorem not_isTerminal_of_dartPair (x : DartPair N) : ¬IsTerminal N (tail N x.1.2) := by
  rw [x.2.1]
  exact x.1.1.2

def degreeReductionEnds : DegreeReductionEdge N → DegreeReductionVertex N × DegreeReductionVertex N
  | .inl e => (dartImage N (e, true), dartImage N (e, false))
  | .inr (.inl x) => (.inr (.inr (x.1.1, dartRank N x.1.2, true)),
      .inr (.inr (⟨x.1.2, not_isTerminal_of_dartPair N x⟩, dartRank N x.1.1.1, false)))
  | .inr (.inr (π, i, b)) => (predecessor N π i b, .inr (.inr (π, i, b)))

abbrev degreeReduction : Network where
  V := DegreeReductionVertex N
  E := DegreeReductionEdge N
  S := N.S
  ends := degreeReductionEnds N
  cap := fun _ => 1
  src := fun i => .inl ⟨N.src i, i, Or.inl rfl⟩
  snk := fun i => .inl ⟨N.snk i, i, Or.inr rfl⟩

def contractVertex : DegreeReductionVertex N → N.V
  | .inl v => v.1
  | .inr (.inl π) => tail N π.1
  | .inr (.inr (π, _, _)) => tail N π.1

def contractEdge : DegreeReductionEdge N → Option N.E
  | .inl e => some e
  | .inr _ => none

variable {N}

theorem tail_true (e : N.E) : tail N (e, true) = (N.ends e).1 := by
  simp [tail]

theorem tail_false (e : N.E) : tail N (e, false) = (N.ends e).2 := by
  simp [tail]

theorem contractVertex_dartImage (π : Dart N) :
    contractVertex N (dartImage N π) = tail N π := by
  unfold dartImage
  split_ifs <;> rfl

theorem dartImage_nonterminal (π : NonterminalDart N) : dartImage N π.1 = .inr (.inl π) := by
  unfold dartImage
  rw [dite_eq_right π.2]

theorem dartImage_terminal {π : Dart N} (h : IsTerminal N (tail N π)) :
    dartImage N π = .inl ⟨tail N π, h⟩ := by
  unfold dartImage
  rw [dite_eq_left h]

theorem dartImage_eq_inl_iff {π : Dart N} {v : {v : N.V // IsTerminal N v}} :
    dartImage N π = .inl v ↔ tail N π = v.1 := by
  unfold dartImage
  split_ifs with h
  · simp [Subtype.ext_iff]
  · simp only [false_iff]
    intro h'
    exact h (by rw [h']; exact v.2)

theorem dartImage_eq_nonterminal_iff {π : Dart N} {σ : NonterminalDart N} :
    dartImage N π = .inr (.inl σ) ↔ π = σ.1 := by
  unfold dartImage
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    exact σ.2 h
  · simp [Subtype.ext_iff]

theorem dartImage_ne_path (π : Dart N) (x : NonterminalDart N × Fin (dartCount N) × Bool) :
    dartImage N π ≠ .inr (.inr x) := by
  unfold dartImage
  split_ifs <;> simp

theorem predecessor_ne_inl (π : NonterminalDart N) (i : Fin (dartCount N)) (b : Bool)
    (v : {v : N.V // IsTerminal N v}) : predecessor N π i b ≠ .inl v := by
  unfold predecessor
  split_ifs <;> simp

theorem predecessor_eq_nonterminal_iff {π σ : NonterminalDart N} {i : Fin (dartCount N)}
    {b : Bool} :
    predecessor N π i b = .inr (.inl σ) ↔ i.val = 0 ∧ σ = π := by
  unfold predecessor
  split_ifs with h
  · simp only [Sum.inr.injEq, Sum.inl.injEq, h, true_and]
    exact eq_comm
  · simp [h]

theorem predecessor_eq_path_iff {π σ : NonterminalDart N} {i j : Fin (dartCount N)} {b c : Bool} :
    predecessor N π i b = .inr (.inr (σ, j, c)) ↔ σ = π ∧ j.val + 1 = i.val ∧ c = b := by
  unfold predecessor
  split_ifs with h
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]
    rintro ⟨-, hj, -⟩
    omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    constructor <;> rintro ⟨rfl, h2, rfl⟩ <;> exact ⟨rfl, by omega, rfl⟩

theorem contractVertex_predecessor (π : NonterminalDart N) (i : Fin (dartCount N)) (b : Bool) :
    contractVertex N (predecessor N π i b) = tail N π.1 := by
  unfold predecessor
  split_ifs <;> rfl

theorem contractVertex_degreeReductionEnds_inl (e : N.E) :
    (contractVertex N (degreeReductionEnds N (.inl e)).1,
      contractVertex N (degreeReductionEnds N (.inl e)).2) = N.ends e := by
  simp only [degreeReductionEnds, contractVertex_dartImage, tail_true, tail_false, Prod.mk.eta]

theorem contractVertex_degreeReductionEnds_of_none {e : DegreeReductionEdge N}
    (h : contractEdge N e = none) :
    contractVertex N (degreeReductionEnds N e).1 =
      contractVertex N (degreeReductionEnds N e).2 := by
  rcases e with e | x | ⟨π, i, b⟩
  · simp [contractEdge] at h
  · exact x.2.1.symm
  · exact contractVertex_predecessor π i b

theorem contractEdge_eq_some_iff (e : DegreeReductionEdge N) (e' : N.E) :
    contractEdge N e = some e' ↔ e = .inl e' := by
  rcases e with e | x | x <;> simp [contractEdge]

theorem dartCount_pos (π : Dart N) : 0 < dartCount N :=
  Fintype.card_pos_iff.mpr ⟨π⟩

end

end Network

end B0083
