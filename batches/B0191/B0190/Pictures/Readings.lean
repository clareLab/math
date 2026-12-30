module

public import B0190.Pictures.Composition
public import B0190.Pictures.Elementary
public import B0190.Pictures.Reindexing

@[expose] public section

namespace B0190.Statements

noncomputable section

variable {α : Type*} (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
  {a b : List α} {g : Geometry}

def Diagram.permutation (e : Fin a.length ≃ Fin b.length) (he : ∀ i, b.get (e i) = a.get i)
    (l : ∀ i, G (a.get i)) : Diagram P G a b where
  cells := 0
  rule := Fin.elim0
  edge := (boundarySiteEquiv (f := P.sourceWord a Fin.elim0)).symm.trans
    (e.trans (boundarySiteEquiv (f := P.targetWord b Fin.elim0)))
  label s := ⟨a.get (boundarySiteEquiv.symm s), l (boundarySiteEquiv.symm s)⟩
  letter_edge := by
    rintro ⟨⟨_ | c, i⟩, hi⟩
    · exact he ⟨i, hi⟩
    · exact c.elim0
  letter_label := by
    rintro ⟨⟨_ | c, i⟩, hi⟩
    · rfl
    · exact c.elim0
  acyclic := ⟨Fin.elim0, fun _ i => i.elim0⟩

theorem Diagram.readable_permutation (e : Fin a.length ≃ Fin b.length)
    (he : ∀ i, b.get (e i) = a.get i) (l : ∀ i, G (a.get i)) (σ : ℕ → ℕ)
    (hσ : ∀ i, (e i).val = σ i) (hg : g.Allows a.length σ) :
    (permutation P G e he l).Readable g := by
  refine .permutation _ σ ⟨rfl, ?_⟩ hg
  rintro ⟨⟨_ | c, i⟩, hi⟩
  · exact congrArg (fun j => (none, j)) (hσ ⟨i, hi⟩)
  · exact Fin.elim0 c

theorem Geometry.Rearranges.exists_readable (h : g.Rearranges a b) :
    ∃ Δ : Diagram P G a b, Δ.Readable g := by
  obtain ⟨e, σ, he, hσ, hg⟩ := h.exists_equiv
  exact ⟨_, Diagram.readable_permutation P G e he (fun _ => 1) σ hσ hg⟩

variable {P}

theorem Geometry.allows_id (g : Geometry) (n : ℕ) : g.Allows n id := by
  cases g with
  | planar => exact fun _ _ => rfl
  | braided => exact trivial
  | annular => exact ⟨0, fun _ hi => (Nat.mod_eq_of_lt hi).symm⟩

def Diagram.straight (P : Presentation α) (a : List α) (l : ∀ i, G (a.get i)) :
    Diagram P G a a :=
  permutation P G (Equiv.refl _) (fun _ => rfl) l

theorem Diagram.readable_straight (a : List α) (l : ∀ i, G (a.get i)) :
    (straight G P a l).Readable g :=
  readable_permutation P G (Equiv.refl _) (fun _ => rfl) l id (fun _ => rfl) (g.allows_id _)

theorem ReachableWord.exists_readable (h : ReachableWord P g a b) :
    ∃ Δ : Diagram P G a b, Δ.Readable g := by
  induction h with
  | refl => exact ⟨_, Diagram.readable_straight G a (fun _ => 1)⟩
  | step x y r _ ih =>
    obtain ⟨Δ, hΔ⟩ := ih
    obtain ⟨Θ, hΘ, _⟩ := hΔ.trans (.elementary _ (Diagram.isElementary_elementary x y P G r))
    exact ⟨Θ, hΘ⟩
  | rearrange _ h ih =>
    obtain ⟨Δ, hΔ⟩ := ih
    obtain ⟨Γ, hΓ⟩ := h.exists_readable P G
    obtain ⟨Θ, hΘ, _⟩ := hΔ.trans hΓ
    exact ⟨Θ, hΘ⟩

theorem reachableWord_iff_exists_readable :
    ReachableWord P g a b ↔ ∃ Δ : Diagram P G a b, Δ.Readable g :=
  ⟨ReachableWord.exists_readable G, fun ⟨_, h⟩ => h.reachable⟩

end

end B0190.Statements
