module

public import B0190.Pictures.Gluing
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*}
  {a b c : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b c}

namespace Gluing

variable (d : Gluing Δ Γ)

theorem acyclic :
    ∃ h : Fin d.cells → ℕ, ∀ (s : Site (P.sourceWord a d.rule)) (i j : Fin d.cells),
      s.1.1 = some i → (d.edge s).1.1 = some j → h i < h j := by
  obtain ⟨f, hf⟩ := Δ.acyclic
  obtain ⟨g, hg⟩ := Γ.acyclic
  let N := Finset.univ.sup f + 1
  have hn (i : Fin Δ.cells) : f i < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
  let h := Sum.elim f (fun j => N + g j) ∘ d.e.symm
  have hl (i : Fin Δ.cells) : h (d.e (.inl i)) = f i := by simp [h]
  have hr (i : Fin Γ.cells) : h (d.e (.inr i)) = N + g i := by simp [h]
  refine ⟨h, ?_⟩
  intro s i j hi hj
  obtain ⟨s | t, rfl⟩ := d.source.surjective s
  · change s.val.1.map (d.e ∘ .inl) = some i at hi
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [Function.comp_apply, hl]
    rcases (Δ.edge s).cases_boundary_cell with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [d.edge_seam s p hp] at hj
      change (Γ.edge (Site.boundary _ p)).val.1.map (d.e ∘ .inr) = some j at hj
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [Function.comp_apply, hr]
      exact lt_of_lt_of_le (hn u) (Nat.le_add_right _ _)
    · rw [d.edge_upper s p hp] at hj
      change some (d.e (.inl p.1)) = some j at hj
      rw [← Option.some.inj hj, hl]
      exact hf s u p.1 hu (by rw [hp]; rfl)
  · change some (d.e (.inr t.1)) = some i at hi
    rw [d.edge_lower t] at hj
    change (Γ.edge (Site.cell t)).val.1.map (d.e ∘ .inr) = some j at hj
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
    rw [← Option.some.inj hi, Function.comp_apply, hr, hr]
    exact Nat.add_lt_add_left (hg _ _ _ rfl hv) _

variable [∀ x, Group (G x)]

def composite : Diagram P G a c where
  cells := d.cells
  rule := d.rule
  edge := d.edge
  label := d.label
  letter_edge := d.letter_edge
  letter_label := d.letter_label
  acyclic := d.acyclic

theorem isComposite : Δ.IsComposite Γ d.composite := by
  refine ⟨d.e, d.left, d.right, ?_, ?_⟩
  · intro s₁ s hs
    have he : s = d.source (.inl s₁) := Subtype.ext hs
    subst s
    rcases (Δ.edge s₁).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨by rw [hi]; simp [Site.boundary], ?_⟩
      intro _ t ht
      rw [hi] at ht
      have he : t = Site.boundary (P.sourceWord b Γ.rule) i :=
        Subtype.ext ht
      subst t
      refine ⟨congrArg Subtype.val (d.edge_seam _ _ hi), ?_⟩
      change ∃ (x : α) (g h : G x), Δ.label s₁ = ⟨x, g⟩ ∧
        Γ.label (Site.boundary (P.sourceWord b Γ.rule) i) = ⟨x, h⟩ ∧
          d.label (d.source (.inl s₁)) = ⟨x, g * h⟩
      rw [d.label_seam _ _ hi]
      apply product_eq
      rw [Γ.letter_label, Δ.letter_label, ← Δ.letter_edge, hi]
      rfl
    · rw [hi]
      exact ⟨fun _ => ⟨congrArg Subtype.val (d.edge_upper _ _ hi),
        d.label_upper _ _ hi⟩, fun h => nomatch h⟩
  · intro s₂ s i hi hs
    rcases s₂.cases_boundary_cell with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact nomatch hi
    obtain rfl := Option.some.inj hi
    have he : s = d.source (.inr j) := Subtype.ext hs
    subst s
    exact ⟨congrArg Subtype.val (d.edge_lower j), d.label_lower j⟩

end Gluing

variable [∀ x, Group (G x)]

theorem exists_composite (Δ : Diagram P G a b) (Γ : Diagram P G b c) :
    ∃ Θ : Diagram P G a c, Δ.IsComposite Γ Θ :=
  ⟨_, (Gluing.ofPair Δ Γ).isComposite⟩

theorem Readable.trans {g : Geometry} (h : Δ.Readable g) (k : Γ.Readable g) :
    ∃ Θ : Diagram P G a c, Θ.Readable g ∧ Δ.IsComposite Γ Θ := by
  obtain ⟨Θ, hΘ⟩ := Δ.exists_composite Γ
  exact ⟨Θ, .composite Δ Γ Θ h k hΘ, hΘ⟩

end Diagram

end

end B0190.Statements
