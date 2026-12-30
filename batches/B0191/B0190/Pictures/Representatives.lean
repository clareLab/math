module

public import B0190.Pictures.Permutations
public import B0190.Pictures.BaseChange
public import B0190.Pictures.Letters

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable {g : Geometry}

theorem mem_pictureProduct_iff (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (x : DiagramGroup P G a) :
    x ∈ pictureProduct P G g a ↔ ∃ Δ : Diagram P G a a, Δ.Readable g ∧ x = PresentedGroup.of Δ := by
  refine ⟨?_, fun h => Subgroup.subset_closure h⟩
  intro hx
  refine Subgroup.closure_induction (fun _ h => h) ?_ ?_ ?_ hx
  · exact ⟨identity P G a, readable_straight G a 1, of_identity.symm⟩
  · rintro _ _ _ _ ⟨Δ, hΔ, rfl⟩ ⟨Γ, hΓ, rfl⟩
    exact ⟨_, hΔ.comp hΓ, (Δ.isComposite_comp Γ).of_mul⟩
  · rintro _ _ ⟨Δ, hΔ, rfl⟩
    obtain ⟨Γ, hΓ, hr⟩ := hΔ.reversible
    exact ⟨Γ, hΓ, inv_eq_of_mul_eq_one_right
      ((Δ.isComposite_comp Γ).of_mul.trans ((hr.of_eq hn).trans of_identity))⟩

def Supported (g : Geometry) (Δ : Diagram P G a b) : Prop :=
  ∀ s : Site (P.sourceWord a Δ.rule), ∃ c, ReachableWord P g a c ∧ s.letter ∈ c

theorem IsDipoleDeletion.supported {Δ Γ : Diagram P G a b} (h : Δ.IsDipoleDeletion Γ)
    (hs : Δ.Supported g) : Γ.Supported g := by
  obtain ⟨_, _, e, _, _, _, _, he, _⟩ := h
  intro s
  have hm : ∀ i, P.sourceWord a Δ.rule (i.map e) = P.sourceWord a Γ.rule i := by
    rintro (_ | i)
    · rfl
    · simp [Presentation.sourceWord, he]
  simpa only [Site.letter_map] using hs (Site.map e hm s)

theorem IsDipoleDeletion.cells_lt {Δ Γ : Diagram P G a b} (h : Δ.IsDipoleDeletion Γ) :
    Γ.cells < Δ.cells := by
  obtain ⟨i, j, e, _, _, hi, hr, _⟩ := h
  have hn : ¬ Function.Surjective e := fun he => ((hr i).mpr (he i)).1 rfl
  simpa using Fintype.card_lt_of_injective_not_surjective e hi hn

theorem exists_minimal (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (x : pictureProduct P G g a) :
    ∃ Δ : Diagram P G a a, Δ.Supported g ∧ x.val = PresentedGroup.of Δ ∧
      ∀ Γ, ¬ Δ.IsDipoleDeletion Γ := by
  classical
  let Q : ℕ → Prop := fun n => ∃ Δ : Diagram P G a a, Δ.cells = n ∧
    Δ.Supported g ∧ x.val = PresentedGroup.of Δ
  have h : ∃ n, Q n := by
    obtain ⟨Δ, hΔ, he⟩ := (mem_pictureProduct_iff hn _).mp x.property
    exact ⟨_, Δ, rfl, hΔ.letter_reachable, he⟩
  obtain ⟨Δ, hc, hΔ, he⟩ := Nat.find_spec h
  refine ⟨Δ, hΔ, he, ?_⟩
  intro Γ hΓ
  have hl := hΓ.cells_lt
  rw [hc] at hl
  exact Nat.find_min h hl ⟨Γ, rfl, hΓ.supported hΔ,
    he.trans (of_eq_of_relation (.inr hΓ))⟩

end Diagram

end

end B0190.Statements
