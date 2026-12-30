module

public import B0190.Pictures.Amplification
public import B0190.Pictures.FiniteTests

@[expose] public section

namespace B0190

noncomputable section

open Statements B0062.Statements

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {g : Geometry} {a : List α} {k : Type*} [Field k]

def HasSeparatingMatrices (k : Type*) [Field k] (P : Presentation α) (G : α → Type*)
    [∀ x, Group (G x)] (g : Geometry) (a : List α) : Prop :=
  ∀ Δ : Diagram P G a a, IsReducedLoop g Δ →
    ∀ E : Finset (FreeGroup (Diagram P G a a)), (E : Set _) ⊆ diagramRelations P G a →
    Separates k E {FreeGroup.of Δ}

theorem isLinearSofic_pictureProduct (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : HasSeparatingMatrices k P G g a) : IsLinearSofic k (pictureProduct P G g a) := by
  classical
  obtain ⟨s, hs, he, hd⟩ := exists_picture_section P G g a hn
  refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, ?_⟩
  intro F ε hε
  obtain ⟨E, hE, C, hC, hrel⟩ := finite_relators _ s he F
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  have hsep : Separates k E ((F.filter (· ≠ 1)).image s) := by
    apply separates_of_singletons
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨Δ, hΔ, hh⟩ := hd x (Finset.mem_filter.mp hx).2
    rw [hh]
    exact h Δ hΔ E hE
  obtain ⟨m, φ, hm, hr, hφ⟩ := hsep.uniform (ε / C) (div_pos hε hc)
  refine ⟨m, φ ∘ s, hm, by simp [hs], ?_, ?_⟩
  · intro p hp q hq
    have hh := hrel _ (isInvariantLength_matrix φ) (ε / C * m) (by positivity) hr p hp q hq
    have hl : C * (ε / C * m) = ε * m := by field_simp
    rw [hl, Function.comp_apply, map_mul, map_mul, map_inv, matrixLength_mul_inv] at hh
    exact hh
  · intro p hp hp'
    exact hφ _ (Finset.mem_image_of_mem s (Finset.mem_filter.mpr ⟨hp, hp'⟩))

end

end B0190
