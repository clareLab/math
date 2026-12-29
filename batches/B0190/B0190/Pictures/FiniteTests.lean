module

public import B0190.Pictures.Representatives
public import B0190.Pictures.Relators
public import B0190.Groups.SoficCombination

@[expose] public section

namespace B0190

noncomputable section

open Statements B0062

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {g : Geometry} {a : List α}

def IsReducedLoop (g : Geometry) (Δ : Diagram P G a a) : Prop :=
  Δ.Supported g ∧ (PresentedGroup.of Δ : DiagramGroup P G a) ≠ 1 ∧
    ∀ Γ, ¬ Δ.IsDipoleDeletion Γ

theorem exists_picture_section (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    ∃ s : pictureProduct P G g a → FreeGroup (Diagram P G a a),
      s 1 = 1 ∧ (∀ x, PresentedGroup.mk (diagramRelations P G a) (s x) = x.val) ∧
      ∀ x, x ≠ 1 → ∃ Δ, IsReducedLoop g Δ ∧ s x = FreeGroup.of Δ := by
  classical
  choose D hD he hr using Diagram.exists_minimal (G := G) (g := g) (a := a) hn
  refine ⟨fun x => if x = 1 then 1 else FreeGroup.of (D x), by simp, ?_, ?_⟩
  · intro x
    by_cases h : x = 1
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact (he x).symm
  · intro x hx
    refine ⟨D x, ⟨hD x, ?_, hr x⟩, by simp [hx]⟩
    rw [← he x]
    exact fun h => hx (Subtype.ext h)

theorem isInvariantLength_hamming {H : Type*} [Group H] {m : ℕ}
    (φ : H →* Equiv.Perm (Fin m)) :
    IsInvariantLength (fun x => (hammingDist (φ x) 1 : ℝ)) where
  one := by simp [hammingDist_self]
  inv x := by
    rw [map_inv, ← hammingDist_mul_left (φ x), mul_inv_cancel, mul_one, hammingDist_comm]
  mul x y := by
    rw [map_mul]
    have h := hammingDist_triangle (φ x * φ y) (φ y) 1
    have e := hammingDist_mul_right (φ y) (φ x) 1
    rw [one_mul] at e
    rw [e] at h
    exact_mod_cast h
  conj x y := by
    have h := hammingDist_conj (φ x) (φ y) 1
    simpa using congrArg (fun n : ℕ => (n : ℝ)) h

def HasSeparatingPermutations (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (g : Geometry) (a : List α) : Prop :=
  ∀ Δ : Diagram P G a a, IsReducedLoop g Δ →
    ∀ E : Finset (FreeGroup (Diagram P G a a)), (E : Set _) ⊆ diagramRelations P G a →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (σ : Diagram P G a a → Equiv.Perm (Fin m)),
      0 < m ∧ (∀ r ∈ E, (hammingDist (FreeGroup.lift σ r) 1 : ℝ) ≤ ε * m) ∧
        (fixCount (σ Δ) : ℝ) ≤ (1 - c) * m

theorem isSofic_pictureProduct (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : HasSeparatingPermutations P G g a) :
    B0062.Statements.IsSofic (pictureProduct P G g a) := by
  obtain ⟨s, hs, he, hd⟩ := exists_picture_section P G g a hn
  apply isSofic_of_separating
  intro F x _ hx
  obtain ⟨Δ, hΔ, hsd⟩ := hd x hx
  obtain ⟨E, hE, C, hC, hrel⟩ := finite_relators _ s he F
  obtain ⟨c, hc, hmodel⟩ := h Δ hΔ E hE
  refine ⟨c, hc, ?_⟩
  intro ε hε
  have hc' : 0 < C := lt_of_lt_of_le one_pos hC
  obtain ⟨m, σ, hm, hr, hsep⟩ := hmodel (ε / C) (div_pos hε hc')
  let φ := FreeGroup.lift σ
  refine ⟨m, φ ∘ s, ⟨hm, by simp [hs], ?_⟩, by simpa [φ, hsd] using hsep⟩
  intro p hp q hq
  have hh := hrel _ (isInvariantLength_hamming φ) (ε / C * m) (by positivity) hr p hp q hq
  have hl : C * (ε / C * m) = ε * m := by field_simp
  rw [hl, map_mul, map_mul, map_inv, ← hammingDist_mul_right (φ (s (p * q))),
    inv_mul_cancel_right, one_mul, hammingDist_comm] at hh
  exact hh

end

end B0190
