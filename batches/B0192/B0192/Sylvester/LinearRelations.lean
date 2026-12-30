module

public import B0192.Sylvester.Specialization
public import B0192.Fraction.Universal

@[expose] public section

namespace B0192

universe u

open Matrix LinearRepresentation

variable {R : Type u} [Ring R] {S : Type*} [Ring S] {U : DivRep R}

def SimultaneousValue (U : DivRep R) (g : R →+* S) (x : U.D) (y : S) : Prop :=
  ∃ ρ : LinearRepresentation R, ρ.IsAdmissible U.map ∧ ρ.value U.map = x ∧
    IsUnit (ρ.matrix.map g) ∧ ∃ v, ρ.matrix.map g *ᵥ v = g ∘ ρ.right ∧
      (g ∘ ρ.left) ⬝ᵥ v = y

namespace SimultaneousValue

variable {g : R →+* S} {x x' : U.D} {y y' : S}

theorem eq_zero [IsStablyFiniteRing S] (h : SimultaneousValue U g x y)
    (hu : U.IsUniversal) (hR : IsSylvesterDomain R) (hx : x = 0) : y = 0 := by
  obtain ⟨ρ, hρ, rfl, hg, v, hv, rfl⟩ := h
  exact dotProduct_eq_zero (innerRank_bordered_of_value_zero hu hR hρ hx) g hg hv

theorem zero : SimultaneousValue U g 0 0 := by
  refine ⟨ofElement 0, isAdmissible_ofElement _, by rw [value_ofElement, map_zero],
    ?_, fun _ => 1, ?_, ?_⟩
  · rw [Matrix.map_one _ (map_zero g) (map_one g)]
    exact isUnit_one
  · funext a
    simp [Matrix.map_one _ (map_zero g) (map_one g)]
  · simp [dotProduct]

theorem add (h : SimultaneousValue U g x y) (h' : SimultaneousValue U g x' y') :
    SimultaneousValue U g (x + x') (y + y') := by
  obtain ⟨ρ, hρ, rfl, hg, v, hv, rfl⟩ := h
  obtain ⟨σ, hσ, rfl, hg', w, hw, rfl⟩ := h'
  have he : (ρ.add σ).matrix.map g = fromBlocks (ρ.matrix.map g) 0 0 (σ.matrix.map g) := by
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero g), Matrix.map_zero _ (map_zero g)]
  refine ⟨ρ.add σ, isAdmissible_add hρ hσ, value_add hρ hσ, ?_, Sum.elim v w, ?_, ?_⟩
  · rw [he]
    let B := fromBlocks (Ring.inverse (ρ.matrix.map g)) 0 0 (Ring.inverse (σ.matrix.map g))
    refine ⟨⟨fromBlocks (ρ.matrix.map g) 0 0 (σ.matrix.map g), B, ?_, ?_⟩, rfl⟩
    · simp [B, fromBlocks_multiply, Ring.mul_inverse_cancel _ hg,
        Ring.mul_inverse_cancel _ hg', fromBlocks_one]
    · simp [B, fromBlocks_multiply, Ring.inverse_mul_cancel _ hg,
        Ring.inverse_mul_cancel _ hg', fromBlocks_one]
  · rw [he, fromBlocks_mulVec]
    funext a
    cases a with
    | inl a => simpa [LinearRepresentation.add] using congrFun hv a
    | inr a => simpa [LinearRepresentation.add] using congrFun hw a
  · have hl : g ∘ (ρ.add σ).left = Sum.elim (g ∘ ρ.left) (g ∘ σ.left) := by
      funext a
      cases a <;> rfl
    rw [hl, sumElim_dotProduct_sumElim]

theorem sum {ι : Type*} {a : ι → U.D} {b : ι → S} (s : Finset ι)
    (h : ∀ i, SimultaneousValue U g (a i) (b i)) :
    SimultaneousValue U g (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (U := U) (g := g))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end SimultaneousValue

end B0192
