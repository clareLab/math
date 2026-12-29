module

public import B0189.Haemers.LabelGraph

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G : Graph} {N d : ℕ}

def pairingGraph (X Y : Fin N → Fin d → ℂ) : Graph where
  n := N
  rel i j := i = j ∨ X i ⬝ᵥ Y j ≠ 0 ∨ X j ⬝ᵥ Y i ≠ 0
  refl _ := Or.inl rfl
  symm _ _ := Or.imp Eq.symm Or.symm

theorem haemersBound_pairingGraph (X Y : Fin N → Fin d → ℂ) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) :
    haemersBound (pairingGraph X Y) ≤ d := by
  let U := fun i => (X i ⬝ᵥ Y i)⁻¹ • X i
  have he (i j) : U i ⬝ᵥ Y j = (X i ⬝ᵥ Y i)⁻¹ * (X i ⬝ᵥ Y j) := by
    unfold U
    rw [smul_dotProduct, smul_eq_mul]
  have hd (i) : U i ⬝ᵥ Y i = 1 := (he i i).trans (inv_mul_cancel₀ (h i))
  have ho (i j) (hn : ¬ (pairingGraph X Y).rel i j) : U i ⬝ᵥ Y j = 0 := by
    have hz : X i ⬝ᵥ Y j = 0 := Classical.byContradiction fun ht => hn (Or.inr (Or.inl ht))
    exact (he i j).trans (by rw [hz, mul_zero])
  simpa only [Fintype.card_fin] using
    haemersBound_le_of_matrices (G := pairingGraph X Y) U Y hd ho

theorem classical_pairingGraph {X Y : Fin N → Fin d → ℂ}
    (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) (a : Fin d → Fin N)
    (ha : ∀ i j, i ≠ j → X (a i) ⬝ᵥ Y (a j) = 0) :
    ClassicalCohomomorphism (edgeless d) (pairingGraph X Y) := by
  refine ⟨a, fun i j hij hr => ?_⟩
  change i ≠ j at hij
  rcases hr with he | hn | hn
  · exact h (a i) (by simpa only [← he] using ha i j hij)
  · exact hn (ha i j hij)
  · exact hn (ha j i hij.symm)

theorem labelledMeasurement_pairingGraph {X Y : Fin N → Fin d → ℂ}
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ a, E (e a) * E (e a) = (3 / 4 : ℂ) • E (e a)) :
    HasLabelledMeasurement G (pairingGraph X Y) f := by
  let P := fun v i => if f i = v then E i else 0
  refine ⟨P, x, ⟨fun v i => ?_, hs, fun v w i j hvw hij => ?_⟩, fun v i hi => ?_,
    fun v hv i => ?_, e, fun i => ?_, fun a => ?_⟩
  · unfold P
    split
    · exact hp i
    · exact PosSemidef.zero
  · unfold P
    split_ifs with hi hj
    · subst v w
      by_contra hn
      obtain ⟨h₁, h₂⟩ := ho i j hvw hn
      rcases hij with h | h | h
      · exact hvw (by rw [h]; exact G.refl _)
      · exact h h₁
      · exact h h₂
    all_goals simp
  · by_contra hn
    exact hi (ite_eq_right hn)
  · unfold P
    split
    · rename_i hi
      exact hx i (hi ▸ hv)
    · exact IsIdempotentElem.zero
  · change P x i ≠ 0 ↔ i ∈ Set.range e
    refine Iff.trans ?_ (he i)
    by_cases hi : f i = x <;> simp [P, hi]
  · have hi := ((he (e a)).mpr ⟨a, rfl⟩).1
    change P x (e a) * P x (e a) = (3 / 4 : ℂ) • P x (e a)
    unfold P
    rw [ite_eq_left hi, hq]

end B0189

end
