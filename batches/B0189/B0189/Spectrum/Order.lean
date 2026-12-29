module

public import B0189.Haemers.Spectrum

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem quantumCohomomorphism_of_classical {G H : Graph} (h : ClassicalCohomomorphism G H) :
    QuantumCohomomorphism G H := by
  obtain ⟨f, hf⟩ := h
  refine ⟨1, one_pos, fun v y => if f v = y then 1 else 0,
    ⟨fun v => ?_, fun v y z => ?_, fun v w y z hvw hyz => ?_⟩, fun v y => ?_⟩
  · simp
  · by_cases h : f v = y
    · subst y
      simp
    · simp [h]
  · by_cases h : f v = y
    · subst y
      have h' : f w ≠ z := fun e => hf v w hvw (e.symm ▸ hyz)
      simp [h']
    · simp [h]
  · dsimp only
    split
    · exact IsSelfAdjoint.one _
    · exact IsSelfAdjoint.zero _

theorem quantumSpectrum_subset_classicalSpectrum :
    asymptoticSpectrum QuantumCohomomorphism ⊆ asymptoticSpectrum ClassicalCohomomorphism :=
  fun _ ⟨h, ha, hm, hmono⟩ =>
    ⟨h, ha, hm, fun G H hGH => hmono G H (quantumCohomomorphism_of_classical hGH)⟩

variable {φ : Graph → ℝ} {G H : Graph}

theorem spectralPoint_eq_of_equiv (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (e : Fin G.n ≃ Fin H.n) (he : ∀ i j, G.rel i j ↔ H.rel (e i) (e j)) : φ G = φ H := by
  refine le_antisymm (h.2.2.2 G H ⟨e, fun i j hij => mt (he i j).2 hij⟩)
    (h.2.2.2 H G ⟨e.symm, fun i j hij h' => hij ?_⟩)
  simpa using (he _ _).1 h'

theorem spectralPoint_edgeless_add (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (m n : ℕ) :
    φ (edgeless (m + n)) = φ (edgeless m) + φ (edgeless n) := by
  rw [← h.2.1, eq_comm]
  let e : (Fin m ⊕ Fin n) ≃ Fin (disjointUnion (edgeless m) (edgeless n)).n :=
    Fintype.equivFin _
  let f : (Fin m ⊕ Fin n) ≃ Fin (edgeless (m + n)).n := finSumFinEquiv
  refine spectralPoint_eq_of_equiv h (e.symm.trans f) ?_
  intro i j
  change sumRel (edgeless m) (edgeless n) (e.symm i) (e.symm j) ↔
    f (e.symm i) = f (e.symm j)
  rw [f.injective.eq_iff]
  cases e.symm i <;> cases e.symm j <;> simp [sumRel, edgeless]

theorem spectralPoint_edgeless (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (n : ℕ) : φ (edgeless n) = n := by
  induction n with
  | zero =>
    have he := spectralPoint_edgeless_add h 0 0
    simp only [zero_add] at he
    rw [Nat.cast_zero]
    linarith
  | succ n ih => rw [spectralPoint_edgeless_add h, ih, h.1, Nat.cast_succ]

theorem spectralPoint_nonneg (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (G : Graph) :
    0 ≤ φ G := by
  have he : ClassicalCohomomorphism (edgeless 0) G :=
    ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  simpa only [spectralPoint_edgeless h, Nat.cast_zero] using h.2.2.2 _ _ he

theorem one_le_spectralPoint (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (hG : 0 < G.n) : 1 ≤ φ G := by
  have he : ClassicalCohomomorphism (edgeless 1) G :=
    ⟨fun _ => ⟨0, hG⟩, fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩
  rw [← h.1]
  exact h.2.2.2 _ _ he

theorem spectralPoint_le_order (h : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (G : Graph) :
    φ G ≤ G.n := by
  have he : ClassicalCohomomorphism G (edgeless G.n) := by
    refine ⟨id, fun i j hij he => ?_⟩
    change i = j at he
    subst j
    exact hij (G.refl i)
  rw [← spectralPoint_edgeless h]
  exact h.2.2.2 _ _ he

end B0189

end
