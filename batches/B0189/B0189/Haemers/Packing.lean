module

public import B0189.Haemers.Capacity

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

def tracialPackingValues (G : Graph) : Set ℝ :=
  {r | ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → A),
    (∀ v, IsStarProjection (P v)) ∧ (∀ v w, v ≠ w → G.rel v w → P v * P w = 0) ∧
    r = ∑ v, (τ.toLinearMap (P v)).re}

theorem tracialPackingValues_bddAbove (G : Graph) : BddAbove (tracialPackingValues G) := by
  refine ⟨G.n, ?_⟩
  rintro _ ⟨A, _, τ, P, hp, _, rfl⟩
  calc _ ≤ ∑ _v : Fin G.n, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => τ.re_le_one (hp v)
    _ = _ := by simp

theorem mem_tracialPackingValues_of_commutingQuantum {G : Graph} {m : ℕ}
    (h : CommutingQuantumCohomomorphism (edgeless m) G) :
    (m : ℝ) ∈ tracialPackingValues G := by
  obtain ⟨A, _, τ, P, ⟨hs, hp, ho⟩, hsa⟩ := h
  let Q := fun v => ∑ i, P i v
  have he : ∀ v w, G.rel v w →
      Q v * Q w = if v = w then Q v else 0 := by
    intro v w hvw
    unfold Q
    rw [Finset.sum_mul]
    have hu : ∀ i, P i v * (∑ j, P j w) = if v = w then P i v else 0 := by
      intro i
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact hp i v w
      · exact fun j _ hji => ho i j v w (Ne.symm hji) hvw
      · simp
    simp only [hu]
    by_cases h : v = w <;> simp [h]
  refine ⟨A, inferInstance, τ, Q, fun v => ⟨?_, ?_⟩, fun v w hne hvw => ?_, ?_⟩
  · change Q v * Q v = Q v
    simpa using he v v (G.refl v)
  · change star (∑ i, P i v) = ∑ i, P i v
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hsa i v).star_eq
  · simpa [hne] using he v w hvw
  · rw [← Complex.re_sum, ← map_sum]
    unfold Q
    rw [Finset.sum_comm]
    simp only [hs]
    rw [map_sum]
    simp [τ.map_one, edgeless]
    exact ((Finset.card_univ.trans (Fintype.card_fin m))).symm

theorem commutingQuantumIndependenceNumber_le_tracialPackingNumber (G : Graph) :
    (independenceNumber CommutingQuantumCohomomorphism G : ℝ) ≤ tracialPackingNumber G := by
  let S := {n | CommutingQuantumCohomomorphism (edgeless n) G}
  have hub : ∀ n ∈ S, (n : ℝ) ≤ G.n := by
    intro n hn
    obtain ⟨A, _, τ, P, hp, _, he⟩ := mem_tracialPackingValues_of_commutingQuantum hn
    rw [he]
    calc _ ≤ ∑ _v : Fin G.n, (1 : ℝ) := Finset.sum_le_sum fun v _ => τ.re_le_one (hp v)
      _ = _ := by simp
  have hb : BddAbove S := ⟨G.n, fun n hn => by exact_mod_cast hub n hn⟩
  have hne : S.Nonempty := by
    have : IsEmpty (Fin (edgeless 0).n) := Fin.isEmpty'
    exact ⟨0, ℂ, inferInstance, scalarState, fun v => isEmptyElim v,
      ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v⟩,
      fun v => isEmptyElim v⟩
  exact le_csSup (tracialPackingValues_bddAbove G)
    (mem_tracialPackingValues_of_commutingQuantum (Nat.sSup_mem hne hb))

end B0189

end
