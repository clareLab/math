module

public import B0181.Configuration.Conjugation
public import B0178.Configuration.Empty
public import B0181.Flock.DualCharacteristicSet

@[expose] public section

open B0178

namespace B0181.DifferenceGateSystem

variable {Λ A M J T : Type} [Finite Λ] [Finite A] [Finite M] [Finite J] [Finite T]
  {S : DifferenceGateSystem Λ A M J T}

theorem exists_rankThree (hS : S.IsAdmissible) [Nonempty S.Nonunit]
    {s : Set ℕ} (h₁ : S.spectrum ⊆ s) (h₂ : s ⊆ S.injectiveSpectrum) :
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
      HasCharacteristicSets N ∅ s s s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · obtain ⟨N, hN, hr, hc, -⟩ := emptyInitialCharacteristicSet
    exact ⟨102, N, hN, hr, hc⟩
  have ha := isAdmissible_system hS (h₂ hp)
  let N := S.system.matroid ha
  let e := Finite.equivFin (GatePoint ((Λ ⊕ J ⊕ T) ⊕ S.Nonunit × Fin 4) A
    ((M ⊕ T ⊕ T) ⊕ S.Nonunit × Fin 3))
  have hL : linearCharacteristicSet N = ∅ :=
    GateSystem.linearCharacteristicSet_commutatorSystem ha
  obtain ⟨x⟩ := ‹Nonempty S.Nonunit›
  have hD := GateSystem.isSimpleRankThree ha
    (a := .multiplication (.inr (x, 0)) 0) (fun h => h)
  let B := N.mapEquiv e
  have hE : B.E = Set.univ := by
    unfold B N
    rw [Matroid.mapEquiv_ground_eq, GateSystem.matroid, matroidOfLines_ground,
      Set.image_univ, Equiv.range_eq_univ]
  have hl : linearCharacteristicSet B = ∅ := (linearCharacteristicSet_mapEquiv N e).trans hL
  have hF : flockCharacteristicSet B ⊆ s := by
    intro q hq
    obtain ⟨L, _, _, _, σ, w, c, hw⟩ := GateSystem.exists_satisfiesEquations (hS := ha)
      e hq (d := .multiplication (.inr (x, 0)) 0) (fun h => h)
    exact h₁ ⟨hq.1, L, inferInstance, inferInstance, inferInstance,
      isSolution_of_satisfiesEquations hw⟩
  have hA₀ : 0 ∉ algebraicCharacteristicSet B := by
    rw [zero_mem_algebraicCharacteristicSet_iff, hl]
    simp
  have hA : algebraicCharacteristicSet B ⊆ s := by
    intro q hq
    exact hF (algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet B
      ⟨hq, fun h => hA₀ ((Set.mem_singleton_iff.mp h) ▸ hq)⟩)
  have hB : algebraicCharacteristicSet B✶ ⊆ s := by
    intro q hq
    refine hF (algebraicCharacteristicSet_dual_diff_zero_subset_flock hE ⟨hq, fun h => ?_⟩)
    exact hA₀ ((zero_mem_algebraicCharacteristicSet_dual_iff hE).mp
      ((Set.mem_singleton_iff.mp h) ▸ hq))
  have hs (q : ℕ) (hq : q ∈ s) : q ∈ algebraicCharacteristicSet B ∧
      q ∈ algebraicCharacteristicSet B✶ ∧ q ∈ flockCharacteristicSet B := by
    obtain ⟨hprime, L, _, _, _, n, c, hc⟩ := h₂ hq
    have : Fact q.Prime := ⟨hprime⟩
    obtain ⟨m, v, hv⟩ := (hc.monomial hS).exists_commutator (r := S.scalar)
      (fun y he => y.2 (Sum.inl_injective he)) (fun _ => rfl)
    exact mem_characteristicSets_of_isGateValuation ha hv.isGateValuation e rfl
  exact ⟨_, B, hE, hD.mapEquiv e, hl, hA.antisymm (fun q h => (hs q h).1),
    hB.antisymm (fun q h => (hs q h).2.1), hF.antisymm (fun q h => (hs q h).2.2)⟩

end B0181.DifferenceGateSystem
