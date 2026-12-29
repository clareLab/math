module

public import B0178.Flock.AlgebraicFlock

@[expose] public section

noncomputable section

namespace B0178

theorem indep_iff_algebraicIndependent_algebraMap {α K H Ω : Type} [Field K] [Field H]
    [Field Ω] [Algebra K H] [Algebra H Ω] [Algebra K Ω] [IsScalarTower K H Ω] {M : Matroid α}
    {x : α → H} (hx : ∀ I : Set α, M.Indep I ↔ AlgebraicIndependent K (fun i : I => x i))
    (I : Set α) : M.Indep I ↔ AlgebraicIndependent K (fun i : I => algebraMap H Ω (x i)) := by
  rw [hx I]
  exact (AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom K H Ω)
    (algebraMap H Ω).injective).symm

theorem indep_iff_algebraicIndependent_relativeClosure {α K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] {M : Matroid α} {x : α → Ω}
    (hx : ∀ I : Set α, M.Indep I ↔ AlgebraicIndependent K (fun i : I => x i)) (I : Set α) :
    M.Indep I ↔ AlgebraicIndependent (algebraicClosure K Ω) (fun i : I => x i) :=
  (hx I).trans (Algebra.IsAlgebraic.algebraicIndependent_iff K _)

theorem mem_flockCharacteristicSet_of_isAlgebraicOver {α K : Type} [Fintype α] [DecidableEq α]
    [Field K] {M : Matroid α} {p : ℕ} [Fact p.Prime] [CharP K p] (h : IsAlgebraicOver M K) :
    p ∈ flockCharacteristicSet M := by
  obtain ⟨H, _, _, x, hx⟩ := h
  have h₁ : CharP H p := charP_of_injective_algebraMap (algebraMap K H).injective p
  have h₂ : CharP (AlgebraicClosure H) p :=
    charP_of_injective_algebraMap (algebraMap H (AlgebraicClosure H)).injective p
  have h₀ : PerfectField (AlgebraicClosure H) := IsAlgClosed.perfectField _
  have h₃ : PerfectRing (AlgebraicClosure H) p := PerfectField.toPerfectRing p
  have h₄ : IsAlgClosed (algebraicClosure K (AlgebraicClosure H)) :=
    IsAlgClosure.isAlgClosed (R := K) (K := algebraicClosure K (AlgebraicClosure H))
  have h₅ : PerfectField (algebraicClosure K (AlgebraicClosure H)) := IsAlgClosed.perfectField _
  have hx₂ := indep_iff_algebraicIndependent_relativeClosure
    (x := fun e => algebraMap H (AlgebraicClosure H) (x e))
    (indep_iff_algebraicIndependent_algebraMap (Ω := AlgebraicClosure H) hx)
  obtain ⟨r, V, hV, hB⟩ := exists_isFrobeniusFlock (k := algebraicClosure K (AlgebraicClosure H))
    (p := p) (x := fun e => algebraMap H (AlgebraicClosure H) (x e)) hx₂
  refine ⟨Fact.out, AlgebraicClosure H, inferInstance, inferInstance, h₂, ?_⟩
  exact ⟨r, V, hV, hB⟩

theorem mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet {α : Type} [Fintype α]
    [DecidableEq α] {M : Matroid α} {p : ℕ} (hp : p.Prime)
    (h : p ∈ algebraicCharacteristicSet M) : p ∈ flockCharacteristicSet M := by
  obtain ⟨K, _, hK, hM⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hK ▸ ringChar.charP K
  exact mem_flockCharacteristicSet_of_isAlgebraicOver hM

theorem algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet {α : Type}
    [Fintype α] [DecidableEq α] (M : Matroid α) :
    algebraicCharacteristicSet M \ {0} ⊆ flockCharacteristicSet M := by
  rintro p ⟨hp, hp0⟩
  have hmem := algebraicCharacteristicSet_subset M hp
  rcases hmem with h0 | hprime
  · exact (hp0 h0).elim
  · exact mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet hprime hp

end B0178
