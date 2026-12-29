module

public import B0181.Flock.SumProjection
public import B0178.Representation.DirectSum

@[expose] public section

open B0178

namespace B0181

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Field K] {M : Matroid α} {N : Matroid β} {p : ℕ}

theorem exists_isFrobeniusFlock_of_mem [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hp : p ∈ flockCharacteristicSet M) :
    ∃ (r : ℕ) (V : (α → ℤ) → Submodule K (α → K)), IsFrobeniusFlock K p r V ∧
      ∀ B : Set α, M.IsBase B ↔ ∃ z, Function.Bijective (restrictTo (V z) B) := by
  obtain ⟨L, _, _, _, σ, ν, c, hν, hc, h⟩ := mem_flockCharacteristicSet_iff_finite.mp hp
  let := ZMod.algebra L p
  let := ZMod.algebra K p
  have : Algebra.IsAlgebraic (ZMod p) L := Algebra.IsAlgebraic.of_finite _ _
  let f : L →+* K := (IsAlgClosed.lift : L →ₐ[ZMod p] K).toRingHom
  obtain ⟨q, hq, he⟩ := exists_positive_frobenius_pow (p := p) σ
  have : PerfectRing K p := IsAlgClosed.perfectRing K p
  let τ := (frobeniusEquiv K p)⁻¹
  have hf (x : L) : f (frobeniusEquiv L p x) = frobeniusEquiv K p (f x) := map_pow f x p
  have hi (x : L) : f (σ x) = (τ ^ (q : ℤ)) (f x) := by
    rw [← he, inv_pow]
    simpa only [τ, zpow_neg, zpow_natCast, inv_pow] using
      map_ringAut_zpow f hf (-(q : ℤ)) x
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨r, V, hV, hw, hB⟩ := (exists_isFlock_iff_matrixCriterion M τ).mpr
    ⟨_, _, IsMatroidValuation.dilation hν hq',
      fun B i j => (map_ne_zero_iff f f.injective).mpr (hc B i j),
      SatisfiesMatrixCriterion.dilation hν hq' (SatisfiesMatrixCriterion.map f hi h)⟩
  refine ⟨r, V, ⟨hV.1, hV.2, fun z w => ?_⟩, hB⟩
  have hτ : τ ∘ (fun j => w j ^ p) = w :=
    funext fun j => (frobeniusEquiv K p).symm_apply_apply (w j)
  rw [hw z (fun j => w j ^ p), hτ]

theorem flockCharacteristicSet_sum (M : Matroid α) (N : Matroid β) :
    flockCharacteristicSet (M.sum N) =
      flockCharacteristicSet M ∩ flockCharacteristicSet N := by
  apply Set.Subset.antisymm (flockCharacteristicSet_sum_subset M N)
  rintro p ⟨hp, hq⟩
  have : Fact p.Prime := ⟨hp.1⟩
  let L := AlgebraicClosure (ZMod p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective _
  obtain ⟨r, X, hx, hm⟩ := exists_isFrobeniusFlock_of_mem (K := L) hp
  obtain ⟨s, Y, hy, hn⟩ := exists_isFrobeniusFlock_of_mem (K := L) hq
  let V (a : α ⊕ β → ℤ) := sumSpace (X (a ∘ Sum.inl)) (Y (a ∘ Sum.inr))
  have hB (B : Set (α ⊕ β)) : (M.sum N).IsBase B ↔
      ∃ z, Function.Bijective (restrictTo (V z) B) := by
    simp only [Matroid.sum_isBase_iff, hm, hn, V, bijective_sumSpace_iff]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨Sum.elim a b, ha, hb⟩,
      fun ⟨a, ha, hb⟩ => ⟨⟨_, ha⟩, ⟨_, hb⟩⟩⟩
  refine ⟨hp.1, L, inferInstance, inferInstance, inferInstance, _, V,
    ⟨finrank_of_support hB, ?_, ?_⟩, hB⟩
  · rintro a (i | j)
    · apply (sumSpace_step_left_iff i).mpr
      have he : (a + Pi.single (.inl i) 1) ∘ Sum.inl = a ∘ Sum.inl + Pi.single i 1 := by
        ext
        simp [Pi.single_apply]
      have he' : (a + Pi.single (.inl i) 1) ∘ Sum.inr = a ∘ Sum.inr := by
        ext
        simp
      rw [he, he']
      exact ⟨hx.2.1 _ _, rfl⟩
    · apply (sumSpace_step_right_iff j).mpr
      have he : (a + Pi.single (.inr j) 1) ∘ Sum.inr = a ∘ Sum.inr + Pi.single j 1 := by
        ext
        simp [Pi.single_apply]
      have he' : (a + Pi.single (.inr j) 1) ∘ Sum.inl = a ∘ Sum.inl := by
        ext
        simp
      rw [he, he']
      exact ⟨rfl, hy.2.1 _ _⟩
  · intro a w
    exact and_congr (hx.2.2 (a ∘ Sum.inl) (w ∘ Sum.inl))
      (hy.2.2 (a ∘ Sum.inr) (w ∘ Sum.inr))

end B0181
