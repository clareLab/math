module

public import B0193.Algebra.UniformNorm

public section

namespace B0193

open Submodule

variable {R M Z : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Z] [Module R Z]

theorem quotient_surjection (I : Ideal R) (f : M →ₗ[R] Z) (hf : Function.Surjective f) :
    ∃ g : (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] (Z ⧸ (I • (⊤ : Submodule R Z))),
      Function.Surjective g := by
  let U := I • (⊤ : Submodule R M)
  let V := I • (⊤ : Submodule R Z)
  refine ⟨U.mapQ V f (smul_top_le_comap_smul_top I f), ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := V.mkQ_surjective z
  obtain ⟨x, rfl⟩ := hf w
  exact ⟨U.mkQ x, rfl⟩

theorem small_norm_cokernel : Statements.SmallNormCokernel := by
  intro p n hp Y _ _ _ R U t hfin ht
  let B : Submodule R Y := ⊥
  let d := quotientRank p B
  have hd : Finite (Y ⧸ multiples p R Y) ∧ d ≤ t := by
    by_contra h
    have hu : Infinite (Y ⧸ multiples p R Y) ∨ t + 1 ≤ d := by
      by_cases hy : Finite (Y ⧸ multiples p R Y)
      · exact Or.inr (Nat.lt_of_not_ge (fun he => h ⟨hy, he⟩))
      · exact Or.inl (not_finite_iff_infinite.mp hy)
    have hle : min ((p - 1) * p ^ n) (t + 1) ≤ t :=
      truncated_norm p Y n (t + 1) hfin hu
    rw [min_eq_right ht] at hle
    exact Nat.not_succ_le_self _ hle
  have hB : Finite (Y ⧸ (B ⊔ multiples p R Y)) := by simpa [B] using hd.1
  have heq : d = t := le_antisymm hd.2 (quotientRank_mono p
    (sup_le_sup (show B ≤ U from bot_le) le_rfl))
  have hcard : Nat.card (Y ⧸ multiples p R Y) = p ^ t := by
    have h := card_reduction p B
    rw [← heq]
    simpa only [B, bot_sup_eq] using h
  refine ⟨hd.1, hcard, ?_⟩
  intro Z _ _ f hf k hk V
  have hY := hd.1
  have he := (uniform_norm p Y k hY (hd.2.trans hk)).2
  have hv : V = multiples p R Z := by
    have h := congrArg (Submodule.map f) he
    unfold multiples at h
    rw [map_smul'', map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf] at h
    exact h
  obtain ⟨g, hg⟩ := quotient_surjection (Ideal.span {(p : R)}) f hf
  have : Finite (Y ⧸ (Ideal.span {(p : R)} • (⊤ : Submodule R Y))) := hY
  rw [hv, ← hcard]
  exact ⟨rfl, Finite.of_surjective g hg, Nat.card_le_card_of_surjective g hg⟩

end B0193
