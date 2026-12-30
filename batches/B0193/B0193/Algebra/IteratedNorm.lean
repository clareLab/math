module

public import B0193.Algebra.NormImage

public section

namespace B0193

open Submodule

theorem reduction_rank_le (p : ℕ) [hp : Fact p.Prime] {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite (M ⧸ multiples p R M)] (k : ℕ)
    (h : Nat.card (M ⧸ multiples p R M) ≤ p ^ k) :
    quotientRank p (⊥ : Submodule R M) ≤ k := by
  let B : Submodule R M := ⊥
  have : Finite (M ⧸ (B ⊔ multiples p R M)) := by
    rw [show B = ⊥ from rfl, bot_sup_eq]
    infer_instance
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  rw [← card_reduction p B]
  simpa only [B, bot_sup_eq] using h

theorem iterated_norm (p n₀ : ℕ) [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module (Series p 1) M] [Module.Finite (Series p 1) M]
    (J : ℕ → Submodule (Series p 1) M) (V : Submodule (Series p 1) M)
    (hrec : ∀ i ≥ n₀, J (i + 1) = Ideal.span {normElement p i} • J i)
    [Finite (V ⧸ multiples p (Series p 1) V)]
    (hb : Nat.card (V ⧸ multiples p (Series p 1) V) ≤ p ^ (p ^ n₀))
    (k : ℕ) :
    ∃ s : Series p 1, J (n₀ + k) = Ideal.span {s} • J n₀ ∧
      Ideal.span {s} • V ≤ Ideal.span {(p : Series p 1)} ^ k • V := by
  let R := Series p 1
  let I := Ideal.span {(p : R)}
  have : Module.Finite R V := .of_fg (IsNoetherian.noetherian _)
  have step (i : ℕ) (hi : n₀ ≤ i) : Ideal.span {normElement p i} • V ≤ I • V := by
    have hu := (uniform_norm p V i inferInstance
      ((reduction_rank_le p _ hb).trans (Nat.pow_le_pow_right hp.out.pos hi))).1
    have h := Submodule.map_mono (f := V.subtype) hu
    unfold multiples at h
    rw [map_smul'', map_smul'', Submodule.map_top, range_subtype] at h
    exact h
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hv⟩ := ih
    refine ⟨normElement p (n₀ + k) * s, ?_, ?_⟩
    · rw [← Nat.add_assoc, hrec _ (Nat.le_add_right _ _), hs,
        ← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
    · rw [← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
      refine (smul_mono_right _ hv).trans ?_
      rw [← Submodule.mul_smul, mul_comm, Submodule.mul_smul, pow_succ, Submodule.mul_smul]
      exact smul_mono_right _ (step _ (Nat.le_add_right _ _))

end B0193
