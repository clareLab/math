module

public import B0193.Statements.Main
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem finite_quotient_of_le {U V : Submodule R M} (h : U ≤ V) [Finite (M ⧸ U)] :
    Finite (M ⧸ V) :=
  Finite.of_surjective _ (Submodule.factor_surjective h)

theorem index_le_of_le {U V : Submodule R M} (h : U ≤ V) [Finite (M ⧸ U)] :
    Nat.card (M ⧸ V) ≤ Nat.card (M ⧸ U) :=
  Nat.card_le_card_of_surjective _ (Submodule.factor_surjective h)

theorem eq_of_index_eq {U V : Submodule R M} (h : U ≤ V) [Finite (M ⧸ U)]
    (he : Nat.card (M ⧸ U) = Nat.card (M ⧸ V)) : U = V := by
  have hf := ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨Submodule.factor_surjective h, he⟩).1
  refine le_antisymm h fun x hx => (Submodule.Quotient.mk_eq_zero U).mp (hf ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero V).mpr hx

theorem index_eq_iff_le (J Z : Submodule R M) (I : Ideal R)
    (hj : J.FG) (hi : I ≤ Ring.jacobson R) [Finite (M ⧸ (I • J ⊔ Z))] :
    Nat.card (M ⧸ (I • J ⊔ Z)) = Nat.card (M ⧸ (J ⊔ Z)) ↔ J ≤ Z := by
  have h : I • J ≤ J := smul_le_right
  constructor
  · intro he
    have hu := eq_of_index_eq (sup_le_sup h (le_refl Z)) he
    apply Submodule.le_of_le_smul_of_le_jacobson hj hi
    rw [sup_comm, hu]
    exact le_sup_left
  · intro hz
    rw [sup_eq_right.mpr (h.trans hz), sup_eq_right.mpr hz]

theorem normElement_mem_jacobson (p n : ℕ) [Fact p.Prime] :
    Ideal.span {normElement p n} ≤ Ring.jacobson (Series p 1) := by
  rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.ringJacobson_eq_maximalIdeal,
    IsLocalRing.mem_maximalIdeal]
  change ¬ IsUnit (normElement p n)
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have hc : MvPowerSeries.constantCoeff (normElement p n) = (p : PadicInt p) := by
    simp [normElement]
  rw [hc]
  exact PadicInt.p_nonunit

theorem norm_stabilization : Statements.NormStabilization := by
  intro p hp M _ _ _ J Z n₀ hfin hrec
  let f (n : ℕ) := Nat.card (M ⧸ (J n ⊔ Z))
  have hstep (n : ℕ) (hn : n₀ ≤ n) : J (n + 1) ≤ J n := by
    rw [hrec n hn]
    exact smul_le_right
  have hf (n : ℕ) (hn : n₀ ≤ n) : Finite (M ⧸ (J n ⊔ Z)) := by
    have := hfin n hn
    exact finite_quotient_of_le le_sup_left
  have he (n : ℕ) (hn : n₀ ≤ n) : f (n + 1) = f n ↔ J n ≤ Z := by
    have ht := hf (n + 1) (by omega)
    rw [hrec n hn] at ht
    unfold f
    rw [hrec n hn]
    exact index_eq_iff_le _ _ _ (IsNoetherian.noetherian _) (normElement_mem_jacobson p n)
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro hz
    change ∃ n ≥ n₀, f (n + 1) = f n
    by_contra h
    have hl (k : ℕ) : k ≤ f (n₀ + k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have ht := hf (n₀ + k + 1) (by omega)
        have hle : f (n₀ + k) ≤ f (n₀ + k + 1) :=
          index_le_of_le (sup_le_sup (hstep (n₀ + k) (by omega)) (le_refl Z))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
          (lt_of_le_of_ne hle fun e => h ⟨n₀ + k, Nat.le_add_right _ _, e.symm⟩))
    let k := Nat.card (M ⧸ Z)
    have hu : f (n₀ + (k + 1)) ≤ k := index_le_of_le le_sup_right
    exact (Nat.not_succ_le_self k) ((hl (k + 1)).trans hu)
  · rintro ⟨n, hn, h⟩
    have := hfin n hn
    exact finite_quotient_of_le ((he n hn).mp h)

end B0193
