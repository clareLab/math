module

public import B0193.Algebra.FiniteReduction
public import B0193.Algebra.IteratedNorm
public import B0193.Algebra.NormImage
public import B0193.Algebra.QuotientCard
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

theorem norm_image_comparison : Statements.NormImageComparison := by
  intro p n m a hp M Y _ _ _ _ _ _ _ _ _ _ _ f hz S U V t hf hn hm
  obtain ⟨hM, hcard, _⟩ := small_norm_cokernel p n M hf hn
  have hb : Finite (M ⧸ ((⊥ : Submodule S M) ⊔ multiples p S M)) := by
    rw [bot_sup_eq]
    exact hM
  have h := quotient_card_of_cover p a (⊥ : Submodule S M) (⊥ : Submodule S Y) f
    (by intro x hx; rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _) hz
  simp only [bot_sup_eq] at h
  obtain ⟨hY, hc⟩ := h
  have hd : Nat.card (Y ⧸ multiples p S Y) ≤ p ^ (a + t) := by
    rw [pow_add]
    exact hc.trans (Nat.mul_le_mul_left _ hcard.le)
  have hj : (p : S) ∈ Ring.jacobson S := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (p : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact PadicInt.p_nonunit
  have : CompactSpace (Series p 1) :=
    inferInstanceAs (CompactSpace ((Fin 1 →₀ ℕ) → PadicInt p))
  have hgen : Module.Finite S Y := finite_type_of_finite_reduction p hj
  have hy : V = multiples p S Y :=
    norm_image_of_rank p m Y ((reduction_rank_le p (a + t) hd).trans_lt hm)
  refine ⟨(norm_image p n M).2 hf hn, hgen, hy, ?_⟩
  rw [hy]
  exact ⟨hY, hd⟩

end B0193
