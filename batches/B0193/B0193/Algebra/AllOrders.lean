module

public import B0193.Algebra.CyclotomicRank
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem finite_of_support_subset (R : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (ResidueField R)] {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Finite R M] [Finite N]
    (h : Module.support R M ⊆ Module.support R N) : Finite M :=
  finite_of_maximal_support (R := R) M fun q hq =>
    eq_maximalIdeal (maximal_of_finite_support q (h hq))

theorem all_orders : Statements.AllOrders := by
  intro p d m hp Y _ _ _ _ _ hnp R f h hf hh W U
  have : CompactSpace (Series p (d + 2)) :=
    inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  let I := Ideal.span (Set.range f)
  let w := h ^ (p ^ m) - 1
  let L := I ⊔ Ideal.span {w}
  have hw : w ∈ maximalIdeal R :=
    Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one h _) hh
  have hinfinite (z : R) (hz : z ∈ maximalIdeal R) (hd : z ∣ w) :
      Infinite (W ⧸ (Ideal.span {z} • U)) := by
    refine ⟨fun hfin => hnp ?_⟩
    apply pseudoNull_of_finite_quotient p (d + 2) (by omega) Y (Fin.cons z f)
    · exact Fin.cases hz fun l => hf l
    · change Finite (Y ⧸ (Ideal.span (Set.range (Fin.cons z f : Fin (d + 1) → R)) •
        (⊤ : Submodule R Y)))
      rw [Fin.range_cons, Ideal.span_insert]
      apply finite_of_support_subset R (N := W ⧸ (Ideal.span {z} • U))
      rw [Module.support_quotient, Module.support_quotient]
      change _ ⊆ Module.support R (Y ⧸ (L • (⊤ : Submodule R Y))) ∩ _
      rw [Module.support_quotient]
      rintro q ⟨hq, hle⟩
      change Ideal.span {z} ⊔ I ≤ q.asIdeal at hle
      have hzl : Ideal.span {z} ≤ q.asIdeal := le_sup_left.trans hle
      have hwz : Ideal.span {w} ≤ Ideal.span {z} :=
        (Ideal.span {z}).span_singleton_le_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
      exact ⟨⟨hq, sup_le (le_sup_right.trans hle) (hwz.trans hzl)⟩, hzl⟩
  have hzero := hinfinite (h - 1) hh (sub_one_dvd_pow_sub_one h _)
  have hc (j : ℕ) (hj : j < m) : Infinite (W ⧸ (Ideal.span {cyclotomicValue p j h} • U)) := by
    apply hinfinite _ _ (cyclotomic_dvd p h hj)
    have hpm : (p : R) ∈ maximalIdeal R := by
      change ¬ IsUnit (p : Series p (d + 2))
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
      exact PadicInt.p_nonunit
    have hm := Ideal.mem_of_dvd (maximalIdeal R)
      (cyclotomic_congruent p j (sub_one_dvd_pow_sub_one h _)) hh
    simpa using (maximalIdeal R).add_mem hm hpm
  refine ⟨hzero, hc, fun hfin => (cyclotomic_rank p m R W h hc).2 hzero, ?_⟩
  intro hv
  have hinf := infinite_reduction p (d + 2) (by omega) Y hv (Fin.cons w f)
    (Fin.cases hw fun l => hf l)
  refine ⟨fun hfin => @Infinite.false _ ?_ hinf⟩
  apply finite_of_support_subset R (N := W ⧸ multiples p R W)
  unfold W multiples
  rw [Module.support_quotient, Module.support_quotient, Module.support_quotient,
    Module.support_quotient, Fin.range_cons, Ideal.span_insert, sup_comm (Ideal.span {w})]
  exact fun _ hq => ⟨⟨hq.1.1, hq.2⟩, hq.1.2⟩

end B0193
