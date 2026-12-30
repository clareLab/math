module

public import B0193.Algebra.Direction
public import B0193.Algebra.Parameters
public import B0193.Algebra.NormReduction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open Filter IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem eventually_cyclotomic_ne_zero (p : ℕ) [hp : Fact p.Prime] {S : Type}
    [CommRing S] [IsDomain S] (u : S) (h : (p : S) = 0 → u ≠ 1) :
    ∀ᶠ n in atTop, cyclotomicValue p n u ≠ 0 := by
  by_cases hz : (p : S) = 0
  · have := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
    refine Eventually.of_forall fun n => ?_
    have he := norm_sum_char p n (u - 1) (sub_ne_zero.mpr (h hz))
    rw [add_sub_cancel] at he
    rw [cyclotomicValue, he]
    exact pow_ne_zero _ (sub_ne_zero.mpr (h hz))
  by_cases he : ∃ n, cyclotomicValue p n u = 0
  · obtain ⟨n, hn⟩ := he
    have hu : u ^ (p ^ (n + 1)) = 1 := by
      unfold cyclotomicValue at hn
      simp only [pow_mul] at hn
      rw [pow_succ, pow_mul, ← sub_eq_zero, ← geom_sum_mul, hn, zero_mul]
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    obtain ⟨k, hk⟩ := pow_dvd_pow p hm
    simpa [cyclotomicValue, hk, pow_mul, hu] using hz
  · exact Eventually.of_forall fun n hn => he ⟨n, hn⟩

theorem eventually_cyclotomic (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]
    (P : Ideal R) [P.IsPrime] (u : R) (h : (p : R) ∈ P → u - 1 ∉ P) :
    ∀ᶠ n in atTop, cyclotomicValue p n u ∉ P := by
  let π := Ideal.Quotient.mk P
  have hh : (p : R ⧸ P) = 0 → π u ≠ 1 := by
    intro hp he
    apply h (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, hp]))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, he, sub_self])
  filter_upwards [eventually_cyclotomic_ne_zero p (π u) hh] with n hn
  intro hc
  apply hn
  have hπ : π (cyclotomicValue p n u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
  simpa only [cyclotomicValue, map_sum, map_pow] using hπ

theorem finite_plane_support (p : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y]
    [Module (Series p 2) Y] (h : Statements.PseudoNull (Series p 2) Y) :
    {P : Ideal (Series p 2) | P.IsPrime ∧ P ≠ maximalIdeal _ ∧
      Module.annihilator (Series p 2) Y ≤ P}.Finite := by
  have := h.1
  let R := Series p 2
  let I := Module.annihilator R Y
  have hm : (maximalIdeal R).height = 3 := by
    apply WithBot.coe_eq_coe.mp
    rw [maximalIdeal_height_eq_ringKrullDim, series_dimension]
    norm_num
  apply I.finite_minimalPrimes_of_isNoetherianRing.subset
  rintro P ⟨hp, hn, hle⟩
  refine ⟨⟨hp, hle⟩, ?_⟩
  intro Q hQ he
  have hqp : Q.IsPrime := hQ.1
  have hb : 2 ≤ Q.height := h.2 ⟨Q, hqp⟩ (Module.mem_support_iff_of_finite.mpr hQ.2)
  by_contra hl
  have hlt : Q < P := lt_of_le_not_ge he hl
  have hp3 : 3 ≤ P.height :=
    (add_le_add_left hb 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  exact hn (P.eq_of_le_of_height_le (le_maximalIdeal hp.ne_top) (hm.trans_le hp3))

theorem plane_specialization : Statements.PlaneSpecialization := by
  intro p hp Y _ _ _ M F
  let R := Series p 2
  have : CompactSpace (Series p 2) :=
    inferInstanceAs (CompactSpace ((Fin 2 →₀ ℕ) → PadicInt p))
  have hs : (∃ j n, F j n) → Statements.PseudoNull R Y := by
    rintro ⟨j, n, h⟩
    let x := cyclotomicValue p n (direction p j)
    have hx : x ∈ maximalIdeal R := by
      change ¬ IsUnit x
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simpa [x, cyclotomicValue, direction] using
        (show ¬ IsUnit (p : PadicInt p) from PadicInt.p_nonunit)
    apply pseudoNull_of_finite_quotient p 2 (by decide) Y (fun _ => x) (fun _ => hx)
    rw [Set.range_const]
    exact h
  have ht : Statements.PseudoNull R Y → ∃ j₀, ∀ j ≥ j₀,
      Finite (Y ⧸ (Ideal.span {(p : R), direction p j - 1} • M)) ∧
      ∃ n₀, ∀ n ≥ n₀, F j n := by
    intro h
    let S := {P : Ideal R | P.IsPrime ∧ P ≠ maximalIdeal _ ∧ Module.annihilator R Y ≤ P}
    have hS : S.Finite := finite_plane_support p Y h
    have hf (I : Ideal R) (hi : ∀ P ∈ S, ¬ I ≤ P) : Finite (Y ⧸ (I • M)) := by
      apply finite_of_maximal_support (R := Series p 2)
      intro q hq
      rw [Module.support_quotient] at hq
      by_contra hn
      exact hi q.asIdeal ⟨q.isPrime, hn, Module.mem_support_iff_of_finite.mp hq.1⟩ hq.2
    have hj : ∀ᶠ j in atTop, ∀ P ∈ S, (p : R) ∈ P → direction p j - 1 ∉ P := by
      rw [eventually_all_finite hS]
      intro P hP
      have := hP.1
      by_cases hmem : (p : R) ∈ P
      · exact (eventually_direction p P hP.2.1 hmem).mono fun _ e _ => e
      · exact Eventually.of_forall fun _ h' => (hmem h').elim
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hj
    refine ⟨j₀, fun j hje => ⟨hf _ ?_, ?_⟩⟩
    · intro P hP hle
      exact hj₀ j hje P hP (hle (Ideal.subset_span (by simp))) (hle (Ideal.subset_span (by simp)))
    · have he : ∀ᶠ n in atTop, ∀ P ∈ S, cyclotomicValue p n (direction p j) ∉ P := by
        rw [eventually_all_finite hS]
        intro P hP
        have := hP.1
        exact eventually_cyclotomic p P _ (hj₀ j hje P hP)
      exact eventually_atTop.1 (he.mono fun n hn =>
        hf _ fun P hP hle => hn P hP (hle (Ideal.mem_span_singleton_self _)))
  exact ⟨⟨fun h => by
    obtain ⟨j, hj⟩ := ht h
    obtain ⟨n, hn⟩ := (hj j le_rfl).2
    exact ⟨j, n, hn n le_rfl⟩, hs⟩, ht, fun ⟨j, hj⟩ => by
      obtain ⟨n, hn⟩ := (hj j le_rfl).2
      exact hs ⟨j, n, hn n le_rfl⟩⟩

end B0193
