module

public import B0193.Statements.Main
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Order.Filter.AtTopBot.Finite

public section

namespace B0193

open Filter IsLocalRing MvPowerSeries

theorem maximal_le_of_projection {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (I : Ideal R) (hk : RingHom.ker f ≤ I) (h : maximalIdeal S ≤ I.map f) :
    maximalIdeal R ≤ I := by
  have := IsLocalHom.of_surjective f hf
  have hle := Ideal.comap_mono (f := f) h
  rwa [maximalIdeal_comap, Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hk] at hle

theorem maximal_le_of_variables (p d : ℕ) [Fact p.Prime] (I : Ideal (Series p d))
    (h : (p : Series p d) ∈ I) (hv : ∀ i, X i ∈ I) : maximalIdeal (Series p d) ≤ I := by
  induction d with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) (PadicInt p)).toRingEquiv
    apply maximal_le_of_projection e.toRingHom e.surjective I
    · intro x hx
      exact (map_eq_zero_iff e e.injective).mp hx ▸ I.zero_mem
    · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem]
      simpa only [map_natCast] using Ideal.mem_map_of_mem e.toRingHom h
  | succ d ih =>
    let e := MvPowerSeries.finSuccEquiv (PadicInt p) d
    let f := PowerSeries.constantCoeff.comp e.toRingHom
    apply maximal_le_of_projection f (PowerSeries.constantCoeff_surj.comp e.surjective) I
    · intro x hx
      have hd : PowerSeries.X ∣ e x := PowerSeries.X_dvd_iff.mpr hx
      obtain ⟨r, hr⟩ := hd
      obtain ⟨y, rfl⟩ := e.surjective r
      have he : x = X 0 * y := e.injective (by rw [map_mul, finSuccEquiv_X_zero, hr])
      exact Ideal.mem_of_dvd I ⟨y, he⟩ (hv 0)
    · apply ih
      · simpa only [map_natCast] using Ideal.mem_map_of_mem f h
      · intro i
        have hx := Ideal.mem_map_of_mem f (hv i.succ)
        change PowerSeries.constantCoeff (e (X i.succ)) ∈ I.map f at hx
        rwa [finSuccEquiv_X_succ, PowerSeries.constantCoeff_C] at hx

theorem eventually_ne_power {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    (p : ℕ) [hp : Fact p.Prime] (x y : S) (hy : y ∈ maximalIdeal S)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    ∀ᶠ j : ℕ in atTop, (1 + x) * (1 + y ^ p ^ j) ≠ 1 := by
  by_cases hy0 : y = 0
  · exact Eventually.of_forall fun j => by
      simpa [hy0, zero_pow (pow_pos hp.out.pos j).ne'] using hn.resolve_right (not_not.mpr hy0)
  by_cases he : ∃ j : ℕ, (1 + x) * (1 + y ^ p ^ j) = 1
  · obtain ⟨i, hi⟩ := he
    filter_upwards [eventually_gt_atTop i] with j hj
    intro heq
    have hne : 1 + x ≠ 0 := left_ne_zero_of_mul_eq_one hi
    have he' := add_left_cancel (mul_left_cancel₀ hne (hi.trans heq.symm))
    have hlt : p ^ i < p ^ j := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, add_assoc, pow_add] at he'
    have hpow : y ^ (k + 1) = 1 := mul_left_cancel₀ (pow_ne_zero _ hy0)
      (he'.symm.trans (mul_one _).symm)
    have hmem : y ^ (k + 1) ∈ maximalIdeal S := by
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ hy
    exact (maximalIdeal.isMaximal S).ne_top ((maximalIdeal S).eq_top_iff_one.mpr (hpow ▸ hmem))
  · exact Eventually.of_forall fun j h => he ⟨j, h⟩

theorem eventually_direction (p : ℕ) [hp : Fact p.Prime] (P : Ideal (Series p 2))
    [P.IsPrime] (hne : P ≠ maximalIdeal _) (h : (p : Series p 2) ∈ P) :
    ∀ᶠ j in atTop, direction p j - 1 ∉ P := by
  let π := Ideal.Quotient.mk P
  have hs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' π hs
  have := IsLocalHom.of_surjective π hs
  have : CharP (Series p 2 ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hy : π (X 1) ∈ maximalIdeal _ := by
    apply map_nonunit
    change ¬ IsUnit _
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hn : π (X 0) ≠ 0 ∨ π (X 1) ≠ 0 := by
    by_contra! hh
    apply hne
    refine le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top')
      (maximal_le_of_variables p 2 P h ?_)
    intro i
    fin_cases i
    · exact Ideal.Quotient.eq_zero_iff_mem.mp hh.1
    · exact Ideal.Quotient.eq_zero_iff_mem.mp hh.2
  filter_upwards [eventually_ne_power p _ _ hy hn] with j hj
  intro hc
  have he : π (direction p j - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
  rw [map_sub, map_one, sub_eq_zero, direction, map_mul, map_pow, map_add, map_add, map_one,
    add_pow_char_pow _ _ p j, one_pow] at he
  exact hj he

end B0193
