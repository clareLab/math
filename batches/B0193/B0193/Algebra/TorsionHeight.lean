module

public import B0193.Algebra.HeightOne
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.MvPowerSeries.Ideal

public section

namespace B0193

variable {R : Type} [CommRing R]

theorem powerSeries_pow_ne_one [Nontrivial R] (n : ℕ) (hn : 0 < n) :
    (1 + PowerSeries.X : PowerSeries R) ^ n ≠ 1 := by
  intro h
  have he : (Polynomial.X + Polynomial.C (1 : R)) ^ n = 1 := by
    apply (Polynomial.coe_injective R)
    simpa [add_comm] using h
  have hd := congrArg Polynomial.natDegree he
  rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C,
    mul_one, Polynomial.natDegree_one] at hd
  exact hn.ne' hd

variable [IsNoetherianRing R]

theorem prime_extension (P : Ideal R) [P.IsPrime] :
    (P.map PowerSeries.C).IsPrime := by
  have he : RingHom.ker (PowerSeries.map (Ideal.Quotient.mk P)) = P.map PowerSeries.C := by
    change RingHom.ker (MvPowerSeries.map (σ := Unit) (Ideal.Quotient.mk P)) =
      P.map MvPowerSeries.C
    rw [MvPowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _), Ideal.mk_ker]
  rw [← he]
  exact RingHom.ker_isPrime _

theorem height_extension (P : Ideal R) [P.IsPrime] :
    P.height ≤ (P.map PowerSeries.C).height := by
  let f : PrimeSpectrum R → PrimeSpectrum (PowerSeries R) :=
    fun Q => ⟨Q.asIdeal.map PowerSeries.C, prime_extension _⟩
  have h : StrictMono f := by
    intro Q U hqu
    change Q.asIdeal.map PowerSeries.C < U.asIdeal.map PowerSeries.C
    refine lt_of_le_not_ge (Ideal.map_mono hqu.le) fun he => hqu.not_ge ?_
    change U.asIdeal ≤ Q.asIdeal
    have hm := Ideal.map_mono (f := PowerSeries.constantCoeff) he
    simpa only [Ideal.map_map, PowerSeries.constantCoeff_comp_C, Ideal.map_id] using hm
  let q : PrimeSpectrum R := ⟨P, inferInstance⟩
  have ht := Order.height_le_height_apply_of_strictMono f h q
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at ht

theorem height_contraction_lt (Q : Ideal (PowerSeries R)) [Q.IsPrime] {n : ℕ}
    (hn : 0 < n) (h : (1 + PowerSeries.X) ^ n - 1 ∈ Q) :
    (Q.comap PowerSeries.C).height + 1 ≤ Q.height := by
  let P := Q.comap PowerSeries.C
  have ht : P.map PowerSeries.C < Q := by
    refine lt_of_le_not_ge (Ideal.map_le_iff_le_comap.mpr le_rfl) fun he => ?_
    let f := PowerSeries.map (Ideal.Quotient.mk P)
    have hle : P.map PowerSeries.C ≤ RingHom.ker f := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change PowerSeries.map (Ideal.Quotient.mk P) (PowerSeries.C x) = 0
      rw [PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have hz := RingHom.mem_ker.mp (hle (he h))
    unfold f at hz
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.map_X, sub_eq_zero] at hz
    exact powerSeries_pow_ne_one n hn hz
  have := prime_extension P
  exact (add_le_add_left (height_extension P) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime ht)

theorem height_of_torsion (p d : ℕ) [Fact p.Prime] (P : Ideal (Series p d)) [P.IsPrime]
    (h : ∀ i : Fin d, ∃ n : ℕ, 0 < n ∧ (1 + MvPowerSeries.X i) ^ n - 1 ∈ P) :
    (d : ENat) ≤ P.height ∧ ((p : Series p d) ∈ P → (d : ENat) + 1 ≤ P.height) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    refine ⟨bot_le, fun hp => ?_⟩
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) (PadicInt p)).toRingEquiv
    have hh : (p : Series p 0) ≠ 0 := by
      intro hz
      have := congrArg e hz
      rw [map_natCast, map_zero] at this
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero this
    have : IsDomain (Series p 0) := NoZeroDivisors.to_isDomain _
    exact (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hh)).trans
      (Ideal.height_mono (P.span_singleton_le_iff_mem.mpr hp))
  | succ d ih =>
    let e := (MvPowerSeries.finSuccEquiv (PadicInt p) d).toRingEquiv
    let Q := P.comap e.symm
    let A := Q.comap PowerSeries.C
    have he (x : Series p (d + 1)) (hx : x ∈ P) : e x ∈ Q := by
      change e.symm (e x) ∈ P
      rwa [e.symm_apply_apply]
    have ha : ∀ i : Fin d, ∃ n : ℕ, 0 < n ∧ (1 + MvPowerSeries.X i) ^ n - 1 ∈ A := by
      intro i
      obtain ⟨n, hn, hx⟩ := h i.succ
      refine ⟨n, hn, ?_⟩
      change PowerSeries.C _ ∈ Q
      have hxi : e (MvPowerSeries.X i.succ) = PowerSeries.C (MvPowerSeries.X i) :=
        MvPowerSeries.finSuccEquiv_X_succ _
      simpa only [map_sub, map_pow, map_add, map_one, hxi] using he _ hx
    obtain ⟨n, hn, hx⟩ := h 0
    have hx0 : e (MvPowerSeries.X 0) = PowerSeries.X :=
      MvPowerSeries.finSuccEquiv_X_zero
    have hq : (1 + PowerSeries.X) ^ n - 1 ∈ Q := by
      simpa only [map_sub, map_pow, map_add, map_one, hx0] using he _ hx
    have hb : A.height + 1 ≤ P.height :=
      (height_contraction_lt Q hn hq).trans_eq (e.symm.height_comap P)
    rw [Nat.cast_succ]
    refine ⟨(add_le_add_left (ih A ha).1 1).trans hb, fun hp => ?_⟩
    have hp' : (p : Series p d) ∈ A := by
      change PowerSeries.C (p : Series p d) ∈ Q
      simpa only [map_natCast] using he _ hp
    exact (add_le_add_left ((ih A ha).2 hp') 1).trans hb

end B0193
