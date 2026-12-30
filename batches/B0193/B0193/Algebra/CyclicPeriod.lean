module

public import B0193.Algebra.PowerIndex
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.Prime.Basic

public section

namespace B0193

open Submodule Function

theorem periodic_of_prime_power (p m : ℕ) [hp : Fact p.Prime] {X : Type}
    [Finite X] (f : X → X) (x : X) (hc : Nat.card X ≤ p ^ m)
    (hx : IsPeriodicPt f (p ^ (m + 1)) x) : IsPeriodicPt f (p ^ m) x := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hx.minimalPeriod_dvd
  have h : p ^ k ≤ p ^ m := hk.symm.le.trans (minimalPeriod_le_card.trans hc)
  rw [isPeriodicPt_iff_minimalPeriod_dvd, hk]
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp h)

theorem cyclic_power_congruent (p B m : ℕ) [hp : Fact p.Prime] {R M : Type}
    [CommRing R] [AddCommGroup M] [Module R M] (h : Module.End R M)
    (hf : Finite (M ⧸ multiples p R M)) (hc : Nat.card (M ⧸ multiples p R M) ≤ p ^ B)
    (hm : 2 * B ≤ m) (hh : h ^ (p ^ (m + 1)) = 1) (x : M) (j : ℕ) :
    (h ^ (p ^ m * j)) x - x ∈ Ideal.span {(p : R) ^ 2} • (⊤ : Submodule R M) := by
  let U := Ideal.span {(p : R) ^ 2} • (⊤ : Submodule R M)
  have : Finite (M ⧸ ((⊥ : Submodule R M) ⊔
      Ideal.span {(p : R)} • (⊤ : Submodule R M))) := by simpa [multiples] using hf
  have hq := power_index_bound (⊥ : Submodule R M) (p : R) 2
  simp only [bot_sup_eq, pow_one] at hq
  have : Finite (M ⧸ U) := hq.1
  have hb : Nat.card (M ⧸ U) ≤ p ^ m := by
    refine hq.2.trans ((Nat.pow_le_pow_left hc 2).trans ?_)
    rw [← pow_mul, mul_comm B]
    exact Nat.pow_le_pow_right hp.out.pos hm
  have hs : U ≤ U.comap h := by
    intro y hy
    rw [mem_comap]
    unfold U at hy ⊢
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hy ⊢
    obtain ⟨z, _, rfl⟩ := hy
    exact ⟨h z, mem_top, (map_smul h _ _).symm⟩
  let f := U.mapQ U h hs
  have hi (n : ℕ) : f^[n] (U.mkQ x) = U.mkQ ((h ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, pow_succ']
      rfl
  have he : IsPeriodicPt f (p ^ (m + 1)) (U.mkQ x) := by
    change f^[p ^ (m + 1)] (U.mkQ x) = U.mkQ x
    rw [hi, hh]
    rfl
  have ht := (periodic_of_prime_power p m f _ hb he).trans_dvd
    (dvd_mul_right (p ^ m) j)
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ _ = 0
  rw [map_sub, ← hi, sub_eq_zero]
  exact ht

end B0193
