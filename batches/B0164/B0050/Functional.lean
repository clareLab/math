module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0050

open Polynomial Module

variable {F : Type*} [Field F]

noncomputable def remainderPairing (f : F[X]) :
    degreeLT F f.natDegree →ₗ[F] Module.Dual F (degreeLT F f.natDegree) :=
  LinearMap.mk₂ F (fun a b => (((a : F[X]) * (b : F[X])) %ₘ f).coeff (f.natDegree - 1))
    (fun a a' b => by simp [add_mul, add_modByMonic])
    (fun c a b => by simp [smul_modByMonic])
    (fun a b b' => by simp [mul_add, add_modByMonic])
    (fun c a b => by simp [smul_modByMonic])

theorem remainderPairing_injective (f : F[X]) (hf : f.Monic) :
    Function.Injective (remainderPairing f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  by_contra hne
  have ha0 : (a : F[X]) ≠ 0 := fun h => hne (Subtype.ext h)
  have hdeg : (a : F[X]).natDegree < f.natDegree :=
    (natDegree_lt_iff_degree_lt ha0).mpr (mem_degreeLT.mp a.2)
  set k := (a : F[X]).natDegree
  have hb : (X : F[X]) ^ (f.natDegree - 1 - k) ∈ degreeLT F f.natDegree := by
    rw [mem_degreeLT, degree_X_pow]
    exact_mod_cast (show f.natDegree - 1 - k < f.natDegree by omega)
  have h := LinearMap.congr_fun ha ⟨_, hb⟩
  simp only [remainderPairing, LinearMap.mk₂_apply, LinearMap.zero_apply] at h
  have hlt : ((a : F[X]) * X ^ (f.natDegree - 1 - k)).degree < f.degree := by
    refine degree_lt_degree (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_X_pow]
    omega
  rw [(modByMonic_eq_self_iff hf).mpr hlt, coeff_mul_X_pow', ite_eq_left (by omega),
    show f.natDegree - 1 - (f.natDegree - 1 - k) = k by omega] at h
  exact ha0 (leadingCoeff_eq_zero.mp h)

theorem exists_eq_remainder_coeff (f : F[X]) (hf : f.Monic) (ψ : F[X] →ₗ[F] F)
    (hψ : ∀ u, ψ (f * u) = 0) :
    ∃ a : F[X], ∀ w, ψ w = ((a * w) %ₘ f).coeff (f.natDegree - 1) := by
  have : FiniteDimensional F (degreeLT F f.natDegree) :=
    (degreeLTEquiv F f.natDegree).symm.finiteDimensional
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq])).mp (remainderPairing_injective f hf)
  obtain ⟨a, ha⟩ := hsurj (ψ.comp (degreeLT F f.natDegree).subtype)
  refine ⟨a, fun w => ?_⟩
  have hmem : w %ₘ f ∈ degreeLT F f.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hf.ne_zero]
    exact degree_modByMonic_lt w hf
  have h1 := LinearMap.congr_fun ha ⟨_, hmem⟩
  simp only [remainderPairing, LinearMap.mk₂_apply, LinearMap.comp_apply,
    Submodule.subtype_apply] at h1
  calc ψ w = ψ (w %ₘ f) + ψ (f * (w /ₘ f)) := by rw [← map_add, modByMonic_add_div]
    _ = ψ (w %ₘ f) := by rw [hψ, add_zero]
    _ = _ := by
      have hd : f ∣ (a : F[X]) * w - a * (w %ₘ f) := ⟨a * (w /ₘ f), by
        have := modByMonic_add_div w f
        linear_combination (-(a : F[X])) * this⟩
      rw [← h1, modByMonic_eq_of_dvd_sub hf hd]

theorem dvd_sub_mul_or_dvd_sub_mul (p : F[X]) (hp : Prime p) (n : ℕ) (a b : F[X]) :
    (∃ c, p ^ n ∣ b - c * a) ∨ ∃ c, p ^ n ∣ a - c * b := by
  classical
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hp n).mp (EuclideanDomain.gcd_dvd_right a (p ^ n))
  obtain ⟨j, -, hj⟩ := (dvd_prime_pow hp n).mp (EuclideanDomain.gcd_dvd_right b (p ^ n))
  rcases le_total i j with hij | hij
  · left
    have hd : EuclideanDomain.gcd a (p ^ n) ∣ b := by
      refine dvd_trans ?_ (EuclideanDomain.gcd_dvd_left b (p ^ n))
      rw [hi.dvd_iff_dvd_left, hj.dvd_iff_dvd_right]
      exact pow_dvd_pow p hij
    obtain ⟨t, ht⟩ := hd
    refine ⟨EuclideanDomain.gcdA a (p ^ n) * t, EuclideanDomain.gcdB a (p ^ n) * t, ?_⟩
    rw [ht, EuclideanDomain.gcd_eq_gcd_ab]
    ring
  · right
    have hd : EuclideanDomain.gcd b (p ^ n) ∣ a := by
      refine dvd_trans ?_ (EuclideanDomain.gcd_dvd_left a (p ^ n))
      rw [hj.dvd_iff_dvd_left, hi.dvd_iff_dvd_right]
      exact pow_dvd_pow p hij
    obtain ⟨t, ht⟩ := hd
    refine ⟨EuclideanDomain.gcdA b (p ^ n) * t, EuclideanDomain.gcdB b (p ^ n) * t, ?_⟩
    rw [ht, EuclideanDomain.gcd_eq_gcd_ab]
    ring

theorem exists_comp_mul_of_prime_pow (p : F[X]) (hpm : p.Monic) (hp : Irreducible p) (n : ℕ)
    (ψ φ : F[X] →ₗ[F] F) (hψ : ∀ u, ψ (p ^ n * u) = 0) (hφ : ∀ u, φ (p ^ n * u) = 0) :
    (∃ c, ∀ w, φ w = ψ (c * w)) ∨ ∃ c, ∀ w, ψ w = φ (c * w) := by
  have hf : (p ^ n).Monic := hpm.pow n
  obtain ⟨a, ha⟩ := exists_eq_remainder_coeff _ hf ψ hψ
  obtain ⟨b, hb⟩ := exists_eq_remainder_coeff _ hf φ hφ
  rcases dvd_sub_mul_or_dvd_sub_mul p hp.prime n a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨c, fun w => ?_⟩
    rw [ha, hb, modByMonic_eq_of_dvd_sub hf
      (show p ^ n ∣ b * w - a * (c * w) from by
        rw [show b * w - a * (c * w) = (b - c * a) * w by ring]
        exact dvd_mul_of_dvd_left hc w)]
  · refine Or.inr ⟨c, fun w => ?_⟩
    rw [ha, hb, modByMonic_eq_of_dvd_sub hf
      (show p ^ n ∣ a * w - b * (c * w) from by
        rw [show a * w - b * (c * w) = (a - c * b) * w by ring]
        exact dvd_mul_of_dvd_left hc w)]

end B0050
