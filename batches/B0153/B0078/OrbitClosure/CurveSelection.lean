module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Polynomial

namespace B0078

noncomputable section

namespace OrbitClosure

theorem exists_curve {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]
    (ev : D →ₐ[ℂ] ℂ) {h : D} (h0 : h ≠ 0) (hh : ev h = 0) :
    ∃ q : Ideal D, q.IsPrime ∧ q ≤ RingHom.ker ev ∧ h ∉ q ∧ q ≠ RingHom.ker ev ∧
      ∃ ι : ℂ[X] →ₐ[ℂ] D ⧸ q, Function.Injective ι ∧ ι.toRingHom.Finite := by
  classical
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg ℂ D
  let : Algebra (MvPolynomial (Fin s) ℂ) D := g.toRingHom.toAlgebra
  have hga : ∀ p, algebraMap (MvPolynomial (Fin s) ℂ) D p = g p := fun _ => rfl
  have : Module.Finite (MvPolynomial (Fin s) ℂ) D := hgfin
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) D :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hginj
  have hne := Ideal.under_ne_bot_of_integral_mem (R := MvPolynomial (Fin s) ℂ) h0
    (Ideal.mem_span_singleton_self h) (Algebra.IsIntegral.isIntegral h)
  obtain ⟨h', hh'mem, hh'0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hgh' : g h' ∈ Ideal.span {h} := hh'mem
  obtain ⟨dd, hdd⟩ := Ideal.mem_span_singleton'.mp hgh'
  set a : Fin s → ℂ := fun i => ev (g (MvPolynomial.X i))
  have hevg : ∀ p, ev (g p) = MvPolynomial.aeval a p := by
    intro p
    have : ev.comp g = MvPolynomial.aeval a := MvPolynomial.algHom_ext fun i => by
      simp [a]
    exact congrArg (· p) this
  have ha : MvPolynomial.aeval a h' = 0 := by
    rw [← hevg, ← hdd, map_mul, hh, mul_zero]
  obtain ⟨b, hb⟩ : ∃ b : Fin s → ℂ, MvPolynomial.eval b h' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hh'0 (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  set v : Fin s → ℂ := b - a
  let ℓ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hℓ1 : ∀ p, (ℓ p).eval 1 = MvPolynomial.eval b p := by
    intro p
    have : (Polynomial.aeval (1 : ℂ)).comp ℓ = MvPolynomial.aeval b :=
      MvPolynomial.algHom_ext fun i => by simp [ℓ, v]
    have := congrArg (· p) this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  have hℓ0 : ∀ p, (ℓ p).eval 0 = MvPolynomial.aeval a p := by
    intro p
    have : (Polynomial.aeval (0 : ℂ)).comp ℓ = MvPolynomial.aeval a :=
      MvPolynomial.algHom_ext fun i => by simp [ℓ]
    have := congrArg (· p) this
    simpa using this
  have hℓh' : ℓ h' ≠ 0 := fun h0' => hb (by rw [← hℓ1, h0', Polynomial.eval_zero])
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb
    have hba : b = a := funext fun i => by
      have := hcon i
      simp only [v, Pi.sub_apply, sub_eq_zero] at this
      exact this
    rw [hba]; exact ha
  have hℓsurj : Function.Surjective ℓ := by
    have hX : ℓ (MvPolynomial.C (v i₀)⁻¹ * (MvPolynomial.X i₀ - MvPolynomial.C (a i₀))) =
        Polynomial.X := by
      simp only [ℓ, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]
      rw [add_sub_cancel_left, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hi₀,
        Polynomial.C_1, one_mul]
    have hrange : ℓ.range = ⊤ := by
      rw [eq_top_iff, ← Polynomial.adjoin_X, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨_, hX⟩
    intro p
    have : p ∈ ℓ.range := hrange ▸ Algebra.mem_top
    exact this
  set 𝔭 := RingHom.ker ℓ
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  set 𝔪₀ := RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ)
  have h𝔭𝔪 : 𝔭 ≤ 𝔪₀ := fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    rw [← hℓ0, hp, Polynomial.eval_zero]
  set 𝔪 := RingHom.ker ev
  have : 𝔪.IsPrime := RingHom.ker_isPrime _
  have hunder : 𝔪.under (MvPolynomial (Fin s) ℂ) = 𝔪₀ := by
    ext p
    show ev (g p) = 0 ↔ (MvPolynomial.aeval a) p = 0
    rw [hevg]
  have : 𝔪.LiesOver 𝔪₀ := ⟨hunder.symm⟩
  obtain ⟨q, hqle, hqprime, hqover⟩ := Ideal.exists_ideal_le_liesOver_of_le 𝔪 h𝔭𝔪
  have hqunder : q.under (MvPolynomial (Fin s) ℂ) = 𝔭 := hqover.over.symm
  have hhq : h ∉ q := by
    intro hq
    apply hℓh'
    have : h' ∈ q.under (MvPolynomial (Fin s) ℂ) := by
      rw [Ideal.under, Ideal.mem_comap, hga, ← hdd]
      exact Ideal.mul_mem_left _ _ hq
    rw [hqunder] at this
    exact this
  have hqne : q ≠ 𝔪 := by
    intro hq
    have h1 : MvPolynomial.X i₀ - MvPolynomial.C (a i₀) ∈ 𝔪₀ := by
      simp [𝔪₀, RingHom.mem_ker, a]
    rw [← hunder, ← hq, hqunder] at h1
    have : ℓ (MvPolynomial.X i₀ - MvPolynomial.C (a i₀)) = Polynomial.C (v i₀) * Polynomial.X := by
      simp [ℓ, Polynomial.algebraMap_eq]
    rw [RingHom.mem_ker, this] at h1
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hi₀) Polynomial.X_ne_zero) h1
  have hle : 𝔭 ≤ q.comap g := by
    intro p hp
    rw [← hqunder] at hp
    exact hp
  have hge : q.comap g ≤ 𝔭 := by
    intro p hp
    rw [← hqunder]
    exact hp
  let e := Ideal.quotientKerAlgEquivOfSurjective hℓsurj
  let κ : (MvPolynomial (Fin s) ℂ ⧸ 𝔭) →ₐ[ℂ] D ⧸ q := Ideal.quotientMapₐ q g hle
  have hκ : Function.Injective κ :=
    Ideal.quotientMap_injective' (f := (g : MvPolynomial (Fin s) ℂ →+* D)) (H := hle) hge
  let ι : ℂ[X] →ₐ[ℂ] D ⧸ q := κ.comp e.symm.toAlgHom
  have hιℓ : ι.toRingHom.comp ℓ.toRingHom = (Ideal.Quotient.mk q).comp g.toRingHom :=
    RingHom.ext fun p => by
      show κ (e.symm (ℓ p)) = Ideal.Quotient.mk q (g p)
      rw [show e.symm (ℓ p) = Ideal.Quotient.mk 𝔭 p from e.symm_apply_eq.mpr rfl]
      rfl
  refine ⟨q, hqprime, hqle, hhq, hqne, ι, hκ.comp e.symm.injective, ?_⟩
  apply RingHom.Finite.of_comp_finite (f := ℓ.toRingHom)
  rw [hιℓ]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hgfin

end OrbitClosure

end

end B0078
