module

public import B0193.Algebra.Parameters
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

public section

namespace B0193

open IsLocalRing

variable {R : Type} [CommRing R]

theorem quotient_dimension_succ {I J : Ideal R} [I.IsPrime] (h : I < J) :
    ringKrullDim (R ⧸ J) + 1 ≤ ringKrullDim (R ⧸ I) := by
  obtain ⟨x, hx, hn⟩ := IsConcreteLE.not_le_iff_exists.mp h.not_ge
  have he : Ideal.Quotient.mk I x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective h.le) (mem_nonZeroDivisors_of_ne_zero he)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

variable [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem minimal_of_finite_principal_quotient (t : R) (ht : t ∈ maximalIdeal R)
    (hf : Finite (M ⧸ (Ideal.span {t} • (⊤ : Submodule R M))))
    (q : PrimeSpectrum R) (hq : q ∈ Module.support R M)
    (hn : q.asIdeal ≠ maximalIdeal R) :
    q.asIdeal ∈ (Module.annihilator R M).minimalPrimes := by
  refine ⟨⟨q.isPrime, Module.annihilator_le_of_mem_support hq⟩, ?_⟩
  intro P hP hpq
  have hp : P.IsPrime := hP.1
  by_contra he
  have h₁ := quotient_dimension_succ (lt_of_le_not_ge hpq he)
  have h₂ := quotient_dimension_succ (lt_of_le_of_ne (le_maximalIdeal q.isPrime.ne_top) hn)
  have hz : 0 ≤ ringKrullDim (R ⧸ maximalIdeal R) := ringKrullDim_nonneg_of_nontrivial
  have hb : (1 : WithBot ENat) ≤ ringKrullDim (R ⧸ q.asIdeal) := by
    simpa using (add_le_add_left hz 1).trans h₂
  let f : Fin 1 → R := fun _ => t
  have : Finite (M ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule R M))) := by
    simpa [f] using hf
  have hd := dimension_le_of_finite_quotient (M := M) f (fun _ => ht)
    ⟨P, hp⟩ (Module.mem_support_iff_of_finite.mpr hP.2)
  have hbad : (1 : WithBot ENat) + 1 ≤ (↑(1 : ℕ) : WithBot ENat) :=
    (add_le_add_left hb 1).trans (h₁.trans hd)
  norm_num at hbad

theorem finite_successive_quotient [Finite (ResidueField R)] (I J : Ideal R)
    (hf : Finite (M ⧸ ((I ⊔ J) • (⊤ : Submodule R M)))) :
    let N := M ⧸ (I • (⊤ : Submodule R M))
    Finite (N ⧸ (J • (⊤ : Submodule R N))) := by
  intro N
  apply finite_of_maximal_support (R := R)
  intro q hq
  unfold N at hq
  rw [Module.support_quotient, Module.support_quotient] at hq
  apply eq_maximalIdeal
  apply maximal_of_finite_support (M := M ⧸ ((I ⊔ J) • (⊤ : Submodule R M))) q
  rw [Module.support_quotient]
  exact ⟨hq.1.1, show I ⊔ J ≤ q.asIdeal from sup_le hq.1.2 hq.2⟩

end B0193
