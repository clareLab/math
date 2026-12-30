module

public import B0193.Algebra.HeightOne
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.RingHom.Basic

public section

namespace B0193

open IsLocalRing

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem maximal_of_finite_support [Finite M] (q : PrimeSpectrum R)
    (hq : q ∈ Module.support R M) : q.asIdeal.IsMaximal := by
  let P := q.asIdeal
  obtain ⟨s, hs⟩ := Function.surjective_iff_hasRightInverse.mp
    (show Function.Surjective (Ideal.Quotient.mk P) from Ideal.Quotient.mk_surjective)
  have he : Function.Injective (fun x : R ⧸ P => fun y : M => s x • y) := by
    intro x z hx
    have h : s x - s z ∈ Module.annihilator R M := by
      rw [Module.mem_annihilator]
      intro y
      rw [sub_smul, sub_eq_zero]
      exact congrFun hx y
    have eq := Ideal.Quotient.eq.mpr (show s x - s z ∈ P from
      Module.annihilator_le_of_mem_support hq h)
    rwa [hs x, hs z] at eq
  have : Finite (R ⧸ P) := Finite.of_injective _ he
  exact Ideal.Quotient.maximal_of_isField P <| Finite.isField_of_domain _

theorem dimension_le_of_finite_quotient [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] {k : ℕ} (f : Fin k → R) (hf : ∀ i, f i ∈ maximalIdeal R)
    [Finite (M ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule R M)))]
    (q : PrimeSpectrum R) (hq : q ∈ Module.support R M) :
    ringKrullDim (R ⧸ q.asIdeal) ≤ k := by
  classical
  let P := q.asIdeal
  let π := Ideal.Quotient.mk P
  have hs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' π hs
  have := IsLocalHom.of_surjective π hs
  have := isNoetherianRing_of_surjective R _ π hs
  let g := π ∘ f
  let m := maximalIdeal (R ⧸ P)
  have hm : m ∈ (Ideal.span (Set.range g)).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact map_nonunit π _ (hf i)
    intro Q hQ _
    have : Q.IsPrime := hQ.1
    let r : PrimeSpectrum R := ⟨Q.comap π, inferInstance⟩
    have hpr : P ≤ r.asIdeal := by
      intro x hx
      change Ideal.Quotient.mk P x ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hr : r ∈ Module.support R
        (M ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule R M))) := by
      rw [Module.support_quotient]
      refine ⟨Module.mem_support_iff_of_finite.mpr
        ((Module.mem_support_iff_of_finite.mp hq).trans hpr), ?_⟩
      change Ideal.span (Set.range f) ≤ r.asIdeal
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hQ.2 (Ideal.subset_span (Set.mem_range_self (f := g) i))
    have eq : Q.comap π = maximalIdeal R := eq_maximalIdeal (maximal_of_finite_support r hr)
    change maximalIdeal (R ⧸ P) ≤ Q
    rw [← map_maximalIdeal_of_surjective π hs, eq.symm, Ideal.map_comap_of_surjective π hs]
  let s := Finset.univ.image g
  have hm' : m ∈ (Ideal.span (s : Set (R ⧸ P))).minimalPrimes := by
    simpa [s] using hm
  have hc : s.card ≤ k := Finset.card_image_le.trans (by simp)
  have hb : m.height ≤ k :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm').trans (by exact_mod_cast hc)
  change ringKrullDim (R ⧸ P) ≤ k
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast hb

theorem pseudoNull_of_finite_quotient : Statements.PseudoNullOfFiniteQuotient := by
  intro p d _ hd M _ _ _ f hf hfin
  refine ⟨inferInstance, fun q hq => le_of_not_gt fun h => ?_⟩
  have hle := (height_one_dimension p d q.asIdeal h).trans
    (dimension_le_of_finite_quotient f hf q hq)
  have hbad : d ≤ d - 1 := by exact_mod_cast hle
  omega

end B0193
