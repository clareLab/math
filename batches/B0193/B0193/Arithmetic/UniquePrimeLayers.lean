module

public import B0193.Arithmetic.LatticeRamification
public import B0193.Arithmetic.SinglePrimeLayers
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic

public section

open NumberField

namespace B0193

theorem unique_prime_layers : Statements.UniquePrimeLayers := by
  intro p d hp K Ω _ _ _ _ _ hcard hK π cπ sπ
  let G := Ω ≃ₐ[K] Ω
  let A := integralClosure ℤ Ω
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hprime := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hcard
  have he (P : Ideal A) [P.IsMaximal] (hP : (p : A) ∈ P) :
      P.comap (integerEmbedding K Ω) = v := by
    let Q := P.comap (integerEmbedding K Ω)
    have hQ : Q.IsPrime := inferInstance
    have hm : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
      refine ⟨hQ, (Ideal.liesOver_span_iff hQ.ne_top hprime).mpr ?_⟩
      change integerEmbedding K Ω (algebraMap ℤ (𝓞 K) (p : ℤ)) ∈ P
      simpa only [map_natCast] using hP
    rw [hv, Set.mem_singleton_iff] at hm
    exact hm
  have hs (P : Ideal A) [P.IsMaximal] (hP : (p : A) ∈ P)
      (Q : Ideal A) (hQ : Q.IsMaximal) (hi : (Q.inertia G).map π ≠ ⊥) :
      Q.comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω) := by
    have hu : (p : A) ∈ Q := by
      by_contra hn
      exact hi (lattice_ramification p d K Ω π cπ Q hn)
    exact (he Q hu).trans (he P hP).symm
  constructor
  · have : (Ideal.span {(p : ℤ)}).IsMaximal := hprime.isMaximal_span_singleton
    obtain ⟨P, hm, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := A) (Ideal.span {(p : ℤ)})
    have hP : (p : A) ∈ P := by
      simpa only [map_natCast] using (Ideal.liesOver_span_iff hm.ne_top hprime).mp hl
    exact single_prime_layers p d K Ω π cπ sπ P (hs P hP) hK
  · intro P _ hP
    exact ((single_prime_ramification p d K Ω π cπ sπ P (hs P hP)).mp hK).1

end B0193
