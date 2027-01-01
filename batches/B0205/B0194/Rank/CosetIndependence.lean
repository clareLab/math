module

public import B0194.Rank.OreFractions
public import B0194.Rank.SubgroupOre
public import B0194.Rank.CenterInduction

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {ι H G E D : Type*} [Group H] [Group G] [DivisionRing E] [DivisionRing D]
  {f : H →* G} (hf : Function.Injective f) {t : ι → G}
  (ht : ∀ i j, t i * (t j)⁻¹ ∈ f.range → i = j)

include hf ht in
theorem coset_coefficients_eq_zero (s : Finset ι) (b : ι → MonoidAlgebra E H)
    (he : ∑ i ∈ s, mapDomain f (b i) * single (t i) 1 = 0) : ∀ i ∈ s, b i = 0 := by
  intro i hi
  ext x
  have hh := congrArg (fun p : MonoidAlgebra E G => p.coeff (f x * t i)) he
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_mul_single_apply, mul_one,
    coeff_zero, Finsupp.zero_apply] at hh
  rw [Finset.sum_eq_single_of_mem i hi] at hh
  · rw [mul_inv_cancel_right, coeff_mapDomain_injective hf] at hh
    exact hh
  · intro j _ hj
    rw [mul_assoc]
    apply coeff_mapDomain_outside
    intro hm
    exact hj (ht i j ((f.range.mul_mem_cancel_left (show f x ∈ f.range from ⟨x, rfl⟩)).mp hm)).symm

include hf ht in
theorem LeftOre.coset_independent (ho : LeftOre (MonoidAlgebra E G))
    (φ : MonoidAlgebra E G →+* D) (hi : Function.Injective φ)
    (s : Finset ι) (c : ι → D)
    (hc : ∀ i ∈ s, c i ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E f))))
    (he : ∑ i ∈ s, c i * φ (single (t i) 1) = 0) : ∀ i ∈ s, c i = 0 := by
  let ψ := φ.comp (mapDomainRingHom E f)
  have hj : Function.Injective ψ := hi.comp (mapDomain_injective hf)
  have : NoZeroDivisors (MonoidAlgebra E H) := by
    constructor
    intro a b hab
    have hh := congrArg ψ hab
    rw [map_mul, map_zero, mul_eq_zero] at hh
    exact hh.imp (fun h => hj (h.trans (map_zero ψ).symm))
      (fun h => hj (h.trans (map_zero ψ).symm))
  obtain ⟨a, ha, h⟩ := (ho.of_injective hf).common_denominator hj c s hc
  have hb (i : ι) : ∃ b, i ∈ s → ψ b = ψ a * c i := by
    by_cases h' : i ∈ s
    · obtain ⟨b, hb⟩ := h i h'
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (h' h).elim⟩
  choose b hb using hb
  have hh : ∑ i ∈ s, mapDomain f (b i) * single (t i) 1 = 0 := by
    apply hi
    rw [map_sum, map_zero, ← mul_zero (ψ a), ← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [map_mul, ← mul_assoc, ← hb i hi']
    rfl
  intro i hi'
  have he' := hb i hi'
  rw [coset_coefficients_eq_zero hf ht s b hh i hi', map_zero] at he'
  exact (mul_eq_zero.mp he'.symm).resolve_left fun h => ha (hj (h.trans (map_zero ψ).symm))

end B0194
