module

public import B0198.Arithmetic.TwistFibers
public import B0198.Arithmetic.WeightProjection
public import B0198.Arithmetic.LocalClasses

public section

namespace B0198.Arithmetic

open NumberField Filter
open scoped Topology Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

theorem twistCount_of_ideal_limit (hS : outsidePrincipal S)
    (ht : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    {c : ℝ} (hc : 0 < c) (hl : ∀ ξ : LocalClasses S,
      Tendsto (fun Y => ((idealsWithLocalClass hS ξ Y).card : ℝ) / Y) atTop (𝓝 c)) :
    ∃ d : ℝ, 0 < d ∧ ∀ ξ : LocalClasses S,
      Tendsto (fun X => twistCount S {ξ} X / X) atTop (𝓝 (d * localWeight S ξ)) := by
  obtain ⟨m, hm, he⟩ := twistCount_eq_card hS ht
  refine ⟨c * m, mul_pos hc (Nat.cast_pos.mpr hm), fun ξ => ?_⟩
  have hw := localWeight_pos S ξ
  have hy : Tendsto (fun X : ℕ => (X : ℝ) * localWeight S ξ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  apply ((((hl ξ).comp hy).mul_const (m : ℝ)).mul_const (localWeight S ξ)).congr'
  filter_upwards with X
  simp only [Function.comp_apply, he]
  field_simp

theorem localMass_of_ideal_limit
    (hl : ∀ (T : Finset (PrimeIdeal K)) (hT : outsidePrincipal T),
      (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ T) →
      ∃ c : ℝ, 0 < c ∧ ∀ η : LocalClasses T,
        Tendsto (fun Y => ((idealsWithLocalClass hT η Y).card : ℝ) / Y) atTop (𝓝 c))
    (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) :
    (∃ d : ℝ, 0 < d ∧
      Tendsto (fun X => twistCount S Ω X / twistCount S Set.univ X) atTop (𝓝 d)) ∧
    ∀ ξ : LocalClasses S,
    Tendsto (fun X => twistCount S (Ω ∩ {ξ}) X / twistCount S Ω X) atTop
      (𝓝 (Ω.indicator (localWeight S) ξ / ∑ᶠ η, Ω.indicator (localWeight S) η)) := by
  obtain ⟨D, hd⟩ := exists_dyadic_set K
  obtain ⟨T, h, hT⟩ := principalOutsideFinite K (S ∪ D)
  have ht (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∈ p.asIdeal) : p ∈ T :=
    h (Finset.mem_union_right S ((hd p).mp hp))
  obtain ⟨c, hc, he⟩ := hl T hT ht
  obtain ⟨d, hd', hl'⟩ := twistCount_of_ideal_limit hT ht hc he
  let := finiteLocalClasses K S
  let := finiteLocalClasses K T
  let := Fintype.ofFinite (LocalClasses T)
  have hst : S ⊆ T := Finset.subset_union_left.trans h
  obtain ⟨e, he', hlim⟩ := twistCount_projection hst (finiteDiscriminantSublevels K) hd' hl'
  exact localMass_of_twistCount S (finiteDiscriminantSublevels K) he' hlim Ω hΩ

end B0198.Arithmetic
