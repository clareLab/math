module

public import B0200.Discriminant.Generator
public import B0200.Discriminant.Different

public section

namespace B0200

open NumberField Polynomial IsDedekindDomain

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [NumberField F] [NumberField K]

omit [NumberField F] in
theorem exists_integers_of_map {r : F} {w : 𝓞 K}
    (h : algebraMap (𝓞 K) K w = algebraMap F K r) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = r ∧ algebraMap (𝓞 F) (𝓞 K) a = w := by
  have hw : IsIntegral ℤ (algebraMap (𝓞 K) K w) := RingOfIntegers.isIntegral_coe w
  rw [h] at hw
  have hi : IsIntegral ℤ r := isIntegral_of_map (K := K) hw
  refine ⟨IsIntegralClosure.mk' (𝓞 F) r hi, IsIntegralClosure.algebraMap_mk' _ _ _, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [algebraMap_integers, IsIntegralClosure.algebraMap_mk', h]

theorem exists_generator_prime_to (h2 : Module.finrank F K = 2) {β : K}
    (hβ : β ∉ Set.range (algebraMap F K)) (p : HeightOneSpectrum (𝓞 F)) :
    ∃ θ : 𝓞 K, algebraMap (𝓞 K) K θ ∉ Set.range (algebraMap F K) ∧
      ¬ Ideal.relNorm (𝓞 F) (conductor (𝓞 F) θ) ≤ p.asIdeal := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (𝓞 F) (𝓞 K)).FG)
  choose u v huv using fun g : 𝓞 K => exists_coordinates h2 hβ (algebraMap (𝓞 K) K g)
  let M : Submodule (𝓞 F) (𝓞 K) :=
    { carrier := {g | algebraMap (𝓞 K) K g ∈ Set.range (algebraMap F K)}
      add_mem' := by
        rintro a b ⟨r, hr⟩ ⟨t, ht⟩
        exact ⟨r + t, by rw [map_add, map_add, hr, ht]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨r, hr⟩
        refine ⟨algebraMap (𝓞 F) F c * r, ?_⟩
        rw [Algebra.smul_def, map_mul, map_mul, hr, algebraMap_integers] }
  have hT : (s.filter fun g => v g ≠ 0).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hsM : (s : Set (𝓞 K)) ⊆ M := by
      intro g hg
      have hv : v g = 0 := not_not.mp (hne hg)
      exact ⟨u g, by rw [huv g, hv]; simp⟩
    have htop : (⊤ : Submodule (𝓞 F) (𝓞 K)) ≤ M := hs ▸ Submodule.span_le.mpr hsM
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) β
    obtain ⟨ra, hra⟩ := htop (Submodule.mem_top (x := a))
    obtain ⟨rb, hrb⟩ := htop (Submodule.mem_top (x := b))
    exact hβ ⟨ra / rb, by rw [map_div₀, hra, hrb, hab]⟩
  obtain ⟨j, hjT, hjmax⟩ :=
    (s.filter fun g => v g ≠ 0).exists_max_image (fun g => p.valuation F (v g)) hT
  rw [Finset.mem_filter] at hjT
  have hvj : v j ≠ 0 := hjT.2
  have hθ : algebraMap (𝓞 K) K j ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, hr⟩
    have h := coordinates_eq_zero hβ (u := u j - r) (v := v j) (by
      rw [map_sub]
      linear_combination -hr - huv j)
    exact hvj h.2
  refine ⟨j, hθ, ?_⟩
  have hval : ∀ g ∈ s, p.valuation F (v g / v j) ≤ 1 := by
    intro g hg
    by_cases hg0 : v g = 0
    · simp [hg0]
    · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hvj)]
      exact hjmax g (Finset.mem_filter.mpr ⟨hg, hg0⟩)
  choose! t ht q hq using fun g (hg : g ∈ s) => exists_mul_mem p (hval g hg)
  have hkey : ∀ g ∈ s,
      algebraMap (𝓞 F) (𝓞 K) (t g) * g ∈ Algebra.adjoin (𝓞 F) {j} := by
    intro g hg
    have hz : algebraMap (𝓞 F) F (t g) * v g - algebraMap (𝓞 F) F (q g) * v j = 0 := by
      rw [hq g hg]
      field_simp
      ring
    have hz' := congrArg (algebraMap F K) hz
    simp only [map_sub, map_mul, map_zero] at hz'
    obtain ⟨a, -, ha⟩ := exists_integers_of_map
      (r := algebraMap (𝓞 F) F (t g) * u g - algebraMap (𝓞 F) F (q g) * u j)
      (w := algebraMap (𝓞 F) (𝓞 K) (t g) * g - algebraMap (𝓞 F) (𝓞 K) (q g) * j) (by
        simp only [map_sub, map_mul, algebraMap_integers]
        linear_combination algebraMap F K (algebraMap (𝓞 F) F (t g)) * huv g -
          algebraMap F K (algebraMap (𝓞 F) F (q g)) * huv j + β * hz')
    have he : algebraMap (𝓞 F) (𝓞 K) (t g) * g =
        algebraMap (𝓞 F) (𝓞 K) a + algebraMap (𝓞 F) (𝓞 K) (q g) * j := by
      rw [ha]
      ring
    rw [he]
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∏ g ∈ s, t g := ⟨_, rfl⟩
  have hSp : S ∉ p.asIdeal := by
    intro hS
    rw [hSdef] at hS
    obtain ⟨g, hg, hgp⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).mp hS
    exact ht g hg hgp
  have hSs : ∀ g ∈ s, algebraMap (𝓞 F) (𝓞 K) S * g ∈ Algebra.adjoin (𝓞 F) {j} := by
    intro g hg
    rw [hSdef, ← Finset.mul_prod_erase s t hg, map_mul, mul_comm (algebraMap _ _ (t g)),
      mul_assoc]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hkey g hg)
  have hSb : ∀ b : 𝓞 K, algebraMap (𝓞 F) (𝓞 K) S * b ∈ Algebra.adjoin (𝓞 F) {j} := by
    intro b
    have hb : b ∈ Submodule.span (𝓞 F) (s : Set (𝓞 K)) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem g hg => exact hSs g hg
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [mul_smul_comm]
      exact Subalgebra.smul_mem _ ha c
  have hc : algebraMap (𝓞 F) (𝓞 K) S ∈ conductor (𝓞 F) j := mem_conductor_iff.mpr hSb
  have hle : Ideal.span {S} ^ 2 ≤ Ideal.relNorm (𝓞 F) (conductor (𝓞 F) j) := by
    rw [← h2, ← relNorm_span_algebraMap]
    exact Ideal.relNorm_mono _ ((Ideal.span_singleton_le_iff_mem _).mpr hc)
  intro hp
  apply hSp
  have h2m : S ^ 2 ∈ p.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_pow]
    exact hle.trans hp
  exact p.isPrime.mem_of_pow_mem 2 h2m

end B0200
