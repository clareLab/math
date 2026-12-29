module

public import B0183.ProP.FiniteRepresentation
public import B0183.Series.ShiftRank

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter Series IsLocalRing

universe u v w t

theorem finrank_range_entry_le {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {a c : ℕ} (A : Mat (Module.End K V) a c)
    (i : Fin a) (j : Fin c) :
    Module.finrank K (LinearMap.range (A i j)) ≤
      Module.finrank K (LinearMap.range (operatorMatrixMap A)) := by
  let L : (Fin a → V) →ₗ[K] V := LinearMap.proj i
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le L
    (LinearMap.range (operatorMatrixMap A)))
  rintro _ ⟨z, rfl⟩
  refine Submodule.mem_map.mpr ⟨_, LinearMap.mem_range_self _ (Pi.single j z), ?_⟩
  change operatorMatrixMap A (Pi.single j z) i = _
  rw [operatorMatrixMap_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, map_zero]

theorem exists_injective_aeval (k : Type u) [Field k] (ι : Type w) :
    ∃ (K : Type (max u w)) (_ : Field K) (_ : Algebra k K) (g : ι → K),
      Function.Injective (MvPolynomial.aeval g : MvPolynomial ι k →ₐ[k] K) := by
  let P := MvPolynomial ι k
  let K := FractionRing P
  let φ : P →ₐ[k] K := IsScalarTower.toAlgHom k P K
  let g : ι → K := fun i => φ (MvPolynomial.X i)
  have he : MvPolynomial.aeval g = φ := by
    ext i
    rw [MvPolynomial.aeval_X]
  refine ⟨K, inferInstance, inferInstance, g, ?_⟩
  rw [he]
  exact IsFractionRing.injective P K

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {X : Type w} {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) (φ : R →+* k)
  {a c : ℕ} (F : Mat (Series R X) a c)

theorem eventually_sub_le_normalizedRank_of_coeff {i : Fin a} {j : Fin c} {v : List X}
    (hv : φ ((F i j).coeff v) ≠ 0) (hl : ∀ w : List X, w.length < v.length →
      φ ((F i j).coeff w) = 0) (m : ℕ) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ((m - v.length : ℕ) : ℝ) ≤
      normalizedRank ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map
        (toLocalization G R)) U * m := by
  classical
  obtain ⟨K, _, _, g, hg⟩ := exists_injective_aeval k (ℕ × X)
  let J := v.toFinset
  let ψ : Series k X →+* Module.End K (Fin m → K) := shiftEvaluation m J g
  have hc : ∀ r, ψ (C r) = scalarEnd K (Fin m → K) r :=
    fun r => LinearMap.ext (shiftEvaluation_C m J g r)
  have hJ : v ∈ words J v.length :=
    mem_words.mpr ⟨rfl, fun x hx => List.mem_toFinset.mpr hx⟩
  have hh := finrank_shiftEvaluation (f := mapRingHom φ (F i j)) m J g hg hJ hv hl
  have h := hh.trans (finrank_range_entry_le ((F.map (mapRingHom φ)).map ψ) i j)
  filter_upwards [eventually_finrank_operatorMatrixMap_le hp hG b φ ψ hc m J
    (shiftEvaluation_eq_zero m J g)] with U hU
  have hr := hU F
  rw [Module.finrank_fin_fun] at hr
  exact (Nat.cast_le.mpr h).trans hr

theorem eventually_normalizedRank_ge_one {i : Fin a} {j : Fin c}
    (hf : Series.map φ (F i j) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), 1 - ε ≤
      normalizedRank ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map
        (toLocalization G R)) U := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List X, w.length = n ∧ φ ((F i j).coeff w) ≠ 0 := by
    by_contra! h
    exact hf (Series.ext fun w => h _ w rfl)
  obtain ⟨v, hv, hne⟩ := Nat.find_spec hex
  have hl : ∀ w : List X, w.length < v.length → φ ((F i j).coeff w) = 0 := by
    intro w hw
    by_contra hn
    exact Nat.find_min hex (hw.trans_eq hv) ⟨w, rfl, hn⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((v.length : ℝ) / ε)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hd := (div_lt_iff₀ hε).mp hm
  filter_upwards [eventually_sub_le_normalizedRank_of_coeff hp hG b φ F hne hl m] with U hU
  apply le_of_mul_le_mul_right _ hm'
  have hs : (m : ℝ) - v.length ≤ ((m - v.length : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m - v.length + v.length by omega)
  linarith

end B0183
