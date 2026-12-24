module

public import B0081.Burnside.OrbitPolynomial
public import B0081.Permutation.Symmetric
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace B0081

open MulAction Polynomial Finset Pointwise

open scoped Classical

variable {Γ : Type*} [Group Γ] {S : Type*} [MulAction Γ S] [Fintype S]

section Orbits

theorem isStable_orbitFinset (K : Subgroup Γ) (s : S) : IsStable K (orbitFinset K s) := by
  intro g hg t ht
  obtain ⟨h, rfl⟩ := mem_orbitFinset.mp ht
  exact mem_orbitFinset.mpr ⟨⟨g, hg⟩ * h, mul_smul _ _ _⟩

theorem image_orbitFinset_eq_insert {K : Subgroup Γ} {U : Finset S} {s : S}
    (hs : s ∈ U) : U.image (orbitFinset K) =
      insert (orbitFinset K s) ((U \ orbitFinset K s).image (orbitFinset K)) := by
  ext O
  simp only [mem_image, mem_insert, mem_sdiff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases htO : t ∈ orbitFinset K s
    · exact Or.inl (orbitFinset_eq htO)
    · exact Or.inr ⟨t, ⟨ht, htO⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨ht, _⟩, rfl⟩)
    · exact ⟨s, hs, rfl⟩
    · exact ⟨t, ht, rfl⟩

theorem orbitFinset_notMem_image {K : Subgroup Γ} (U : Finset S) (s : S) :
    orbitFinset K s ∉ (U \ orbitFinset K s).image (orbitFinset K) := by
  rw [mem_image]
  rintro ⟨t, ht, h⟩
  apply (mem_sdiff.mp ht).2
  rw [← h]
  exact self_mem_orbitFinset K t

end Orbits

section Reflect

def reflectedOrbitPolynomial (K : Subgroup Γ) (U : Finset S) : ℤ[X] :=
  ∏ O ∈ U.image (orbitFinset K), (1 - X ^ O.card)

theorem reflectedOrbitPolynomial_empty (K : Subgroup Γ) :
    reflectedOrbitPolynomial K (∅ : Finset S) = 1 := by
  simp [reflectedOrbitPolynomial]

theorem reflectedOrbitPolynomial_eq {K : Subgroup Γ} {U : Finset S} {s : S}
    (hs : s ∈ U) : reflectedOrbitPolynomial K U = (1 - X ^ (orbitFinset K s).card) *
      reflectedOrbitPolynomial K (U \ orbitFinset K s) := by
  rw [reflectedOrbitPolynomial, image_orbitFinset_eq_insert hs,
    prod_insert (orbitFinset_notMem_image U s), reflectedOrbitPolynomial]

theorem orbitPolynomial_eq {K : Subgroup Γ} {U : Finset S} {s : S}
    (hs : s ∈ U) : orbitPolynomial K U = (X ^ (orbitFinset K s).card - 1) *
      orbitPolynomial K (U \ orbitFinset K s) := by
  rw [orbitPolynomial, image_orbitFinset_eq_insert hs,
    prod_insert (orbitFinset_notMem_image U s), orbitPolynomial]

theorem card_eq_card_orbitFinset_add {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) {s : S}
    (hs : s ∈ U) : U.card = (orbitFinset K s).card + (U \ orbitFinset K s).card := by
  rw [card_sdiff_of_subset (orbitFinset_subset hU hs)]
  have := card_le_card (orbitFinset_subset hU hs)
  omega

theorem IsStable.induction {K : Subgroup Γ} {P : Finset S → Prop} (empty : P ∅)
    (step : ∀ U s, IsStable K U → s ∈ U → IsStable K (U \ orbitFinset K s) →
      P (U \ orbitFinset K s) → P U) :
    ∀ U, IsStable K U → P U := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
  intro hU
  rcases U.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact empty
  have hU' := isStable_sdiff hU (isStable_orbitFinset K s)
  exact step U s hU hs hU'
    (ih _ (sdiff_ssubset (orbitFinset_subset hU hs) ⟨s, self_mem_orbitFinset K s⟩) hU')

theorem natDegree_orbitPolynomial_le (K : Subgroup Γ) :
    ∀ U : Finset S, IsStable K U → (orbitPolynomial K U).natDegree ≤ U.card := by
  refine IsStable.induction (by simp [orbitPolynomial_empty]) fun U s hU hs _ ih ↦ ?_
  rw [orbitPolynomial_eq hs, card_eq_card_orbitFinset_add hU hs]
  refine (natDegree_mul_le).trans (add_le_add ?_ ih)
  refine (natDegree_sub_le _ _).trans ?_
  simp

theorem reflect_orbitPolynomial (K : Subgroup Γ) :
    ∀ U : Finset S, IsStable K U →
      reflect U.card (orbitPolynomial K U) = reflectedOrbitPolynomial K U := by
  refine IsStable.induction (by simp [orbitPolynomial_empty, reflectedOrbitPolynomial_empty])
    fun U s hU hs hU' ih ↦ ?_
  have hdeg : (X ^ (orbitFinset K s).card - 1 : ℤ[X]).natDegree ≤ (orbitFinset K s).card :=
    (natDegree_sub_le _ _).trans (by simp)
  rw [orbitPolynomial_eq hs, reflectedOrbitPolynomial_eq hs,
    card_eq_card_orbitFinset_add hU hs,
    reflect_mul _ _ hdeg (natDegree_orbitPolynomial_le K _ hU'),
    ih, reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self,
    pow_zero, ← C_1, reflect_C, C_1, one_mul]

end Reflect

section Counting

def invariantFunctions (K : Subgroup Γ) (U : Finset S) (k : ℕ) : Finset (S → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (k + 1)).filter fun f ↦
    (∀ t ∉ U, f t = 0) ∧ (∀ g ∈ K, ∀ t, f (g • t) = f t) ∧ ∑ t, f t = k

theorem mem_invariantFunctions {K : Subgroup Γ} {U : Finset S} {k : ℕ} {f : S → ℕ} :
    f ∈ invariantFunctions K U k ↔
      (∀ t ∉ U, f t = 0) ∧ (∀ g ∈ K, ∀ t, f (g • t) = f t) ∧ ∑ t, f t = k := by
  rw [invariantFunctions, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun t ↦ mem_range.mpr ?_, h⟩⟩
  have := single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_univ t)
  omega

def indicatorFunction (O : Finset S) : S → ℕ := fun t ↦ if t ∈ O then 1 else 0

theorem sum_indicatorFunction (O : Finset S) : ∑ t, indicatorFunction O t = O.card := by
  simp [indicatorFunction]

theorem card_invariantFunctions {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) {s : S}
    (hs : s ∈ U) (k : ℕ) : (invariantFunctions K U k).card =
      (invariantFunctions K (U \ orbitFinset K s) k).card +
        if (orbitFinset K s).card ≤ k then
          (invariantFunctions K U (k - (orbitFinset K s).card)).card else 0 := by
  set O := orbitFinset K s
  have hO := isStable_orbitFinset K s
  have hconst : ∀ f ∈ invariantFunctions K U k, ∀ t ∈ O, f t = f s := by
    intro f hf t ht
    obtain ⟨g, rfl⟩ := mem_orbitFinset.mp ht
    exact (mem_invariantFunctions.mp hf).2.1 g g.2 s
  rw [← card_filter_add_card_filter_not (s := invariantFunctions K U k) (fun f : S → ℕ ↦ f s = 0)]
  congr 1
  · congr 1
    ext f
    simp only [mem_filter, mem_invariantFunctions, mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨fun t ht ↦ ?_, h2, h3⟩
      by_cases htU : t ∈ U
      · rw [hconst f (mem_invariantFunctions.mpr ⟨h1, h2, h3⟩) t (ht htU), h4]
      · exact h1 t htU
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun t ht ↦ h1 t fun h ↦ (ht h).elim, h2, h3⟩, h1 s fun _ ↦ ?_⟩
      exact self_mem_orbitFinset K s
  · split_ifs with hk
    · refine card_nbij' (fun f t ↦ f t - indicatorFunction O t)
        (fun f t ↦ f t + indicatorFunction O t) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [coe_filter, Set.mem_ofPred_eq] at hf
        obtain ⟨hf, hfs⟩ := hf
        have hfU := mem_invariantFunctions.mp hf
        have hle : ∀ t, indicatorFunction O t ≤ f t := by
          intro t
          by_cases ht : t ∈ O
          · simp only [indicatorFunction, ht, ↓reduceIte]
            rw [hconst f hf t ht]
            omega
          · simp [indicatorFunction, ht]
        refine mem_coe.mpr (mem_invariantFunctions.mpr ⟨fun t ht ↦ ?_, fun g hg t ↦ ?_, ?_⟩)
        · show f t - indicatorFunction O t = 0
          rw [hfU.1 t ht]
          exact Nat.zero_sub _
        · have hgO : g • t ∈ O ↔ t ∈ O := ⟨fun h ↦ by
            simpa using hO g⁻¹ (K.inv_mem hg) _ h, fun h ↦ hO g hg t h⟩
          simp only [indicatorFunction, hgO, hfU.2.1 g hg t]
        · rw [sum_tsub_distrib _ fun t _ ↦ hle t, hfU.2.2, sum_indicatorFunction]
      · intro f hf
        have hfU := mem_invariantFunctions.mp (mem_coe.mp hf)
        simp only [coe_filter, Set.mem_ofPred_eq]
        refine ⟨mem_invariantFunctions.mpr ⟨fun t ht ↦ ?_, fun g hg t ↦ ?_, ?_⟩, ?_⟩
        · have htO : t ∉ O := fun h ↦ ht (orbitFinset_subset hU hs h)
          simp [hfU.1 t ht, indicatorFunction, htO]
        · have hgO : g • t ∈ O ↔ t ∈ O := ⟨fun h ↦ by
            simpa using hO g⁻¹ (K.inv_mem hg) _ h, fun h ↦ hO g hg t h⟩
          simp only [indicatorFunction, hgO, hfU.2.1 g hg t]
        · rw [sum_add_distrib, hfU.2.2, sum_indicatorFunction]
          omega
        · have hsO : s ∈ O := self_mem_orbitFinset K s
          simp [indicatorFunction, hsO]
      · intro f hf
        simp only [coe_filter, Set.mem_ofPred_eq] at hf
        obtain ⟨hf, hfs⟩ := hf
        funext t
        by_cases ht : t ∈ O
        · simp only [indicatorFunction, ht, ↓reduceIte]
          rw [hconst f hf t ht]
          omega
        · simp [indicatorFunction, ht]
      · intro f _
        funext t
        simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro f hf hfs
      apply hk
      have hfU := mem_invariantFunctions.mp hf
      have : ∑ t ∈ O, f t ≤ ∑ t, f t := sum_le_sum_of_subset (subset_univ O)
      rw [sum_congr rfl (hconst f hf), sum_const, smul_eq_mul, hfU.2.2] at this
      have h1 : 1 ≤ f s := Nat.one_le_iff_ne_zero.mpr hfs
      nlinarith

def invariantSeries (K : Subgroup Γ) (U : Finset S) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ ((invariantFunctions K U k).card : ℤ)

theorem invariantSeries_empty (K : Subgroup Γ) : invariantSeries K (∅ : Finset S) = 1 := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [invariantSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have h : invariantFunctions K (∅ : Finset S) k = if k = 0 then {0} else ∅ := by
    ext f
    rw [mem_invariantFunctions]
    split_ifs with hk
    · rw [mem_singleton]
      constructor
      · rintro ⟨h1, -, -⟩
        exact funext fun t ↦ h1 t (notMem_empty t)
      · rintro rfl
        simp [hk]
    · constructor
      · rintro ⟨h1, -, h3⟩
        exact absurd (h3.symm.trans (sum_eq_zero fun t _ ↦ h1 t (notMem_empty t))) hk
      · intro h
        exact absurd h (notMem_empty f)
  rw [h]
  split_ifs <;> simp

theorem one_sub_mul_invariantSeries {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) {s : S}
    (hs : s ∈ U) : (1 - PowerSeries.X ^ (orbitFinset K s).card) * invariantSeries K U =
      invariantSeries K (U \ orbitFinset K s) := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  refine PowerSeries.ext fun k ↦ ?_
  rw [map_add, PowerSeries.coeff_X_pow_mul', invariantSeries, invariantSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, card_invariantFunctions hU hs k]
  split_ifs <;> simp [PowerSeries.coeff_mk]

theorem reflectedOrbitPolynomial_mul_invariantSeries (K : Subgroup Γ) :
    ∀ U : Finset S, IsStable K U →
      (reflectedOrbitPolynomial K U : PowerSeries ℤ) * invariantSeries K U = 1 := by
  refine IsStable.induction ?_ fun U s hU hs _ ih ↦ ?_
  · rw [reflectedOrbitPolynomial_empty, invariantSeries_empty, Polynomial.coe_one, one_mul]
  rw [reflectedOrbitPolynomial_eq hs, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, mul_comm (_ - _), mul_assoc,
    one_sub_mul_invariantSeries hU hs, ih]

end Counting

section Marks

theorem marks_monomialsOfDegree (K : Subgroup Γ) (k : ℕ) :
    marks Γ (monomialsOfDegree S k) K = ((invariantFunctions K (univ : Finset S) k).card : ℤ) := by
  rw [marks]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun d ↦ ⟨⇑d.1.1, mem_invariantFunctions.mpr ⟨fun t ht ↦ (ht (mem_univ t)).elim,
        fun g hg t ↦ ?_, ?_⟩⟩
      invFun := fun f ↦ ⟨⟨Finsupp.equivFunOnFinite.symm f.1, ?_⟩, ?_⟩
      left_inv := fun d ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm_apply_apply _
      right_inv := fun f ↦ by
        apply Subtype.ext
        exact Finsupp.equivFunOnFinite.apply_symm_apply _ }
  · have h := congrArg (fun e : monomialsOfDegree S k ↦ e.1 t)
      (mem_fixedPoints_subgroup.mp d.2 g⁻¹ (K.inv_mem hg))
    simp only [smul_monomialsOfDegree_apply, inv_inv] at h
    exact h
  · rw [← Finsupp.degree_eq_sum]
    exact d.1.2
  · simpa [Finsupp.degree_eq_sum] using (mem_invariantFunctions.mp f.2).2.2
  · refine mem_fixedPoints_subgroup.mpr fun g hg ↦ Subtype.ext (Finsupp.ext fun t ↦ ?_)
    change Finsupp.equivMapDomain (MulAction.toPerm g) (Finsupp.equivFunOnFinite.symm f.1) t =
      Finsupp.equivFunOnFinite.symm f.1 t
    rw [Finsupp.equivMapDomain_apply, Finsupp.coe_equivFunOnFinite_symm]
    exact (mem_invariantFunctions.mp f.2).2.1 g⁻¹ (K.inv_mem hg) t

theorem sum_coeff_reflect_mul_marks (K : Subgroup Γ) (m : ℕ) :
    ∑ i ∈ range (m + 1),
      (reflect (Fintype.card S) (orbitPolynomial K (univ : Finset S))).coeff i *
        marks Γ (monomialsOfDegree S (m - i)) K = if m = 0 then 1 else 0 := by
  have hst : IsStable K (univ : Finset S) := fun _ _ s _ ↦ mem_univ _
  have h := congrArg (PowerSeries.coeff m)
    (reflectedOrbitPolynomial_mul_invariantSeries K (univ : Finset S) hst)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← h, ← card_univ, reflect_orbitPolynomial K univ hst]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_coe, invariantSeries, PowerSeries.coeff_mk, marks_monomialsOfDegree]

end Marks

end B0081
