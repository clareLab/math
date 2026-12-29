module

public import B0187.Envelope.Localization
public import B0187.Envelope.TwoGenerators
public import B0187.Statements.Definitions

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u v

variable {A : Type u} [Ring A]

theorem generators_mem_closure (β : ℕ → A) :
    translation 1 ∈ Subring.closure (envelopeGenerators β) ∧
      translation (-1) ∈ Subring.closure (envelopeGenerators β) ∧
      parityProjection ∈ Subring.closure (envelopeGenerators β) :=
  ⟨Subring.subset_closure (by simp [envelopeGenerators]),
    Subring.subset_closure (by simp [envelopeGenerators]),
    Subring.subset_closure (by simp [envelopeGenerators])⟩

theorem envelopeSubring_eq_closure (β : ℕ → A) (hβ : ∀ e, e < 2 → β e = 0) :
    envelopeSubring β = Subring.closure {firstGenerator, secondGenerator β} := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  refine le_antisymm (Subring.closure_le.2 (envelopeGenerators_subset_closure (A := A) _ β hβ
    (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))))
    (Subring.closure_le.2 ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact firstGenerator_mem _ h₁ h₂ hE
  · exact secondGenerator_mem _ β Subring.subset_closure

theorem envelopeSubalgebra_eq_adjoin (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : ∀ e, e < 2 → β e = 0) :
    envelopeSubalgebra k β = Algebra.adjoin k {firstGenerator, secondGenerator β} := by
  refine le_antisymm (Algebra.adjoin_le (envelopeGenerators_subset_closure
    (Algebra.adjoin k {firstGenerator, secondGenerator β}).toSubring β hβ
    (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))) (Algebra.adjoin_le ?_)
  have hgen : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  have h₁ : translation 1 ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact firstGenerator_mem _ h₁ h₂ hE
  · exact secondGenerator_mem _ β hgen

def envelopeRingHom (β : ℕ → A) (hβ : Function.Surjective β) : A →+* envelopeSubring β :=
  (scalar : A →+* Operator A).codRestrict _ (scalar_mem_envelopeSubring β hβ)

def envelopeAlgHom (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) : A →ₐ[k] envelopeSubalgebra k β :=
  (scalarAlgHom (k := k)).codRestrict _ (scalar_mem_envelopeSubalgebra k β hβ)

theorem envelopeRingHom_injective (β : ℕ → A) (hβ : Function.Surjective β) :
    Function.Injective (envelopeRingHom β hβ) := fun _ _ h =>
  scalar_injective (congrArg Subtype.val h)

theorem envelopeAlgHom_injective (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) : Function.Injective (envelopeAlgHom k β hβ) :=
  fun _ _ h => scalar_injective (congrArg Subtype.val h)

theorem isGeneratedAsRing_envelopeSubring (β : ℕ → A) (hβ : ∀ e, e < 2 → β e = 0) :
    IsGeneratedAsRing 2 (envelopeSubring β) := by
  have hJ : firstGenerator ∈ envelopeSubring β := by
    rw [envelopeSubring_eq_closure β hβ]
    exact Subring.subset_closure (by simp)
  have hB : secondGenerator β ∈ envelopeSubring β := by
    rw [envelopeSubring_eq_closure β hβ]
    exact Subring.subset_closure (by simp)
  set g : Fin 2 → envelopeSubring β := ![⟨firstGenerator, hJ⟩, ⟨secondGenerator β, hB⟩]
  refine ⟨g, eq_top_iff.2 fun x _ => ?_⟩
  have hle : envelopeSubring β ≤
      (Subring.closure (Set.range g)).map (envelopeSubring β).subtype := by
    refine (envelopeSubring_eq_closure β hβ).le.trans (Subring.closure_le.2 ?_)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact Subring.mem_map.2 ⟨g 0, Subring.subset_closure ⟨0, rfl⟩, rfl⟩
    · exact Subring.mem_map.2 ⟨g 1, Subring.subset_closure ⟨1, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hle x.2)
  rwa [show y = x from Subtype.ext hyx] at hy

theorem isGeneratedAsAlgebra_envelopeSubalgebra (k : Type v) [Field k] [Algebra k A]
    (β : ℕ → A) (hβ : ∀ e, e < 2 → β e = 0) :
    IsGeneratedAsAlgebra k 2 (envelopeSubalgebra k β) := by
  have hJ : firstGenerator ∈ envelopeSubalgebra k β := by
    rw [envelopeSubalgebra_eq_adjoin k β hβ]
    exact Algebra.subset_adjoin (by simp)
  have hB : secondGenerator β ∈ envelopeSubalgebra k β := by
    rw [envelopeSubalgebra_eq_adjoin k β hβ]
    exact Algebra.subset_adjoin (by simp)
  set g : Fin 2 → envelopeSubalgebra k β := ![⟨firstGenerator, hJ⟩, ⟨secondGenerator β, hB⟩]
  refine ⟨g, eq_top_iff.2 fun x _ => ?_⟩
  have hle : envelopeSubalgebra k β ≤
      (Algebra.adjoin k (Set.range g)).map (envelopeSubalgebra k β).val := by
    refine (envelopeSubalgebra_eq_adjoin k β hβ).le.trans (Algebra.adjoin_le ?_)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact Subalgebra.mem_map.2 ⟨g 0, Algebra.subset_adjoin ⟨0, rfl⟩, rfl⟩
    · exact Subalgebra.mem_map.2 ⟨g 1, Algebra.subset_adjoin ⟨1, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 (hle x.2)
  rwa [show y = x from Subtype.ext hyx] at hy

open Finsupp in
theorem idealContraction_subring (β : ℕ → A) (S : Subring (Operator A))
    (hgen : envelopeGenerators β ⊆ S) (hsc : ∀ a, scalar a ∈ S)
    (hLC : S ≤ locallyConstantSubring) :
    HasIdealIntersectionAndSurjectiveContraction
      ((scalar : A →+* Operator A).codRestrict S hsc) := by
  constructor
  · intro I
    refine ⟨coefficientIdeal S I, TwoSidedIdeal.ext fun a => ?_⟩
    rw [TwoSidedIdeal.mem_comap, mem_coefficientIdeal]
    change (∀ y z, scalar a (single y 1) z ∈ I) ↔ a ∈ I
    constructor
    · exact fun h => by simpa only [scalar_single, mul_one, single_eq_same] using h 0 0
    · intro ha y z
      simp only [scalar_single, mul_one, single_apply]
      split_ifs
      · exact ha
      · exact zero_mem I
  · intro I hI
    obtain ⟨⟨F, hFS⟩, hFI, hF⟩ : ∃ F ∈ I, F ≠ 0 := by
      by_contra! h
      exact hI (le_bot_iff.1 fun x hx => (TwoSidedIdeal.mem_bot _).2 (h x hx))
    obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
    have hle := Subring.closure_le.mpr hgen
    obtain ⟨c, hc, n, L, R, hL, hR, hsum⟩ := exists_scalar_eq_sum S
      (hle h₁) (hle h₂) (hle hE) hLC hFS (fun h => hF (Subtype.ext h))
    refine ⟨c, hc, ?_⟩
    have he : (⟨scalar c, hsc c⟩ : S) = ∑ t ∈ Finset.range n,
        (⟨L t, hL t⟩ : S) * ⟨F, hFS⟩ * ⟨R t, hR t⟩ := Subtype.ext (by simp [hsum])
    change (⟨scalar c, hsc c⟩ : S) ∈ I
    rw [he]
    exact sum_mem fun t _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hFI)

theorem isSimpleRing_envelopeSubring_iff (β : ℕ → A) (hβ : Function.Surjective β) :
    IsSimpleRing (envelopeSubring β) ↔ IsSimpleRing A := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  constructor
  · intro _
    exact isSimpleRing_of_isSimpleRing_subring _ (scalar_mem_envelopeSubring β hβ)
  · intro _
    exact isSimpleRing_subring _ h₁ h₂ hE (scalar_mem_envelopeSubring β hβ)
      (envelopeSubring_le_locallyConstant β)

theorem isSimpleRing_envelopeSubalgebra_iff (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) :
    IsSimpleRing (envelopeSubalgebra k β) ↔ IsSimpleRing A := by
  have hgen : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  have h₁ : translation 1 ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  constructor
  · intro h
    have : IsSimpleRing (envelopeSubalgebra k β).toSubring := h
    exact isSimpleRing_of_isSimpleRing_subring (envelopeSubalgebra k β).toSubring
      (scalar_mem_envelopeSubalgebra k β hβ)
  · intro _
    exact isSimpleRing_subring _ h₁ h₂ hE (scalar_mem_envelopeSubalgebra k β hβ)
      (envelopeSubalgebra_le_locallyConstant k β)

theorem hasSameCentre_envelopeRingHom (β : ℕ → A) (hβ : Function.Surjective β) :
    HasSameCentre (envelopeRingHom β hβ) := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  intro d
  exact mem_center_subring_iff β _ h₁ h₂ hE (scalar_mem_envelopeSubring β hβ)
    (Subring.closure_mono Set.subset_union_left) d

theorem hasSameCentre_envelopeAlgHom (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) :
    HasSameCentre ((envelopeAlgHom k β hβ : A →ₐ[k] envelopeSubalgebra k β) :
      A →+* envelopeSubalgebra k β) := by
  have hgen : envelopeGenerators β ⊆ (envelopeSubalgebra k β).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  have h₁ : translation 1 ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ (envelopeSubalgebra k β).toSubring :=
    hgen (by simp [envelopeGenerators])
  have hS : (envelopeSubalgebra k β).toSubring ≤
      Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) := by
    rw [envelopeSubalgebra, Algebra.adjoin_eq_ring_closure]
    refine Subring.closure_mono (Set.union_subset ?_ Set.subset_union_left)
    rintro _ ⟨c, rfl⟩
    exact Set.mem_union_right _ ⟨algebraMap k A c, (algebraMap_operator c).symm⟩
  intro d
  exact mem_center_subring_iff β (envelopeSubalgebra k β).toSubring h₁ h₂ hE
    (scalar_mem_envelopeSubalgebra k β hβ) hS d

end

end B0187
