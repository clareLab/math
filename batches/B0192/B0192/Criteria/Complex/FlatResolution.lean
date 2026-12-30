module

public import B0192.Criteria.Complex.FlatDimension
public import B0192.CrossedProduct.ExtensionClosure
public import B0192.CrossedProduct.LinnellHughesFree

public section

namespace B0192

open MonoidAlgebra

universe u

theorem flatDimension_iff_exact {R D : Type u} [Ring R] [DivisionRing D] (φ : R →+* D) :
    HasRightFlatDimensionLEOne φ ↔
      ∀ (T I J L : Type u) (d : (T →₀ R) →ₗ[R] (I →₀ R))
        (g : (I →₀ R) →ₗ[R] (J →₀ R)) (f : (J →₀ R) →ₗ[R] (L →₀ R)),
        d.range = g.ker → g.range = f.ker →
          (freeScalarExtension φ d).range = (freeScalarExtension φ g).ker := by
  constructor
  · intro h T I J L d g f hd hg
    rw [freeScalarExtension_range, hd]
    exact (h I J L g f hg).symm
  intro h I J L g f hg
  let d := Finsupp.linearCombination R g.ker.subtype
  have hd : d.range = g.ker := by
    unfold d
    rw [Finsupp.range_linearCombination]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact x.2
    exact fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  rw [← h _ _ _ _ d g f hd hg, freeScalarExtension_range]
  exact congrArg (fun U : Submodule R (I →₀ R) =>
    Submodule.span D (freeInclusion φ '' (U : Set (I →₀ R)))) hd

theorem isLinnell_of_single {H k D : Type u} [Group H] [Field k] [DivisionRing D]
    (φ : MonoidAlgebra k H →+* D) (hi : Function.Injective φ)
    (he : Subfield.closure (Set.range φ) = ⊤)
    (h : ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
      (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2)))
          (fun i => φ (single (g i) 1))) :
    let Y := groupAlgebra k H
    Y.IsLinnell ⊤ ⟨D, φ.comp (Y.sub ⊤).subtype⟩ := by
  intro Y
  let E : DivRep (Y.sub ⊤) := ⟨D, φ.comp (Y.sub ⊤).subtype⟩
  refine ⟨fun _ _ h' => Subtype.ext (hi h'), ?_, ?_⟩
  · have hr : Set.range φ ⊆ Set.range E.map := by
      rintro _ ⟨x, rfl⟩
      exact ⟨Y.topInclusion x, rfl⟩
    exact eq_top_iff.mpr (he.symm.trans_le (Subfield.closure_mono hr))
  intro L _ n g hg
  let W := Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2))
  have hw : Y.coefficientField E L ≤ W := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := Y.sub_subset_termSet L hs
    change φ s.val ∈ W
    rw [← ha]
    change φ (a.sum fun g b => single (1 : H) b * single g.val (1 : k)) ∈ W
    rw [map_finsuppSum, Finsupp.sum]
    refine Subfield.sum_mem _ fun t _ => ?_
    rw [single_mul_single, one_mul, mul_one]
    exact Subfield.subset_closure ⟨(t, a t), rfl⟩
  have hh := h L n (fun i => (g i).val) hg
  rw [linearIndependent_iff'] at hh ⊢
  intro s c hc i hmem
  let d (j : Fin n) : W := ⟨(c j).val, hw (c j).2⟩
  have hz : d i = 0 := hh s d hc i hmem
  exact Subtype.ext (congrArg (fun z : W => z.val) hz)

theorem PolygonalComplex.flatDimension_of_injective (X : PolygonalComplex.{u}) [Finite X.D]
    (h : X.IsReducible) (hn : X.HasNoProperPowers) {H k : Type u} [Group H] [Field k]
    (j : H →* X.Presentation Set.univ) (hj : Function.Injective j)
    (U : DivRep ((groupAlgebra k H).sub ⊤)) (hu : (groupAlgebra k H).IsHughesFree ⊤ U) :
    HasRightFlatDimensionLEOne ((groupAlgebra k H).totalMap U) := by
  obtain ⟨D, _, φ, hi, he, hl, hd⟩ := X.exists_linnell_flatDimension h hn k j hj
  let Y := groupAlgebra k H
  let E : DivRep (Y.sub ⊤) := ⟨D, φ.comp (Y.sub ⊤).subtype⟩
  have hE : Y.IsHughesFree ⊤ E :=
    Y.isHughesFree_of_isLinnell hu.1 (isLinnell_of_single φ hi he hl)
  obtain ⟨e, he', _⟩ := Y.exists_unique_ringEquiv_of_isHughesFree hu hE
  have hφ : e.toRingHom.comp (Y.totalMap U) = φ :=
    RingHom.ext fun a => he' (Y.topInclusion a)
  apply HasRightFlatDimensionLEOne.of_comp _ e.toRingHom
  rw [hφ]
  exact hd

theorem PolygonalComplex.flatDimension_of_isHughesFree (X : PolygonalComplex.{u}) [Finite X.D]
    (h : X.IsReducible) (hn : X.HasNoProperPowers) (x : X.V) {k : Type u} [Field k]
    (U : DivRep ((groupAlgebra k (X.FundamentalGroup x)).sub ⊤))
    (hu : (groupAlgebra k (X.FundamentalGroup x)).IsHughesFree ⊤ U) :
    HasRightFlatDimensionLEOne ((groupAlgebra k (X.FundamentalGroup x)).totalMap U) :=
  X.flatDimension_of_injective h hn (X.loops Set.univ x).subtype
    (X.loops Set.univ x).subtype_injective U hu

theorem PolygonalComplex.flatDimension_of_linnell (X : PolygonalComplex.{u}) [Finite X.D]
    (h : X.IsReducible) (hn : X.HasNoProperPowers) {H k D : Type u} [Group H] [Field k]
    [DivisionRing D] (j : H →* X.Presentation Set.univ) (hj : Function.Injective j)
    (φ : MonoidAlgebra k H →+* D) (hi : Function.Injective φ)
    (he : Subfield.closure (Set.range φ) = ⊤)
    (hl : ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
      (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2)))
          (fun i => φ (single (g i) 1))) :
    HasRightFlatDimensionLEOne φ := by
  obtain ⟨D₀, _, φ₀, hi₀, he₀, hl₀, hd⟩ := X.exists_linnell_flatDimension h hn k j hj
  let Y := groupAlgebra k H
  have hH : IsLocallyIndicable H := (isHughesFreeEmbeddable_of_injective j hj
    (PolygonalComplex.presentation_embedding hn (fun S _ => h S) Set.univ Set.finite_univ)).1
  have hT : IsLocallyIndicable (⊤ : Subgroup H) :=
    isLocallyIndicable_of_injective _ (⊤ : Subgroup H).subtype_injective hH
  let E : DivRep (Y.sub ⊤) := ⟨D, φ.comp (Y.sub ⊤).subtype⟩
  let E₀ : DivRep (Y.sub ⊤) := ⟨D₀, φ₀.comp (Y.sub ⊤).subtype⟩
  have hE : Y.IsHughesFree ⊤ E := Y.isHughesFree_of_isLinnell hT (isLinnell_of_single φ hi he hl)
  have hE₀ : Y.IsHughesFree ⊤ E₀ :=
    Y.isHughesFree_of_isLinnell hT (isLinnell_of_single φ₀ hi₀ he₀ hl₀)
  obtain ⟨e, he', _⟩ := Y.exists_unique_ringEquiv_of_isHughesFree hE hE₀
  have hφ : e.toRingHom.comp φ = φ₀ := RingHom.ext fun a => he' (Y.topInclusion a)
  apply HasRightFlatDimensionLEOne.of_comp _ e.toRingHom
  rw [hφ]
  exact hd


end B0192
