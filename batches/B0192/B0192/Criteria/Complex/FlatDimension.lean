module

public import B0192.Criteria.SubgroupFlatDimension
public import B0192.Criteria.Fox.FlatDimension
public import B0192.Criteria.Complex.Theorems

public section

namespace B0192

open MonoidAlgebra

universe u

variable {H G k : Type u} [Group H] [Group G] [Field k]

theorem exists_linnell_flatDimension_of_injective (f : H →* G) (hf : Function.Injective f)
    (E : DivRep ((groupAlgebra k G).sub ⊤)) (hE : (groupAlgebra k G).IsHughesFree ⊤ E)
    (hd : HasRightFlatDimensionLEOne ((groupAlgebra k G).totalMap E)) :
    ∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra k H →+* D),
      Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
      (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
        (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2)))
          (fun i => φ (single (g i) 1))) ∧ HasRightFlatDimensionLEOne φ := by
  let X := groupAlgebra k G
  let r := mapDomainRingHom k f
  let p := (X.totalMap E).comp r
  let B := Subfield.closure (Set.range p)
  let φ := p.codRestrict B (fun x => Subfield.subset_closure (Set.mem_range_self x))
  have hr (h : H) (a : k) : r (single h a) = single (f h) a := mapDomain_single
  refine ⟨B, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · intro x y he
    have hh : p x = p y := congrArg Subtype.val he
    have hxy : r x = r y := congrArg Subtype.val (hE.2.1 hh)
    ext i
    have h (z : MonoidAlgebra k H) : (r z).coeff (f i) = z.coeff i :=
      Finsupp.mapDomain_apply_of_injective hf z.coeff i
    rw [← h x, ← h y, hxy]
  · have hb : B ≤ (Subfield.closure (Set.range φ)).map B.subtype := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨x, rfl⟩
      exact Subfield.mem_map.mpr ⟨φ x, Subfield.subset_closure (Set.mem_range_self x), rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, he⟩ := Subfield.mem_map.mp (hb x.2)
    rwa [show y = x from Subtype.ext he] at hy
  · intro L n g hg
    let V := X.coefficientField E (L.map f)
    let W := Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2))
    have hw : W ≤ V.comap B.subtype := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨⟨a, b⟩, rfl⟩
      change X.totalMap E (r (single a.val b)) ∈ V
      rw [hr]
      refine Subfield.subset_closure ⟨X.topInclusion (single (f a.val) b), ?_, rfl⟩
      have hh := mul_mem (X.coeff_mem_sub (L.map f) b)
        (X.unit_mem_sub (show f a.val ∈ L.map f from ⟨_, a.2, rfl⟩))
      have he : single (1 : G) b * single (f a.val) (1 : k) = single (f a.val) b := by
        rw [single_mul_single, one_mul, mul_one]
      rw [← he]
      exact hh
    let u (i : Fin n) : (⊤ : Subgroup G) := ⟨f (g i), Subgroup.mem_top _⟩
    have hu : ∀ i j, (u i).val * (u j).val⁻¹ ∈ L.map f → i = j := by
      rintro i j ⟨a, ha, he⟩
      apply hg
      have h : a = g i * (g j)⁻¹ := hf (by rw [map_mul, map_inv]; exact he)
      rwa [← h]
    have hl := (X.isLinnell_of_isHughesFree hE).2.2 (L.map f) le_top n u hu
    rw [linearIndependent_iff'] at hl ⊢
    intro s c hc i hi
    let d (j : Fin n) : V := ⟨((c j : B) : E.D), hw (c j).2⟩
    have he : ∑ j ∈ s, d j • E.map (X.subUnit ⊤ (u j)) = 0 := by
      have hh := congrArg B.subtype hc
      rw [map_sum, map_zero] at hh
      rw [← hh]
      apply Finset.sum_congr rfl
      intro j _
      change ((c j : B) : E.D) * E.map (X.subUnit ⊤ (u j)) =
        B.subtype ((c j : B) * φ (single (g j) 1))
      rw [map_mul]
      change _ = ((c j : B) : E.D) * X.totalMap E (r (single (g j) 1))
      rw [hr]
      rfl
    have h0 : ((c i : B) : E.D) = 0 := congrArg Subtype.val (hl s d he i hi)
    exact Subtype.ext (show (c i : B) = 0 from Subtype.ext h0)
  exact HasRightFlatDimensionLEOne.of_comp φ B.subtype
    (HasRightFlatDimensionLEOne.of_injective _ hd f hf)

theorem PolygonalComplex.exists_linnell_flatDimension (X : PolygonalComplex.{u}) [Finite X.D]
    (h : X.IsReducible) (hn : X.HasNoProperPowers) (k : Type u) [Field k]
    (j : H →* X.Presentation Set.univ) (hj : Function.Injective j) :
    ∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra k H →+* D),
      Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
      (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
        (∀ i l, g i * (g l)⁻¹ ∈ L → i = l) →
        LinearIndependent
          (Subfield.closure (Set.range fun t : L × k => φ (single t.1.val t.2)))
          (fun i => φ (single (g i) 1))) ∧ HasRightFlatDimensionLEOne φ := by
  let G := X.Presentation Set.univ
  let T := (⊤ : Subgroup G)
  let r (a : X.D) := (X.boundary a).word
  have he : (X.projection Set.univ).ker = Subgroup.normalClosure (Set.range r) := by
    rw [PolygonalComplex.projection, QuotientGroup.ker_mk', PolygonalComplex.relations,
      Set.image_univ]
  have hg := PolygonalComplex.presentation_embedding hn (fun S _ => h S)
    Set.univ Set.finite_univ
  obtain ⟨E, hE⟩ := (hg T).2 k (groupAlgebra k T)
  have hl := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hg T)).1
  have hd := flatDimension_of_fox_derivatives (X.projection Set.univ) r
    (X.projection_surjective _) he hl
    (fun S hS => PolygonalComplex.exists_derivative_of_reducible k hn h Set.univ
      Set.finite_univ S hS (Set.subset_univ _)) T E hE
  let e : G ≃* T := Subgroup.topEquiv.symm
  exact exists_linnell_flatDimension_of_injective (e.toMonoidHom.comp j)
    (e.injective.comp hj) E hE hd

theorem complexFlatDimension : ComplexFlatDimension.{u} := by
  intro X _ h hn x H k _
  let A := X.loops Set.univ x
  exact X.exists_linnell_flatDimension h hn k (A.subtype.comp H.subtype)
    (A.subtype_injective.comp H.subtype_injective)


end B0192
