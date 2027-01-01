module

public import B0204.Adjoint
public import B0204.Splitting

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {E : Module.End ℚ_[2] (Space (2 * A.dimension))}
  (hE : IsCommutantIdempotent A E) (s : Splitting (2 * A.dimension) E)

theorem transfer_mem (a : SquareClass F) {c : H1 (twist A.rep (quadraticCharacter L a))}
    (hc : c ∈ componentSelmer A E a) :
    h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) c ∈
      selmer L (s.rep A.rep (commute_apply A hE.2)) A.badPrimes
        (s.conditions A.rep (commute_apply A hE.2) A.localKummer) a := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact mem_selmer_of_map (s.proj_rep A.rep (commute_apply A hE.2))
    (s.localMap_proj A.rep (commute_apply A hE.2) A.localKummer) z _ (fun _ => rfl)
    (componentSelmer_le A E a hc)

theorem transfer_back (a : SquareClass F) (c : H1 (twist A.rep (quadraticCharacter L a))) :
    h1Map _ _ s.incl (continuous_space _)
      (twist_intertwine (s.incl_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a))
      (h1Map _ _ s.proj (continuous_space _)
        (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) c) =
      endH1 A.rep (quadraticCharacter L a) E (commute_apply A hE.2) c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [h1Map_mk, h1Map_mk, endH1_mk]
  exact congrArg _ (Subtype.ext (funext fun g => s.incl_proj _))

theorem componentRank_le_selmerRank (a : SquareClass F)
    [FiniteDimensional ℚ_[2] (selmer L (s.rep A.rep (commute_apply A hE.2)) A.badPrimes
      (s.conditions A.rep (commute_apply A hE.2) A.localKummer) a)] :
    componentRank A E a ≤ selmerRank L (s.rep A.rep (commute_apply A hE.2)) A.badPrimes
      (s.conditions A.rep (commute_apply A hE.2) A.localKummer) a := by
  let Φ : componentSelmer A E a →ₗ[ℚ_[2]] selmer L (s.rep A.rep (commute_apply A hE.2))
      A.badPrimes (s.conditions A.rep (commute_apply A hE.2) A.localKummer) a :=
    LinearMap.codRestrict _ (h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) ∘ₗ
        (componentSelmer A E a).subtype) fun c => transfer_mem A hE s a c.2
  have hinj : Function.Injective Φ := by
    intro c c' hcc
    have h1 : h1Map _ _ s.proj (continuous_space _)
        (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a))
        (c : H1 (twist A.rep (quadraticCharacter L a))) = h1Map _ _ s.proj (continuous_space _)
        (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) c' :=
      congrArg Subtype.val hcc
    have h2 := congrArg (h1Map _ _ s.incl (continuous_space _)
      (twist_intertwine (s.incl_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a))) h1
    rw [transfer_back A hE s, transfer_back A hE s,
      endH1_of_mem_componentSelmer A hE.2 a c.2, endH1_of_mem_componentSelmer A hE.2 a c'.2] at h2
    exact Subtype.ext h2
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem conj_commute {f : Module.End ℚ_[2] (Space s.dim)}
    (hf : ∀ g x, f (s.rep A.rep (commute_apply A hE.2) g x) =
      s.rep A.rep (commute_apply A hE.2) g (f x)) (g : Gal(L/F)) (x : Space (2 * A.dimension)) :
    (s.incl ∘ₗ f ∘ₗ s.proj) (A.rep g x) = A.rep g ((s.incl ∘ₗ f ∘ₗ s.proj) x) := by
  simp only [LinearMap.comp_apply, s.proj_rep A.rep (commute_apply A hE.2), hf,
    s.incl_rep A.rep (commute_apply A hE.2)]

theorem conj_mem (hF : Faltings A) {f : Module.End ℚ_[2] (Space s.dim)}
    (hf : ∀ g x, f (s.rep A.rep (commute_apply A hE.2) g x) =
      s.rep A.rep (commute_apply A hE.2) g (f x)) :
    s.incl ∘ₗ f ∘ₗ s.proj ∈ componentSpan A E := by
  have hR := mem_endSpan_of_commute A hF _ (conj_commute A hE s hf)
  have : E * (s.incl ∘ₗ f ∘ₗ s.proj) = s.incl ∘ₗ f ∘ₗ s.proj :=
    LinearMap.ext fun x => by simp only [mul_apply_eq_comp, LinearMap.comp_apply, s.apply_incl]
  rw [← this]
  exact mul_mem_componentSpan A E hR

theorem endH1_conj {f : Module.End ℚ_[2] (Space s.dim)}
    (hf : ∀ g x, f (s.rep A.rep (commute_apply A hE.2) g x) =
      s.rep A.rep (commute_apply A hE.2) g (f x)) {a : SquareClass F}
    (c : H1 (twist A.rep (quadraticCharacter L a)))
    (z : cocycles (twist (s.rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)))
    (hcz : h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) c =
      Submodule.Quotient.mk z) :
    endH1 A.rep (quadraticCharacter L a) (s.incl ∘ₗ f ∘ₗ s.proj) (conj_commute A hE s hf) c =
      h1Map _ _ s.incl (continuous_space _)
        (twist_intertwine (s.incl_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a))
        (Submodule.Quotient.mk (cocycleMap _ _ f (continuous_space f)
          (twist_intertwine hf (quadraticCharacter L a)) z)) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [← h1Map_mk, ← hcz]
  rfl

theorem eq_zero_of_conj {f : Module.End ℚ_[2] (Space s.dim)}
    (h : s.incl ∘ₗ f ∘ₗ s.proj = 0) : f = 0 :=
  LinearMap.ext fun y => by
    have := congrArg (fun G => s.proj (G (s.incl y))) h
    simpa [s.proj_incl] using this

theorem isGenerating_single (hF : Faltings A)
    {a : SquareClass F} {c : H1 (twist A.rep (quadraticCharacter L a))}
    (hc : c ∈ componentSelmer A E a)
    (hkill : ∀ f ∈ componentSpan A E, ∀ k : ∀ g x, f (A.rep g x) = A.rep g (f x),
      endH1 A.rep (quadraticCharacter L a) f k c = 0 → f = 0) :
    IsGenerating L (s.rep A.rep (commute_apply A hE.2)) A.badPrimes
      (s.conditions A.rep (commute_apply A hE.2) A.localKummer) a := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (h1Map _ _ s.proj (continuous_space _)
    (twist_intertwine (s.proj_rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a)) c)
  refine ⟨z, by rw [hz]; exact transfer_mem A hE s a hc, fun f hf _ hf0 hx => hf0 ?_⟩
  obtain ⟨x, hx⟩ := hx
  apply eq_zero_of_conj A s
  refine hkill _ (conj_mem A hE s hF hf) (conj_commute A hE s hf) ?_
  rw [endH1_conj A hE s hf c z hz.symm]
  have : (Submodule.Quotient.mk (cocycleMap _ _ f (continuous_space f)
      (twist_intertwine hf (quadraticCharacter L a)) z) :
      H1 (twist (s.rep A.rep (commute_apply A hE.2)) (quadraticCharacter L a))) = 0 :=
    (mk_eq_zero_iff _ _).mpr ⟨x, hx⟩
  rw [this, map_zero]

end B0204
