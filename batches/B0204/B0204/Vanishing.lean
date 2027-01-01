module

public import B0204.Excess
public import B0204.Splitting
public import B0198.Realizations.RankLaws

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem independent_of_not_mem (hA : Equivariance A) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (heR : e ∈ endSpan A)
    (hfield : ∀ f ∈ endSpan A, e * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e = e) {a : SquareClass F}
    {c1 c2 : H1 (twist A.rep (quadraticCharacter L a))} (hc1 : c1 ∈ componentSelmer A e a)
    (hc2 : c2 ∈ componentSelmer A e a) (hne : c1 ≠ 0)
    (hnot : ∀ f ∈ componentSpan A e, ∀ k : ∀ g x, f (A.rep g x) = A.rep g (f x),
      endH1 A.rep (quadraticCharacter L a) f k c1 ≠ c2)
    {F1 F2 : Module.End ℚ_[2] (Space (2 * A.dimension))} (hF1 : F1 ∈ componentSpan A e)
    (hF2 : F2 ∈ componentSpan A e) (k1 : ∀ g x, F1 (A.rep g x) = A.rep g (F1 x))
    (k2 : ∀ g x, F2 (A.rep g x) = A.rep g (F2 x))
    (h0 : endH1 A.rep (quadraticCharacter L a) F1 k1 c1 +
      endH1 A.rep (quadraticCharacter L a) F2 k2 c2 = 0) : F1 = 0 ∧ F2 = 0 := by
  have hcm : ∀ {f : Module.End ℚ_[2] (Space (2 * A.dimension))}, f ∈ endSpan A →
      ∀ g x, f (A.rep g x) = A.rep g (f x) := fun hf => endSpan_commute A hA hf
  have key : ∀ {F : Module.End ℚ_[2] (Space (2 * A.dimension))} (hF : F ∈ componentSpan A e)
      (k : ∀ g x, F (A.rep g x) = A.rep g (F x)), F ≠ 0 →
      ∀ {c : H1 (twist A.rep (quadraticCharacter L a))}, c ∈ componentSelmer A e a →
      ∃ g, ∃ hg : g ∈ endSpan A, c = endH1 A.rep (quadraticCharacter L a) g (hcm hg)
        (endH1 A.rep (quadraticCharacter L a) F k c) := by
    intro F hF k hF0 c hc
    have hRF := componentSpan_le A heR hF
    have hFe : e * F = F := mul_of_mem_componentSpan A he.1 hF
    obtain ⟨g, hg, hge⟩ := hfield F hRF (by rwa [hFe])
    refine ⟨g, hg, ?_⟩
    calc c = endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c :=
          (endH1_of_mem_componentSelmer A he.2 a hc).symm
      _ = endH1 A.rep (quadraticCharacter L a) (g * F * e)
          (hcm (mul_mem_endSpan A (mul_mem_endSpan A hg hRF) heR)) c :=
          endH1_congr A hge.symm _ _ c
      _ = endH1 A.rep (quadraticCharacter L a) g (hcm hg)
          (endH1 A.rep (quadraticCharacter L a) F k
            (endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c)) := by
          rw [endH1_mul _ (hcm (mul_mem_endSpan A hg hRF)) (commute_apply A he.2),
            endH1_mul _ (hcm hg) k]
      _ = _ := by rw [endH1_of_mem_componentSelmer A he.2 a hc]
  by_cases hF2z : F2 = 0
  · subst hF2z
    refine ⟨?_, rfl⟩
    have h0' : endH1 A.rep (quadraticCharacter L a) F1 k1 c1 = 0 := by
      rw [endH1_zero, add_zero] at h0
      exact h0
    by_contra hF1z
    obtain ⟨g, hg, hgc⟩ := key hF1 k1 hF1z hc1
    rw [h0', map_zero] at hgc
    exact hne hgc
  · exfalso
    have hR1 := componentSpan_le A heR hF1
    obtain ⟨g, hg, hgc⟩ := key hF2 k2 hF2z hc2
    have h2 : endH1 A.rep (quadraticCharacter L a) F2 k2 c2 =
        -endH1 A.rep (quadraticCharacter L a) F1 k1 c1 :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
    have hgF : g * F1 ∈ endSpan A := mul_mem_endSpan A hg hR1
    rw [h2, map_neg, ← endH1_mul _ (hcm hg) k1 (hcm hgF),
      ← endH1_neg _ (hcm hgF) (hcm (neg_mem hgF))] at hgc
    refine hnot _ ?_ _ hgc.symm
    refine neg_mem ?_
    have : e * (g * F1) = g * F1 := by
      rw [← mul_assoc, mul_comm_endSpan A hc heR hg, mul_assoc,
        mul_of_mem_componentSpan A he.1 hF1]
    rw [← this]
    exact mul_mem_componentSpan A e hgF

variable {𝒜 : RealizationClass}

theorem exists_independent (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (heR : e ∈ endSpan A)
    (hfield : ∀ f ∈ endSpan A, e * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e = e) (a : SquareClass F)
    (hlt : componentDegree A e < componentRank A e a) :
    ∃ c1 ∈ componentSelmer A e a, ∃ c2 ∈ componentSelmer A e a,
      ∀ (F1 F2 : Module.End ℚ_[2] (Space (2 * A.dimension))), F1 ∈ componentSpan A e →
        F2 ∈ componentSpan A e → ∀ (k1 : ∀ g x, F1 (A.rep g x) = A.rep g (F1 x))
        (k2 : ∀ g x, F2 (A.rep g x) = A.rep g (F2 x)),
        endH1 A.rep (quadraticCharacter L a) F1 k1 c1 +
          endH1 A.rep (quadraticCharacter L a) F2 k2 c2 = 0 → F1 = 0 ∧ F2 = 0 := by
  have hA := hE.equivariance F L A hA𝒜
  have := componentSelmer_finiteDimensional A hG hE hA𝒜 e a
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  let Ψ := endH1Map A hA a x.1 ∘ₗ Submodule.inclusion (componentSpan_le A heR)
  have hnle : ¬ componentSelmer A e a ≤ LinearMap.range Ψ := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 := LinearMap.finrank_range_le Ψ
    rw [← componentDegree_eq] at h2
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨c2, hc2, hc2n⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  refine ⟨x.1, x.2, c2, hc2, fun F1 F2 hF1 hF2 k1 k2 h0 =>
    independent_of_not_mem A hA hc he heR hfield x.2 hc2 (fun h => hx (Subtype.ext h))
      (fun f hf k hfc => hc2n ⟨⟨f, hf⟩, hfc⟩) hF1 hF2 k1 k2 h0⟩

theorem vanishes_component (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (hsa : ∀ x y, A.weil (e x) y = A.weil x (e y))
    (hfield : ∀ f ∈ endSpan A, e * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e = e) :
    Vanishes Set.univ fun a => componentRank A e a - componentDegree A e := by
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  have hK := hE.kummerDescent F L A hA𝒜
  have hP := hE.polarisation F L A hA𝒜
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.2)
  by_cases he0 : e = 0
  · subst he0
    refine vanishes_of_le (s := fun _ => 0) (fun a => ?_) (vanishes_zero _)
    simp [componentRank_zero]
  obtain ⟨T, hT, c, hc0, hint, hcup⟩ := hE.kummerIsotropy F L A hA𝒜
  obtain ⟨s, hsT⟩ := Splitting.exists_splitting he.1 T hT.1
  have hρ := commute_apply A he.2
  have hCst := equivariantStable_localKummer A hA hF hK
  let β : LinearMap.BilinForm ℚ_[2] (Space s.dim) := A.weil.compl₁₂ s.incl s.incl
  have hiso : Isotropic L (s.rep A.rep hρ) A.badPrimes (s.conditions A.rep hρ A.localKummer) β :=
    s.isotropic A.rep hρ hCst hT hc0 hint hcup hsT (f := 1) (fun _ _ => rfl) (fun x hx => hx) β
      fun x y => rfl
  have hβ0 : β ≠ 0 := by
    intro h0
    obtain ⟨x0, hx0⟩ : ∃ x, e x ≠ 0 := by
      by_contra h
      exact he0 (LinearMap.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
    have hi : s.incl (s.proj x0) ≠ 0 := by rwa [s.incl_proj]
    obtain ⟨z, hz⟩ : ∃ z, A.weil (s.incl (s.proj x0)) z ≠ 0 := by
      by_contra h
      exact hi (hP.2.1 _ fun z => by_contra fun hz => h ⟨z, hz⟩)
    apply hz
    have h1 : β (s.proj x0) (s.proj z) = 0 := by simp [h0]
    rw [← s.apply_incl (s.proj x0), hsa, ← s.incl_proj]
    exact h1
  have halt : ∀ x y, β x y = -β y x := fun x y => weil_antisymm A hP _ _
  have hcy : IsCyclotomic L (s.rep A.rep hρ) β := fun g x y => by
    change A.weil (s.incl (s.rep A.rep hρ g x)) (s.incl (s.rep A.rep hρ g y)) =
      _ * A.weil (s.incl x) (s.incl y)
    rw [s.incl_rep, s.incl_rep]
    exact hP.2.2.1 g _ _
  have hH := pair_hypotheses (s.rep A.rep hρ) (s.continuous_rep A.rep hρ (hE.continuity F L A hA𝒜))
    (hE.neronOggShafarevich F L A hA𝒜).1 (s.semisimple A.rep hρ hF.1)
    (s.unramified_rep A.rep hρ (hE.neronOggShafarevich F L A hA𝒜).2)
    (s.frobenius_rep A.rep hρ (noFrobeniusSigns_of_weilBound A (hE.weilBound F L A hA𝒜)))
    (s.equivariantStable_conditions A.rep hρ hCst) hβ0 halt hcy hiso
  have hΦ : ∀ a, ∀ c ∈ componentSelmer A e a, h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c ∈
      selmer L (s.rep A.rep hρ) A.badPrimes (s.conditions A.rep hρ A.localKummer) a := by
    intro a c hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact mem_selmer_of_map (s.proj_rep A.rep hρ) (s.localMap_proj A.rep hρ A.localKummer) z _
      (fun _ => rfl) (componentSelmer_le A e a hc)
  have hback : ∀ a (c : H1 (twist A.rep (quadraticCharacter L a))),
      h1Map _ _ s.incl (continuous_space _)
        (twist_intertwine (s.incl_rep A.rep hρ) (quadraticCharacter L a))
        (h1Map _ _ s.proj (continuous_space _)
          (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c) =
        endH1 A.rep (quadraticCharacter L a) e hρ c := by
    intro a c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [h1Map_mk, h1Map_mk, endH1_mk]
    exact congrArg _ (Subtype.ext (funext fun g => s.incl_proj _))
  have hrank : ∀ a, componentRank A e a ≤
      selmerRank L (s.rep A.rep hρ) A.badPrimes (s.conditions A.rep hρ A.localKummer) a := by
    intro a
    have := selmer_finiteDimensional hG hH a
    obtain ⟨hfin, -⟩ := selmerRank_le_pair (s.rep A.rep hρ) A.badPrimes
      (s.conditions A.rep hρ A.localKummer) a
    let Φ : componentSelmer A e a →ₗ[ℚ_[2]]
        selmer L (s.rep A.rep hρ) A.badPrimes (s.conditions A.rep hρ A.localKummer) a :=
      LinearMap.codRestrict _ (h1Map _ _ s.proj (continuous_space _)
        (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) ∘ₗ
          (componentSelmer A e a).subtype) fun c => hΦ a c c.2
    have hinj : Function.Injective Φ := by
      intro c c' hcc
      have h1 : h1Map _ _ s.proj (continuous_space _)
          (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a))
          (c : H1 (twist A.rep (quadraticCharacter L a))) = h1Map _ _ s.proj (continuous_space _)
          (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c' :=
        congrArg Subtype.val hcc
      have h2 := congrArg (h1Map _ _ s.incl (continuous_space _)
        (twist_intertwine (s.incl_rep A.rep hρ) (quadraticCharacter L a))) h1
      rw [hback, hback, endH1_of_mem_componentSelmer A he.2 a c.2,
        endH1_of_mem_componentSelmer A he.2 a c'.2] at h2
      exact Subtype.ext h2
    exact LinearMap.finrank_le_finrank_of_injective hinj
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have hlt : componentDegree A e < componentRank A e a := by omega
    obtain ⟨c1, hc1, c2, hc2, hind⟩ := exists_independent A hG hE hA𝒜 hc he heR hfield a hlt
    obtain ⟨z1, hz1⟩ := Submodule.Quotient.mk_surjective _ (h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c1)
    obtain ⟨z2, hz2⟩ := Submodule.Quotient.mk_surjective _ (h1Map _ _ s.proj (continuous_space _)
      (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c2)
    have hFc : ∀ f : Module.End ℚ_[2] (Space s.dim),
        (∀ g x, f (s.rep A.rep hρ g x) = s.rep A.rep hρ g (f x)) →
        ∀ g x, (s.incl ∘ₗ f ∘ₗ s.proj) (A.rep g x) = A.rep g ((s.incl ∘ₗ f ∘ₗ s.proj) x) :=
      fun f hf g x => by
        simp only [LinearMap.comp_apply, s.proj_rep A.rep hρ, hf, s.incl_rep A.rep hρ]
    have hspan : ∀ f (hf : ∀ g x, f (s.rep A.rep hρ g x) = s.rep A.rep hρ g (f x)),
        s.incl ∘ₗ f ∘ₗ s.proj ∈ componentSpan A e := fun f hf => by
      have hR := mem_endSpan_of_commute A hF _ (hFc f hf)
      have : e * (s.incl ∘ₗ f ∘ₗ s.proj) = s.incl ∘ₗ f ∘ₗ s.proj :=
        LinearMap.ext fun x => by
          simp only [mul_apply_eq_comp, LinearMap.comp_apply, s.apply_incl]
      rw [← this]
      exact mul_mem_componentSpan A e hR
    have hval : ∀ f (hf : ∀ g x, f (s.rep A.rep hρ g x) = s.rep A.rep hρ g (f x))
        (c : H1 (twist A.rep (quadraticCharacter L a)))
        (z : cocycles (twist (s.rep A.rep hρ) (quadraticCharacter L a))),
        h1Map _ _ s.proj (continuous_space _)
          (twist_intertwine (s.proj_rep A.rep hρ) (quadraticCharacter L a)) c =
          Submodule.Quotient.mk z →
        endH1 A.rep (quadraticCharacter L a) (s.incl ∘ₗ f ∘ₗ s.proj) (hFc f hf) c =
          h1Map _ _ s.incl (continuous_space _)
            (twist_intertwine (s.incl_rep A.rep hρ) (quadraticCharacter L a))
            (Submodule.Quotient.mk (cocycleMap _ _ f (continuous_space f)
              (twist_intertwine hf (quadraticCharacter L a)) z)) := by
      intro f hf c z hcz
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [← h1Map_mk, ← hcz]
      rfl
    refine isGenerating_pair (s.rep A.rep hρ) A.badPrimes (s.conditions A.rep hρ A.localKummer) a
      z1 z2 (by rw [hz1]; exact hΦ a c1 hc1) (by rw [hz2]; exact hΦ a c2 hc2)
      fun f1 f2 hf1 hf2 x hx => ?_
    have h0 : endH1 A.rep (quadraticCharacter L a) (s.incl ∘ₗ f1 ∘ₗ s.proj) (hFc f1 hf1) c1 +
        endH1 A.rep (quadraticCharacter L a) (s.incl ∘ₗ f2 ∘ₗ s.proj) (hFc f2 hf2) c2 = 0 := by
      rw [hval f1 hf1 c1 z1 hz1.symm, hval f2 hf2 c2 z2 hz2.symm, ← map_add,
        ← Submodule.Quotient.mk_add]
      have : (Submodule.Quotient.mk (cocycleMap _ _ f1 (continuous_space f1)
          (twist_intertwine hf1 (quadraticCharacter L a)) z1 + cocycleMap _ _ f2
          (continuous_space f2) (twist_intertwine hf2 (quadraticCharacter L a)) z2) :
          H1 (twist (s.rep A.rep hρ) (quadraticCharacter L a))) = 0 :=
        (mk_eq_zero_iff _ _).mpr ⟨x, hx⟩
      rw [this, map_zero]
    obtain ⟨e1, e2⟩ := hind _ _ (hspan f1 hf1) (hspan f2 hf2) (hFc f1 hf1) (hFc f2 hf2) h0
    have hrec : ∀ f : Module.End ℚ_[2] (Space s.dim), s.incl ∘ₗ f ∘ₗ s.proj = 0 → f = 0 :=
      fun f h => LinearMap.ext fun y => by
        have := congrArg (fun G => s.proj (G (s.incl y))) h
        simpa [s.proj_incl] using this
    exact ⟨hrec f1 e1, hrec f2 e2⟩
  · have := selmer_finiteDimensional hG hH a
    obtain ⟨-, hle⟩ := selmerRank_le_pair (s.rep A.rep hρ) A.badPrimes
      (s.conditions A.rep hρ A.localKummer) a
    have := hrank a
    omega

end B0204
