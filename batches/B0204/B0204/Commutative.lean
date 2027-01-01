module

public import B0204.Transfer
public import B0204.Vanishing

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem skew_hypotheses (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    {E : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A E)
    (hEs : IsWeilAdjoint A E E) {u : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hu : u ∈ endSpan A) (hus : IsWeilAdjoint A u (-u)) (hEu : E * u = u) (hu0 : u ≠ 0) :
    ∃ s : Splitting (2 * A.dimension) E, ∃ β : LinearMap.BilinForm ℚ_[2] (Space s.dim),
      GeneratingHypotheses L (s.rep A.rep (commute_apply A he.2)) A.badPrimes
        (s.conditions A.rep (commute_apply A he.2) A.localKummer) β := by
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  have hK := hE.kummerDescent F L A hA𝒜
  have hP := hE.polarisation F L A hA𝒜
  obtain ⟨T, hT, c, hc0, hint, hcup⟩ := hE.kummerIsotropy F L A hA𝒜
  obtain ⟨s, hsT⟩ := Splitting.exists_splitting he.1 T hT.1
  obtain ⟨k, hk⟩ := exists_pow_smul_mem T hT.1 u
  have hρ := commute_apply A he.2
  have hCst := equivariantStable_localKummer A hA hF hK
  obtain ⟨f, hfdef⟩ : ∃ f : Module.End ℚ_[2] (Space (2 * A.dimension)),
      f = (2 : ℚ_[2]) ^ k • u := ⟨_, rfl⟩
  have hfR : f ∈ endSpan A := by
    rw [hfdef]
    exact Submodule.smul_mem _ _ hu
  have hfc : ∀ g x, f (A.rep g x) = A.rep g (f x) := fun g x => endSpan_commute A hA hfR g x
  have hfT : ∀ x ∈ T, f x ∈ T := fun x hx => by
    rw [hfdef]
    exact hk x hx
  have hfs : IsWeilAdjoint A f (-f) := by
    have := weilAdjoint_smul A ((2 : ℚ_[2]) ^ k) hus
    rwa [smul_neg, ← hfdef] at this
  have hEf : E * f = f := by rw [hfdef, mul_smul_comm, hEu]
  have huE : u * E = u := by
    have h1 : IsWeilAdjoint A (E * u) (-u * E) := weilAdjoint_mul A hEs hus
    rw [hEu] at h1
    have h2 := weilAdjoint_unique A hP h1 hus
    exact LinearMap.ext fun x => by simpa [mul_apply_eq_comp] using LinearMap.congr_fun h2 x
  have hfE : f * E = f := by rw [hfdef, smul_mul_assoc, huE]
  let β : LinearMap.BilinForm ℚ_[2] (Space s.dim) := A.weil.compl₁₂ (f ∘ₗ s.incl) s.incl
  refine ⟨s, β, ⟨s.continuous_rep A.rep hρ (hE.continuity F L A hA𝒜),
    (hE.neronOggShafarevich F L A hA𝒜).1, s.semisimple A.rep hρ hF.1,
    s.unramified_rep A.rep hρ (hE.neronOggShafarevich F L A hA𝒜).2,
    s.frobenius_rep A.rep hρ (noFrobeniusSigns_of_weilBound A (hE.weilBound F L A hA𝒜)),
    fun e' he' v ψ u' w huw hu' => s.equivariantStable_conditions A.rep hρ hCst e'.toLinearMap he'
      v ψ u' w huw hu', ?_, fun x y => ?_, fun g x y => ?_,
    s.isotropic A.rep hρ hCst hT hc0 hint hcup hsT hfc hfT β fun x y => rfl⟩⟩
  · intro h0
    obtain ⟨x0, hx0⟩ : ∃ x, u x ≠ 0 := by
      by_contra h
      exact hu0 (LinearMap.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
    have h1 : f (s.incl (s.proj x0)) ≠ 0 := by
      rw [s.incl_proj, ← mul_apply_eq_comp, hfE, hfdef, LinearMap.smul_apply]
      exact smul_ne_zero (pow_ne_zero _ two_ne_zero) hx0
    obtain ⟨z, hz⟩ : ∃ z, A.weil (f (s.incl (s.proj x0))) z ≠ 0 := by
      by_contra h
      exact h1 (hP.2.1 _ fun z => by_contra fun hz => h ⟨z, hz⟩)
    apply hz
    have h2 : β (s.proj x0) (s.proj z) = 0 := by simp [h0]
    rw [← hEf, mul_apply_eq_comp, hEs, ← s.incl_proj]
    exact h2
  · change A.weil (f (s.incl x)) (s.incl y) = A.weil (f (s.incl y)) (s.incl x)
    rw [hfs, LinearMap.neg_apply, map_neg, weil_antisymm A hP (s.incl x), neg_neg]
  · change A.weil (f (s.incl (s.rep A.rep hρ g x))) (s.incl (s.rep A.rep hρ g y)) =
      _ * A.weil (f (s.incl x)) (s.incl y)
    rw [s.incl_rep, s.incl_rep, hfc]
    exact hP.2.2.1 g _ _

theorem eq_zero_of_endH1_eq_zero (hA : Equivariance A)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (heR : e ∈ endSpan A)
    (hfield : ∀ f ∈ endSpan A, e * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e = e) {a : SquareClass F}
    {c : H1 (twist A.rep (quadraticCharacter L a))} (hc : c ∈ componentSelmer A e a) (hc0 : c ≠ 0)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ componentSpan A e)
    (k : ∀ g x, f (A.rep g x) = A.rep g (f x))
    (h0 : endH1 A.rep (quadraticCharacter L a) f k c = 0) : f = 0 := by
  by_contra hf0
  have hcm : ∀ {f : Module.End ℚ_[2] (Space (2 * A.dimension))}, f ∈ endSpan A →
      ∀ g x, f (A.rep g x) = A.rep g (f x) := fun hf => endSpan_commute A hA hf
  have hRf := componentSpan_le A heR hf
  obtain ⟨g, hg, hge⟩ := hfield f hRf (by rwa [mul_of_mem_componentSpan A he.1 hf])
  apply hc0
  calc c = endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c :=
        (endH1_of_mem_componentSelmer A he.2 a hc).symm
    _ = endH1 A.rep (quadraticCharacter L a) (g * f * e)
        (hcm (mul_mem_endSpan A (mul_mem_endSpan A hg hRf) heR)) c :=
        endH1_congr A hge.symm _ _ c
    _ = endH1 A.rep (quadraticCharacter L a) g (hcm hg)
        (endH1 A.rep (quadraticCharacter L a) f k
          (endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c)) := by
        rw [endH1_mul _ (hcm (mul_mem_endSpan A hg hRf)) (commute_apply A he.2),
          endH1_mul _ (hcm hg) k]
    _ = 0 := by rw [endH1_of_mem_componentSelmer A he.2 a hc, h0, map_zero]

theorem field_of_primitive (hA : Equivariance A) (hF : Faltings A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsPrimitiveIdempotent A e) :
    ∀ f ∈ endSpan A, e * f ≠ 0 → ∃ g ∈ endSpan A, g * f * e = e := by
  obtain ⟨J, _, ε, hmem, hid, horth, hsum, hfield⟩ := exists_decomposition A hA hF hc
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  obtain ⟨j, hj⟩ : ∃ j, e * ε j ≠ 0 := by
    by_contra h
    apply he.2.1
    rw [← mul_one e, ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by_contra fun hj => h ⟨j, hj⟩
  have h1 : e * ε j = ε j :=
    (mul_eq_zero_or_eq A hc ε hmem hid hfield heR he.1.1 j).resolve_left hj
  have h3 : ε j * e = ε j := by rw [mul_comm_endSpan A hc (hmem j) heR, h1]
  have hej : e = ε j := by
    rcases he.2.2 (ε j) (isCommutantIdempotent_of_mem A hA (hmem j) (hid j)) with h2 | h2
    · exact h2.symm.trans h3
    · rw [h1] at hj
      exact absurd (h3.symm.trans h2) hj
  rw [hej]
  exact hfield j

theorem primitive_of_weilAdjoint (hA : Equivariance A) (hF : Faltings A) (hP : Polarisation A)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e e' : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsPrimitiveIdempotent A e)
    (h : IsWeilAdjoint A e e') : IsPrimitiveIdempotent A e' := by
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  have he'R := mem_endSpan_of_weilAdjoint A hP heR h
  have hidem : e' * e' = e' := by
    have := weilAdjoint_mul A h h
    rw [he.1.1] at this
    exact weilAdjoint_unique A hP this h
  refine ⟨isCommutantIdempotent_of_mem A hA he'R hidem, fun h0 => he.2.1 ?_, fun f hf => ?_⟩
  · exact LinearMap.ext fun x => hP.2.1 _ fun y => by
      rw [h, h0, LinearMap.zero_apply, map_zero]
  · have hfR := mem_endSpan_of_commute A hF f (commute_apply A hf.2)
    obtain ⟨f', hf'R, hff'⟩ := exists_weilAdjoint A hP hfR
    have hf'idem : f' * f' = f' := by
      have := weilAdjoint_mul A hff' hff'
      rw [hf.1] at this
      exact weilAdjoint_unique A hP this hff'
    have hadj := weilAdjoint_mul A (weilAdjoint_symm A hP hff') h
    have hcomm := mul_comm_endSpan A hc hfR he'R
    rcases he.2.2 f' (isCommutantIdempotent_of_mem A hA hf'R hf'idem) with h2 | h2
    · rw [h2] at hadj
      left
      rw [hcomm]
      exact weilAdjoint_unique A hP hadj h
    · rw [h2] at hadj
      right
      rw [hcomm]
      exact weilAdjoint_unique A hP hadj (weilAdjoint_zero A)

theorem componentSelmer_mono (hA : Equivariance A) (hK : KummerDescent A) (hF : Faltings A)
    {e E : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (hE : IsCommutantIdempotent A E) (hEe : E * e = e) (a : SquareClass F) :
    componentSelmer A e a ≤ componentSelmer A E a := by
  intro c hc
  have hER := mem_endSpan_of_commute A hF E (commute_apply A hE.2)
  rw [mem_componentSelmer_iff A hA hK hE hER]
  refine ⟨componentSelmer_le A e a hc, ?_⟩
  have hEe' : ∀ g x, (E * e) (A.rep g x) = A.rep g ((E * e) x) := fun g x => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, commute_apply A he.2, commute_apply A hE.2]
  calc endH1 A.rep (quadraticCharacter L a) E (commute_apply A hE.2) c =
        endH1 A.rep (quadraticCharacter L a) E (commute_apply A hE.2)
          (endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c) := by
        rw [endH1_of_mem_componentSelmer A he.2 a hc]
    _ = endH1 A.rep (quadraticCharacter L a) (E * e) hEe' c :=
        (endH1_mul _ (commute_apply A hE.2) (commute_apply A he.2) hEe' c).symm
    _ = endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c :=
        endH1_congr A hEe _ _ c
    _ = c := endH1_of_mem_componentSelmer A he.2 a hc

end B0204
