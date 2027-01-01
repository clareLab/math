module

public import B0204.Commutant
public import B0198.Realizations.CrossForms

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem endH1_congr {a : SquareClass F} {f f' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (h : f = f') (hf : ∀ g x, f (A.rep g x) = A.rep g (f x))
    (hf' : ∀ g x, f' (A.rep g x) = A.rep g (f' x))
    (c : H1 (twist A.rep (quadraticCharacter L a))) :
    endH1 A.rep (quadraticCharacter L a) f hf c =
      endH1 A.rep (quadraticCharacter L a) f' hf' c := by
  subst h
  rfl

def endH1Map (hA : Equivariance A) (a : SquareClass F)
    (c : H1 (twist A.rep (quadraticCharacter L a))) :
    endSpan A →ₗ[ℚ_[2]] H1 (twist A.rep (quadraticCharacter L a)) where
  toFun f := endH1 A.rep (quadraticCharacter L a) f.1 (fun g x => endSpan_commute A hA f.2 g x) c
  map_add' _ _ := endH1_add _ _ _ _ c
  map_smul' q _ := endH1_smul _ q _ _ c

theorem endH1Map_apply (hA : Equivariance A) (a : SquareClass F)
    (c : H1 (twist A.rep (quadraticCharacter L a))) (f : endSpan A) :
    endH1Map A hA a c f =
      endH1 A.rep (quadraticCharacter L a) f.1 (fun g x => endSpan_commute A hA f.2 g x) c :=
  rfl

theorem isCommutantIdempotent_of_mem (hA : Equivariance A)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) (hff : f * f = f) :
    IsCommutantIdempotent A f :=
  ⟨hff, fun g => LinearMap.ext fun x => endSpan_commute A hA hf g x⟩

variable {𝒜 : RealizationClass}

theorem selmer_finiteDimensional_of_mem (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L) (a : SquareClass F) :
    FiniteDimensional ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) := by
  by_cases hd : A.dimension = 0
  · have := subsingleton_space A hd
    have : Subsingleton (H1 (twist A.rep (quadraticCharacter L a))) := by
      refine ⟨fun c c' => ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
      rw [show u = u' from Subtype.ext (funext fun _ => Subsingleton.elim _ _)]
    exact Module.Finite.of_injective
      (0 : selmer L A.rep A.badPrimes A.localKummer a →ₗ[ℚ_[2]] ℚ_[2])
      fun x y _ => Subsingleton.elim x y
  · have hH := cross_hypotheses A hE hA hd
    have := selmer_finiteDimensional hG hH a
    exact (selmerRank_le_pair A.rep A.badPrimes A.localKummer a).1

theorem componentSelmer_finiteDimensional (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) (a : SquareClass F) :
    FiniteDimensional ℚ_[2] (componentSelmer A e a) := by
  have := selmer_finiteDimensional_of_mem A hG hE hA a
  exact Module.Finite.of_injective (Submodule.inclusion (componentSelmer_le A e a))
    (Submodule.inclusion_injective _)

theorem componentSelmer_zero (a : SquareClass F) : componentSelmer A 0 a = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨-, z, rfl, hz⟩
  have : z = 0 := Subtype.ext (funext fun g => (hz g).symm)
  rw [this, Submodule.Quotient.mk_zero]
  exact zero_mem _

theorem componentRank_zero (a : SquareClass F) : componentRank A 0 a = 0 := by
  rw [componentRank, componentSelmer_zero, finrank_bot]

def componentSpan (e : Module.End ℚ_[2] (Space (2 * A.dimension))) :
    Submodule ℚ_[2] (Module.End ℚ_[2] (Space (2 * A.dimension))) :=
  Submodule.span ℚ_[2] (Set.range fun u => e * A.endAction u)

theorem componentDegree_eq (e : Module.End ℚ_[2] (Space (2 * A.dimension))) :
    componentDegree A e = Module.finrank ℚ_[2] (componentSpan A e) := rfl

theorem mul_mem_componentSpan (e : Module.End ℚ_[2] (Space (2 * A.dimension)))
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) :
    e * f ∈ componentSpan A e := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨u, rfl⟩
  | zero =>
    rw [mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

theorem componentSpan_le {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : e ∈ endSpan A) :
    componentSpan A e ≤ endSpan A :=
  Submodule.span_le.mpr fun _ ⟨u, hu⟩ => hu ▸ mul_mem_endSpan A he (endAction_mem A u)

theorem mul_of_mem_componentSpan {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : e * e = e)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ componentSpan A e) : e * f = f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    rw [← mul_assoc, he]
  | zero => rw [mul_zero]
  | add x y _ _ hx hy => rw [mul_add, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, hx]

theorem mul_eq_zero_of_mem_componentSpan {e e' : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (h : e' * e = 0) {f : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : f ∈ componentSpan A e) : e' * f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    rw [← mul_assoc, h, zero_mul]
  | zero => rw [mul_zero]
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]

section Decomposition

variable (hA : Equivariance A) (hF : Faltings A) (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
  {J : Type} [Fintype J] (ε : J → Module.End ℚ_[2] (Space (2 * A.dimension)))
  (hmem : ∀ j, ε j ∈ endSpan A) (hid : ∀ j, ε j * ε j = ε j)
  (horth : ∀ j k, j ≠ k → ε j * ε k = 0) (hsum : ∑ j, ε j = 1)
  (hfield : ∀ j, ∀ f ∈ endSpan A, ε j * f ≠ 0 → ∃ g ∈ endSpan A, g * f * ε j = ε j)

omit [Fintype J] in
include hc hmem hid hfield in
theorem mul_eq_zero_or_eq {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (heR : e ∈ endSpan A)
    (he : e * e = e) (j : J) : e * ε j = 0 ∨ e * ε j = ε j := by
  by_cases h0 : e * ε j = 0
  · exact Or.inl h0
  right
  have hx := mul_mem_endSpan A heR (hmem j)
  have hcomm : ε j * e = e * ε j := mul_comm_endSpan A hc (hmem j) heR
  have h1 : ε j * (e * ε j) = e * ε j := by rw [← mul_assoc, hcomm, mul_assoc, hid]
  have h2 : e * ε j * ε j = e * ε j := by rw [mul_assoc, hid]
  have h3 : e * ε j * (e * ε j) = e * ε j := by
    rw [← mul_assoc, mul_assoc e, hcomm, ← mul_assoc, he, mul_assoc, hid]
  obtain ⟨g, hg, hge⟩ := hfield j _ hx (by rwa [h1])
  rw [mul_assoc, h2] at hge
  calc e * ε j = e * ε j * ε j := h2.symm
    _ = e * ε j * (g * (e * ε j)) := by rw [hge]
    _ = g * (e * ε j * (e * ε j)) := by
        rw [← mul_assoc, mul_comm_endSpan A hc hx hg, mul_assoc]
    _ = ε j := by rw [h3, hge]


include hA hF hc hmem hid horth hsum hfield in
theorem excess_le (hG : B0198.Statements.GeneratingClasses) (hE : SemisimpleAbelianHypotheses 𝒜)
    (hA𝒜 : A ∈ 𝒜 F L) {e : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (he : IsCommutantIdempotent A e) (a : SquareClass F) :
    componentRank A e a - componentDegree A e ≤
      ∑ j, (componentRank A (ε j) a - componentDegree A (ε j)) := by
  have hK := hE.kummerDescent F L A hA𝒜
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.2)
  let f : J → Module.End ℚ_[2] (Space (2 * A.dimension)) := fun j => e * ε j
  have hfR : ∀ j, f j ∈ endSpan A := fun j => mul_mem_endSpan A heR (hmem j)
  have hcomm : ∀ j, ε j * e = e * ε j := fun j => mul_comm_endSpan A hc (hmem j) heR
  have hff : ∀ j, f j * f j = f j := fun j => by
    change e * ε j * (e * ε j) = e * ε j
    rw [← mul_assoc, mul_assoc e, hcomm, ← mul_assoc, he.1, mul_assoc, hid]
  have hfo : ∀ j k, j ≠ k → f k * f j = 0 := fun j k hjk => by
    change e * ε k * (e * ε j) = 0
    rw [mul_assoc, ← mul_assoc (ε k), hcomm, mul_assoc, horth k j (Ne.symm hjk), mul_zero,
      mul_zero]
  have hfi : ∀ j, IsCommutantIdempotent A (f j) := fun j =>
    isCommutantIdempotent_of_mem A hA (hfR j) (hff j)
  have hfs : ∑ j, f j = e := by rw [← Finset.mul_sum, hsum, mul_one]
  have hfd := fun j => componentSelmer_finiteDimensional A hG hE hA𝒜 (f j) a
  have hed := componentSelmer_finiteDimensional A hG hE hA𝒜 e a
  let Θ : componentSelmer A e a →ₗ[ℚ_[2]] ∀ j, componentSelmer A (f j) a :=
    LinearMap.pi fun j => LinearMap.codRestrict (componentSelmer A (f j) a)
      (endH1 A.rep (quadraticCharacter L a) (f j) (commute_apply A (hfi j).2) ∘ₗ
        (componentSelmer A e a).subtype)
      fun c => endH1_mem_componentSelmer A hA hK (hfi j) (hfR j) a
        (componentSelmer_le A e a c.2)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    apply Subtype.ext
    have h0 : ∀ j, endH1 A.rep (quadraticCharacter L a) (f j) (commute_apply A (hfi j).2) c = 0 :=
      fun j => congrArg Subtype.val (congrFun hc0 j)
    have hsum' : ∑ j, endH1Map A hA a c ⟨f j, hfR j⟩ = endH1Map A hA a c ⟨e, heR⟩ := by
      rw [← map_sum]
      congr 1
      exact Subtype.ext (by rw [Submodule.coe_sum]; exact hfs)
    simp only [endH1Map_apply] at hsum'
    rw [Finset.sum_eq_zero fun j _ => h0 j] at hsum'
    rw [← endH1_of_mem_componentSelmer A he.2 a c.2]
    exact hsum'.symm
  have hrank : componentRank A e a ≤ ∑ j, componentRank A (f j) a := by
    have := LinearMap.finrank_le_finrank_of_injective hΘ
    rwa [Module.finrank_pi_fintype] at this
  have hle : ∀ j, componentSpan A (f j) ≤ componentSpan A e := fun j =>
    Submodule.span_le.mpr fun _ ⟨u, hu⟩ => by
      rw [← hu]
      change e * ε j * A.endAction u ∈ _
      rw [mul_assoc]
      exact mul_mem_componentSpan A e (mul_mem_endSpan A (hmem j) (endAction_mem A u))
  let Ξ : (∀ j, componentSpan A (f j)) →ₗ[ℚ_[2]] componentSpan A e :=
    ∑ j, Submodule.inclusion (hle j) ∘ₗ LinearMap.proj j
  have hΞ : Function.Injective Ξ := by
    rw [injective_iff_map_eq_zero]
    intro x hx0
    funext k
    apply Subtype.ext
    have h1 : ((Ξ x : componentSpan A e) : Module.End ℚ_[2] (Space (2 * A.dimension))) =
        ∑ j, (x j : Module.End ℚ_[2] (Space (2 * A.dimension))) := by
      simp only [Ξ, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.coe_sum, Submodule.coe_inclusion]
    have h2 := congrArg (fun y => f k * y) h1
    simp only [hx0, ZeroMemClass.coe_zero, mul_zero, Finset.mul_sum] at h2
    rw [Finset.sum_eq_single k (fun j _ hjk => mul_eq_zero_of_mem_componentSpan A
      (hfo j k hjk) (x j).2) (by simp), mul_of_mem_componentSpan A (hff k) (x k).2] at h2
    exact h2.symm
  have hdeg : ∑ j, componentDegree A (f j) ≤ componentDegree A e := by
    have : ∀ j, Module.Free ℚ_[2] (componentSpan A (f j)) := fun j =>
      @Module.Free.of_divisionRing ℚ_[2] (componentSpan A (f j)) _ (Submodule.addCommGroup _) _
    have : ∀ j, Module.Finite ℚ_[2] (componentSpan A (f j)) := fun j => inferInstance
    have := LinearMap.finrank_le_finrank_of_injective hΞ
    rwa [Module.finrank_pi_fintype] at this
  have hterm : ∀ j, componentRank A (f j) a - componentDegree A (f j) ≤
      componentRank A (ε j) a - componentDegree A (ε j) := fun j => by
    rcases mul_eq_zero_or_eq A hc ε hmem hid hfield heR he.1 j with h | h
    · change componentRank A (e * ε j) a - _ ≤ _
      rw [h, componentRank_zero]
      omega
    · change componentRank A (e * ε j) a - componentDegree A (e * ε j) ≤ _
      simp only [h, le_refl]
  have h3 : ∑ j, componentRank A (f j) a ≤
      ∑ j, (componentRank A (f j) a - componentDegree A (f j)) + ∑ j, componentDegree A (f j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => le_tsub_add
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  omega

end Decomposition

end B0204
