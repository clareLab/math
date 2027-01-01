module

public import B0204.Statements.Main
public import B0198.Realizations.SkewForms

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

section General

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))

def endH1 (χ : Gal(L/F) → ℤˣ) (f : Module.End ℚ_[2] (Space n))
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) : H1 (twist ρ χ) →ₗ[ℚ_[2]] H1 (twist ρ χ) :=
  h1Map _ _ f (continuous_space f) (twist_intertwine hf χ)

variable {ρ}

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_mk (χ : Gal(L/F) → ℤˣ) {f : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (z : cocycles (twist ρ χ)) :
    endH1 ρ χ f hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cocycleMap _ _ f (continuous_space f) (twist_intertwine hf χ) z) :=
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_mul (χ : Gal(L/F) → ℤˣ) {f f' : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (hf' : ∀ g x, f' (ρ g x) = ρ g (f' x))
    (hff : ∀ g x, (f * f') (ρ g x) = ρ g ((f * f') x)) (c : H1 (twist ρ χ)) :
    endH1 ρ χ (f * f') hff c = endH1 ρ χ f hf (endH1 ρ χ f' hf' c) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_add (χ : Gal(L/F) → ℤˣ) {f f' : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (hf' : ∀ g x, f' (ρ g x) = ρ g (f' x))
    (hff : ∀ g x, (f + f') (ρ g x) = ρ g ((f + f') x)) (c : H1 (twist ρ χ)) :
    endH1 ρ χ (f + f') hff c = endH1 ρ χ f hf c + endH1 ρ χ f' hf' c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [endH1_mk, endH1_mk, endH1_mk, ← Submodule.Quotient.mk_add]
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_smul (χ : Gal(L/F) → ℤˣ) (q : ℚ_[2]) {f : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (hqf : ∀ g x, (q • f) (ρ g x) = ρ g ((q • f) x))
    (c : H1 (twist ρ χ)) : endH1 ρ χ (q • f) hqf c = q • endH1 ρ χ f hf c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [endH1_mk, endH1_mk, ← Submodule.Quotient.mk_smul]
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_neg (χ : Gal(L/F) → ℤˣ) {f : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (hnf : ∀ g x, (-f) (ρ g x) = ρ g ((-f) x))
    (c : H1 (twist ρ χ)) : endH1 ρ χ (-f) hnf c = -endH1 ρ χ f hf c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [endH1_mk, endH1_mk, ← Submodule.Quotient.mk_neg]
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_one (χ : Gal(L/F) → ℤˣ) (h1 : ∀ g x, (1 : Module.End ℚ_[2] (Space n)) (ρ g x) =
    ρ g ((1 : Module.End ℚ_[2] (Space n)) x)) (c : H1 (twist ρ χ)) : endH1 ρ χ 1 h1 c = c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

omit [NumberField F] [IsAlgClosure F L] in
theorem endH1_zero (χ : Gal(L/F) → ℤˣ) (h0 : ∀ g x, (0 : Module.End ℚ_[2] (Space n)) (ρ g x) =
    ρ g ((0 : Module.End ℚ_[2] (Space n)) x)) (c : H1 (twist ρ χ)) : endH1 ρ χ 0 h0 c = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [endH1_mk]
  exact (mk_eq_zero_iff _ _).mpr ⟨0, fun g => by simp [cocycleMap_apply]⟩

end General

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem commute_apply {f : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (hf : ∀ g, f * A.rep g = A.rep g * f) (g : Gal(L/F)) (x : Space (2 * A.dimension)) :
    f (A.rep g x) = A.rep g (f x) :=
  LinearMap.congr_fun (hf g) x

theorem localMap_endSpan (hA : Equivariance A) (hK : KummerDescent A)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) :
    LocalMap A.rep A.rep f A.localKummer A.localKummer :=
  fun v ψ u w huw hu => localKummer_endSpan A hA hK hf v ψ u w huw hu

theorem endH1_mem_selmer (hA : Equivariance A) (hK : KummerDescent A)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A) (a : SquareClass F)
    {c : H1 (twist A.rep (quadraticCharacter L a))}
    (hc : c ∈ selmer L A.rep A.badPrimes A.localKummer a) :
    endH1 A.rep (quadraticCharacter L a) f (fun g x => endSpan_commute A hA hf g x) c ∈
      selmer L A.rep A.badPrimes A.localKummer a := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [endH1_mk]
  exact mem_selmer_of_map (fun g x => endSpan_commute A hA hf g x) (localMap_endSpan A hA hK hf) z
    _ (fun _ => rfl) hc

theorem componentSelmer_le (e : Module.End ℚ_[2] (Space (2 * A.dimension))) (a : SquareClass F) :
    componentSelmer A e a ≤ selmer L A.rep A.badPrimes A.localKummer a :=
  Submodule.span_le.mpr fun _ hc => hc.1

theorem endH1_of_mem_componentSelmer {e : Module.End ℚ_[2] (Space (2 * A.dimension))}
    (he : ∀ g, e * A.rep g = A.rep g * e) (a : SquareClass F)
    {c : H1 (twist A.rep (quadraticCharacter L a))} (hc : c ∈ componentSelmer A e a) :
    endH1 A.rep (quadraticCharacter L a) e (commute_apply A he) c = c := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨-, z, rfl, hz⟩ := hc
    rw [endH1_mk]
    exact congrArg _ (Subtype.ext (funext fun g => hz g))
  | zero => exact map_zero _
  | add c c' _ _ h h' => rw [map_add, h, h']
  | smul q c _ h => rw [map_smul, h]

theorem endH1_mem_componentSelmer (hA : Equivariance A) (hK : KummerDescent A)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (heR : e ∈ endSpan A) (a : SquareClass F) {c : H1 (twist A.rep (quadraticCharacter L a))}
    (hc : c ∈ selmer L A.rep A.badPrimes A.localKummer a) :
    endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c ∈ componentSelmer A e a := by
  refine Submodule.subset_span ⟨endH1_mem_selmer A hA hK heR a hc, ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨_, (endH1_mk _ _ z).symm, fun g => ?_⟩
  rw [cocycleMap_apply, ← mul_apply_eq_comp, he.1]

theorem mem_componentSelmer_iff (hA : Equivariance A) (hK : KummerDescent A)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (heR : e ∈ endSpan A) (a : SquareClass F) (c : H1 (twist A.rep (quadraticCharacter L a))) :
    c ∈ componentSelmer A e a ↔ c ∈ selmer L A.rep A.badPrimes A.localKummer a ∧
      endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2) c = c := by
  refine ⟨fun hc => ⟨componentSelmer_le A e a hc, endH1_of_mem_componentSelmer A he.2 a hc⟩,
    fun ⟨hc, h⟩ => ?_⟩
  rw [← h]
  exact endH1_mem_componentSelmer A hA hK he heR a hc

theorem componentSelmer_eq_map (hA : Equivariance A) (hK : KummerDescent A) (hF : Faltings A)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsCommutantIdempotent A e)
    (a : SquareClass F) :
    componentSelmer A e a = (selmer L A.rep A.badPrimes A.localKummer a).map
      (endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.2)) := by
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.2)
  refine le_antisymm (fun c hc => Submodule.mem_map.mpr ⟨c, componentSelmer_le A e a hc,
    endH1_of_mem_componentSelmer A he.2 a hc⟩) (Submodule.map_le_iff_le_comap.mpr fun c hc => ?_)
  exact endH1_mem_componentSelmer A hA hK he heR a hc

theorem componentSelmer_one (a : SquareClass F) :
    componentSelmer A 1 a = selmer L A.rep A.badPrimes A.localKummer a := by
  refine le_antisymm (componentSelmer_le A 1 a) fun c hc => Submodule.subset_span ⟨hc, ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨z, rfl, fun _ => rfl⟩

theorem componentRank_one (a : SquareClass F) : componentRank A 1 a = A.selmerCorank a := by
  rw [componentRank, componentSelmer_one]
  rfl

theorem componentDegree_one (hF : Faltings A) [FiniteDimensional ℚ A.Endomorphisms] :
    componentDegree A 1 = Module.finrank ℚ A.Endomorphisms := by
  let b := Module.finBasis ℚ A.Endomorphisms
  have hli : LinearIndependent ℚ_[2] fun i => A.endAction (b i) :=
    hF.2.2 _ b b.linearIndependent
  have hspan : Submodule.span ℚ_[2] (Set.range fun u => (1 : Module.End ℚ_[2]
      (Space (2 * A.dimension))) * A.endAction u) =
      Submodule.span ℚ_[2] (Set.range fun i => A.endAction (b i)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := endSpan_eq_sum A b (Submodule.subset_span ⟨u, rfl⟩)
      simp only [one_mul]
      rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨b i, one_mul _⟩
  rw [componentDegree, hspan, finrank_span_eq_card hli, Fintype.card_fin]

end B0204
