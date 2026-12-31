module

public import B0198.Moment.Arith.Conditions
public import B0198.Arithmetic.ConjugateValuations
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRestrictionImage
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField IntermediateField IsDedekindDomain Polynomial
open scoped Pointwise ComplexConjugate

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

omit [NumberField F] [IsAlgClosure F L] in
theorem ne_zero_of_mul_self_eq {t : L} {b : Fˣ} (ht : t * t = algebraMap F L b.val) :
    t ≠ 0 := by
  rintro rfl
  rw [mul_zero, eq_comm, map_eq_zero_iff _ (algebraMap F L).injective] at ht
  exact b.ne_zero ht

omit [NumberField F] in
theorem finrank_adjoin_eq_two {t : L} {b : Fˣ} (ht : t * t = algebraMap F L b.val)
    (hb : ¬ IsSquare b.val) : Module.finrank F F⟮t⟯ = 2 := by
  have hirr : Irreducible (X ^ 2 - C b.val) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun c hc => hb ⟨c, by rw [← hc, sq]⟩
  have hmin : X ^ 2 - C b.val = minpoly F t :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [sq, ht])
      (monic_X_pow_sub_C _ two_ne_zero)
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral t), ← hmin, natDegree_X_pow_sub_C]

theorem isSquare_adicCompletion_of_fixed (p : PrimeIdeal F) (b : Fˣ) {t : L}
    (ht : t * t = algebraMap F L b.val)
    (hfix : ∀ g ∈ decomposition L (.inl p), g t = t) :
    IsSquare (algebraMap F (p.adicCompletion F) b.val) := by
  by_cases hb : IsSquare b.val
  · exact hb.map _
  have ht0 := ne_zero_of_mul_self_eq ht
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let K := F⟮t⟯
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  have : NumberField K := NumberField.of_module_finite F K
  have h2 : Module.finrank F K = 2 := finrank_adjoin_eq_two ht hb
  have : Algebra.IsQuadraticExtension F K := ⟨h2⟩
  let z : K := ⟨t, mem_adjoin_simple_self F t⟩
  have hz : algebraMap F K b.val = z * z := Subtype.ext ht.symm
  obtain ⟨σ, hσ, hu⟩ := exists_conjugation (K := F) (L := K) h2
  have hσz : σ z = -z := conjugation_root hu hb hz
  obtain ⟨hP, hPl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  set P := primeAbove L p
  have hqp : (P.under (𝓞 K)).LiesOver p.asIdeal :=
    Ideal.LiesOver.tower_bot P (P.under (𝓞 K)) p.asIdeal
  let q : PrimeIdeal K :=
    ⟨P.under (𝓞 K), inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 K) := ⟨inferInstance, hqp⟩
  have hmove : σ • q.asIdeal ≠ q.asIdeal := by
    intro he
    have hmem : σ ∈ MulAction.stabilizer Gal(K/F) (P.under (𝓞 K)) :=
      MulAction.mem_stabilizer_iff.mpr he
    rw [← ((B0198.RamifiedCharacters.decomposition_restriction_image F L p P hP hPl).1
      K).1] at hmem
    obtain ⟨g, hg, hgσ⟩ := Subgroup.mem_map.mp hmem
    have e1 : g t = t := hfix g hg
    have e2 : ((AlgEquiv.restrictNormalHom K g z : K) : L) = g t :=
      AlgEquiv.restrictNormalHom_apply K g z
    rw [hgσ, hσz, e1] at e2
    have e3 : -t = t := e2
    have e4 : (2 : L) * t = 0 := by linear_combination -e3
    exact ht0 ((mul_eq_zero.mp e4).resolve_left two_ne_zero)
  have hσσ : σ⁻¹ = σ := (hu σ⁻¹).resolve_left fun h => hσ (inv_eq_one.mp h)
  have hσQ : (σ • q.asIdeal).IsPrime := (Ideal.IsPrime.smul_iff σ).mpr inferInstance
  have hnle : ¬ q.asIdeal ≤ σ • q.asIdeal := fun hle =>
    hmove (q.isMaximal.eq_of_le hσQ.ne_top hle).symm
  obtain ⟨y, hyq, hyσ⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  have hσy : σ • y ∉ q.asIdeal := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσσ] at hyσ
    exact hyσ
  have hlt : q.valuation K (y : K) < q.valuation K (σ (y : K)) := by
    have h1 : q.valuation K (algebraMap (𝓞 K) K y) < 1 :=
      (q.valuation_lt_one_iff_mem (K := K) y).mpr hyq
    have h3 : ¬ q.valuation K (algebraMap (𝓞 K) K (σ • y)) < 1 := fun h =>
      hσy ((q.valuation_lt_one_iff_mem (K := K) _).mp h)
    exact h1.trans_le (not_lt.mp h3)
  exact square_of_valuation_lt hσ hu hq hb ⟨z, hz⟩ (y : K) hlt

omit [NumberField F] in
theorem exists_embeddingAbove (v : InfinitePlace F) :
    ∃ j : L →+* ℂ, embeddingAbove L v = some j ∧
      InfinitePlace.mk (j.comp (algebraMap F L)) = v := by
  let : Algebra F ℂ := v.embedding.toAlgebra
  let j : L →ₐ[F] ℂ := IsAlgClosed.lift
  have hj : (j : L →+* ℂ).comp (algebraMap F L) = v.embedding :=
    RingHom.ext fun x => j.commutes x
  have hex : ∃ ι : Option (L →+* ℂ), ∃ j : L →+* ℂ, ι = some j ∧
      InfinitePlace.mk (j.comp (algebraMap F L)) = v :=
    ⟨some (j : L →+* ℂ), j, rfl, by rw [hj, InfinitePlace.mk_embedding]⟩
  exact Classical.epsilon_spec (p := fun ι : Option (L →+* ℂ) => ∃ j : L →+* ℂ,
    ι = some j ∧ InfinitePlace.mk (j.comp (algebraMap F L)) = v) hex

theorem isSquare_completion_of_fixed (v : InfinitePlace F) (b : Fˣ) {t : L}
    (ht : t * t = algebraMap F L b.val)
    (hfix : ∀ g ∈ decomposition L (.inr v), g t = t) :
    IsSquare (algebraMap F v.Completion b.val) := by
  rcases v.isReal_or_isComplex with hr | hc
  swap
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    obtain ⟨z, hz⟩ := Complex.isSquare (e (algebraMap F v.Completion b.val))
    exact ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply, hz])⟩
  obtain ⟨j, hj, hjv⟩ := exists_embeddingAbove (L := L) v
  set φ := j.comp (algebraMap F L) with hφdef
  have hφ : ComplexEmbedding.IsReal φ := by
    rw [← InfinitePlace.isReal_mk_iff, hjv]
    exact hr
  have hconj : ∀ x : F, starRingAut (φ x) = φ x := fun x => by
    have e := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφ) x
    rw [ComplexEmbedding.conjugate_coe_eq] at e
    exact e
  let : Algebra F ℂ := φ.toAlgebra
  let : Algebra L ℂ := j.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c : ℂ ≃ₐ[F] ℂ := AlgEquiv.ofRingEquiv (f := starRingAut) hconj
  let g : Gal(L/F) := c.restrictNormal L
  have hg : ∀ x : L, j (g x) = conj (j x) := fun x => c.restrictNormal_commutes L x
  have hgD : g ∈ decomposition L (.inr v) := by
    change g ∈ (embeddingAbove L v).elim ⊤ (infiniteDecomposition L)
    rw [hj]
    change ∀ x, ‖j (g x)‖ = ‖j x‖
    intro x
    rw [hg, Complex.norm_conj]
  have hjt : conj (j t) = j t := by rw [← hg, hfix g hgD]
  have him : (j t).im = 0 := Complex.conj_eq_iff_im.mp hjt
  have hve : v.embedding = φ := by
    rw [← hjv]
    exact InfinitePlace.embedding_mk_eq_of_isReal hφ
  have hb : InfinitePlace.Completion.extensionEmbedding v (algebraMap F v.Completion b.val) =
      v.embedding b.val := by
    rw [AbsoluteValue.Completion.algebraMap_def, InfinitePlace.Completion.extensionEmbedding_coe,
      WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]
    simp
  obtain ⟨x, hx⟩ := InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal hr (j t).re
  refine ⟨x, (InfinitePlace.Completion.extensionEmbedding v).injective ?_⟩
  rw [hb, map_mul, ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hr, hx, hve,
    hφdef, RingHom.comp_apply, ← ht, map_mul]
  have hre : ((j t).re : ℂ) = j t := Complex.ext (by simp) (by simp [him])
  rw [hre]

omit [NumberField F] in
open scoped Classical in
theorem quadraticCharacter_apply [CharZero F] (a : SquareClass F) (g : Gal(L/F)) :
    quadraticCharacter L a g = if g (squareRoot L a) = squareRoot L a then 1 else -1 :=
  rfl

omit [NumberField F] in
theorem fixes_squareRoot_div [CharZero F] (a a' : SquareClass F) (g : Gal(L/F))
    (h : quadraticCharacter L a g = quadraticCharacter L a' g) :
    g (squareRoot L a' / squareRoot L a) = squareRoot L a' / squareRoot L a := by
  have hn := squareRoot_ne_neg L a
  have hn' := squareRoot_ne_neg L a'
  rw [quadraticCharacter_apply, quadraticCharacter_apply] at h
  rw [map_div₀]
  rcases squareRoot_conj L a g with k | k <;> rcases squareRoot_conj L a' g with k' | k'
  · rw [k, k']
  · rw [k, k', ite_eq_left rfl, ite_eq_right hn'.symm] at h
    exact absurd (congrArg Units.val h) (by norm_num)
  · rw [k, k', ite_eq_right hn.symm, ite_eq_left rfl] at h
    exact absurd (congrArg Units.val h) (by norm_num)
  · rw [k, k', neg_div_neg_eq]

omit [NumberField F] in
theorem mul_self_squareRoot_div (a a' : SquareClass F) :
    squareRoot L a' / squareRoot L a * (squareRoot L a' / squareRoot L a) =
      algebraMap F L ((Quotient.out a)⁻¹ * Quotient.out a').val := by
  rw [div_mul_div_comm, ← sq, ← sq, squareRoot_sq, squareRoot_sq, Units.val_mul,
    Units.val_inv_eq_inv_val, map_mul, map_inv₀, inv_mul_eq_div]

omit [NumberField F] in
theorem localClass_eq_of_isSquare {k : Type*} [Field k] [Algebra F k] (a a' : SquareClass F)
    (h : IsSquare (algebraMap F k ((Quotient.out a)⁻¹ * Quotient.out a').val)) :
    localClass k a = localClass k a' := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_eq_zero_iff _ (algebraMap F k).injective] at hc
    exact Units.ne_zero _ hc
  unfold localClass
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]
  refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, sq, ← hc]
  rfl

theorem localClassFromCharacters : LocalClassFromCharacters := by
  intro F L _ _ _ _ _ a a'
  have ht := mul_self_squareRoot_div (L := L) a a'
  exact ⟨fun p hp => localClass_eq_of_isSquare a a' (isSquare_adicCompletion_of_fixed p _ ht
      fun g hg => fixes_squareRoot_div a a' g (hp g hg)),
    fun v hv => localClass_eq_of_isSquare a a' (isSquare_completion_of_fixed v _ ht
      fun g hg => fixes_squareRoot_div a a' g (hv g hg))⟩

end B0198.Moment.Arith
