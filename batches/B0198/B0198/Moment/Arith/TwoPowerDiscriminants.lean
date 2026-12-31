module

public import B0198.Moment.Arith.QuadraticDiscriminants
public import B0198.Moment.Arith.SplitPrimes
public import B0198.Moment.Arith.Conditions
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.Arithmetic.PrincipalDivisors
public import B0198.Arithmetic.PrimeSquares
public import Mathlib.GroupTheory.Sylow
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters
open scoped Classical

theorem absoluteDiscriminant_eq_natAbs (K : Type*) [Field K] [NumberField K] :
    absoluteDiscriminant K = ((discr K).natAbs : ℝ) := by
  simp [absoluteDiscriminant]

theorem absoluteDiscriminant_pos (K : Type*) [Field K] [NumberField K] :
    0 < absoluteDiscriminant K := by
  rw [absoluteDiscriminant_eq_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_intermediate_index_two (E T : IntermediateField F L) [IsGalois F T]
    [FiniteDimensional F T] (hle : E ≤ T) {s : ℕ}
    (hdeg : Module.finrank F T = 2 ^ (s + 1) * Module.finrank F E) :
    ∃ E₁ : IntermediateField F L, E ≤ E₁ ∧ E₁ ≤ T ∧
      Module.finrank F E₁ = 2 * Module.finrank F E := by
  have hNH : T.fixingSubgroup ≤ E.fixingSubgroup := IntermediateField.fixingSubgroup_le hle
  have hNn : T.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois T).mpr inferInstance
  have hposE : 0 < Module.finrank F E := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, mul_zero] at hdeg
    exact Module.finrank_pos.ne' hdeg
  have hrel : T.fixingSubgroup.relIndex E.fixingSubgroup = 2 ^ (s + 1) := by
    have h2 := Subgroup.relIndex_mul_index hNH
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_right hposE h2
  let N := T.fixingSubgroup.subgroupOf E.fixingSubgroup
  have hcard : Nat.card (E.fixingSubgroup ⧸ N) = 2 ^ (s + 1) := hrel
  have : Finite (E.fixingSubgroup ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := E.fixingSubgroup ⧸ N) 2
    (n := s) (by rw [hcard]; exact pow_dvd_pow 2 (Nat.le_succ s))
  have hKi : K.index = 2 := by
    have h := K.card_mul_index
    rw [hK, hcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  let K' : Subgroup E.fixingSubgroup := K.comap (QuotientGroup.mk' N)
  have hK'i : K'.index = 2 := by
    show (K.comap (QuotientGroup.mk' N)).index = 2
    rw [K.index_comap_of_surjective (QuotientGroup.mk'_surjective N), hKi]
  let H₁ : Subgroup Gal(L/F) := K'.map E.fixingSubgroup.subtype
  have hsub : H₁.subgroupOf E.fixingSubgroup = K' :=
    Subgroup.comap_map_eq_self_of_injective E.fixingSubgroup.subtype_injective K'
  have hH₁E : H₁ ≤ E.fixingSubgroup := Subgroup.map_subtype_le K'
  have hNH₁ : T.fixingSubgroup ≤ H₁ := by
    intro g hg
    refine Subgroup.mem_map.mpr ⟨⟨g, hNH hg⟩, ?_, rfl⟩
    show QuotientGroup.mk' N ⟨g, hNH hg⟩ ∈ K
    have h1 : QuotientGroup.mk' N ⟨g, hNH hg⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hg)
    rw [h1]
    exact K.one_mem
  have hopen : IsOpen (H₁ : Set Gal(L/F)) := Subgroup.isOpen_mono hNH₁ T.fixingSubgroup_isOpen
  have hclosed : IsClosed (H₁ : Set Gal(L/F)) := Subgroup.isClosed_of_isOpen _ hopen
  have hfix : (IntermediateField.fixedField H₁).fixingSubgroup = H₁ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H₁, hclosed⟩
  refine ⟨IntermediateField.fixedField H₁, ?_, ?_, ?_⟩
  · exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr hH₁E
  · calc IntermediateField.fixedField H₁ ≤ IntermediateField.fixedField T.fixingSubgroup :=
          (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr (by rw [hfix]; exact hNH₁)
      _ = T := InfiniteGalois.fixedField_fixingSubgroup T
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix,
      ← Subgroup.relIndex_mul_index hH₁E, Subgroup.relIndex, hsub, hK'i,
      ← IntermediateField.finrank_eq_fixingSubgroup_index]

omit [IsAlgClosure F L] in
theorem map_prod_le_of_mem (E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F)) (P : PrimeIdeal E) (hP : primeBelow E P ∈ A) :
    (∏ p ∈ A, p.asIdeal).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  exact Ideal.prod_le_inf.trans (Finset.inf_le hP)

omit [IsAlgClosure F L] in
theorem absNorm_map_prod (E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F)) :
    (Ideal.absNorm ((∏ p ∈ A, p.asIdeal).map (algebraMap (𝓞 F) (𝓞 E))) : ℝ) =
      (∏ p ∈ A, primeNorm p) ^ Module.finrank F E := by
  rw [Ideal.absNorm_algebraMap, map_prod, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  push_cast
  rfl

theorem two_dvd_multiplicity_of_inertia (T E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup)
    (a : 𝓞 E) (ha : a ≠ 0) (z : L) (hzT : z ∈ T)
    (hz : z ^ 2 = algebraMap E L (algebraMap (𝓞 E) E a)) (P : PrimeIdeal E)
    (hP : primeBelow E P ∉ A) : 2 ∣ multiplicity P.asIdeal (Ideal.span {a}) := by
  have : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  obtain ⟨Q, prime, lies⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
  have lies' : Q.LiesOver (primeBelow E P).asIdeal :=
    Ideal.LiesOver.trans Q P.asIdeal (primeBelow E P).asIdeal
  have hinert := hA _ hP Q prime lies'
  let ρ : Gal(L/E) →* Gal(L/F) :=
    E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  have hρx : ∀ (σ : Gal(L/E)) (x : 𝓞 L), ρ σ • x = σ • x := fun σ x => RingOfIntegers.ext rfl
  have hfix : ∀ g ∈ Q.inertia Gal(L/E), g z = z := by
    intro g hg
    have hg' : ρ g ∈ Q.inertia Gal(L/F) := by
      rw [Ideal.mem_inertia] at hg ⊢
      intro x
      rw [hρx]
      exact hg x
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hinert hg') z hzT
  have ha' : algebraMap (𝓞 E) E a ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)]
    exact ha
  have hd := inertia_divisibility E L P Q prime lies 2 two_pos (Units.mk0 _ ha') z
    (by rw [Units.val_mk0]; exact hz) hfix
  rw [ord_integral P a ha] at hd
  exact_mod_cast hd

theorem log_absoluteDiscriminant_step (T E E₁ : IntermediateField F L) [NumberField E]
    [NumberField E₁] (hEE₁ : E ≤ E₁) (hE₁T : E₁ ≤ T)
    (hdeg : Module.finrank F E₁ = 2 * Module.finrank F E) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) :
    Real.log (absoluteDiscriminant E₁) ≤ 2 * Real.log (absoluteDiscriminant E) +
      Module.finrank F E *
        (2 * Module.finrank ℚ F * Real.log 2 + ∑ p ∈ A, Real.log (primeNorm p)) := by
  let : Algebra E E₁ := (IntermediateField.inclusion hEE₁).toRingHom.toAlgebra
  have : IsScalarTower F E E₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : Module.finrank E E₁ = 2 := by
    have h := Module.finrank_mul_finrank F E E₁
    rw [hdeg] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_comm _ _))
  set I := (∏ p ∈ A, p.asIdeal).map (algebraMap (𝓞 F) (𝓞 E)) with hIdef
  have hN : 0 < (Ideal.absNorm I : ℝ) := by
    rw [hIdef, absNorm_map_prod]
    exact pow_pos (Finset.prod_pos fun p _ => lt_of_lt_of_le (by norm_num) (primeNorm_two_le p)) _
  have hI : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hN
    simp at hN
  have hodd : ∀ (w : E₁) (a : 𝓞 E), a ≠ 0 → algebraMap (𝓞 E) E₁ a = w ^ 2 →
      (∀ y : E, algebraMap E E₁ y ≠ w) →
      ∀ P : PrimeIdeal E, ¬ 2 ∣ multiplicity P.asIdeal (Ideal.span {a}) → I ≤ P.asIdeal := by
    intro w a ha hw _ P hP
    by_cases hPA : primeBelow E P ∈ A
    · exact map_prod_le_of_mem E A P hPA
    · have hz : ((w : E₁) : L) ^ 2 = algebraMap E L (algebraMap (𝓞 E) E a) := by
        rw [← IntermediateField.coe_pow, ← hw]
        rfl
      exact absurd (two_dvd_multiplicity_of_inertia T E A hA a ha (w : L) (hE₁T w.2) hz P hPA) hP
  have hb := natAbs_discr_quadratic_le h2 I hI hodd
  have hcast : absoluteDiscriminant E₁ ≤
      4 ^ Module.finrank ℚ E * (Ideal.absNorm I : ℝ) * absoluteDiscriminant E ^ 2 := by
    rw [absoluteDiscriminant_eq_natAbs, absoluteDiscriminant_eq_natAbs]
    exact_mod_cast hb
  have hd0 := absoluteDiscriminant_pos E
  have hlog := Real.log_le_log (absoluteDiscriminant_pos E₁) hcast
  rw [Real.log_mul (mul_pos (by positivity) hN).ne' (pow_pos hd0 2).ne',
    Real.log_mul (by positivity) hN.ne', Real.log_pow, Real.log_pow] at hlog
  have hNlog : Real.log (Ideal.absNorm I : ℝ) =
      Module.finrank F E * ∑ p ∈ A, Real.log (primeNorm p) := by
    rw [hIdef, absNorm_map_prod, Real.log_pow,
      Real.log_prod fun p _ => (lt_of_lt_of_le (by norm_num) (primeNorm_two_le p)).ne']
  have hm : Module.finrank ℚ E = Module.finrank ℚ F * Module.finrank F E := by
    have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    exact (Module.finrank_mul_finrank ℚ F E).symm
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hNlog, hm, h4] at hlog
  push_cast at hlog
  linarith

theorem log_absoluteDiscriminant_le_of_le (T : IntermediateField F L) [FiniteDimensional F T]
    [IsGalois F T] [NumberField T] (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) (s : ℕ) :
    ∀ (E : IntermediateField F L) [NumberField E], E ≤ T →
      Module.finrank F T = 2 ^ s * Module.finrank F E →
      Real.log (absoluteDiscriminant T) ≤ 2 ^ s * Real.log (absoluteDiscriminant E) +
        s * 2 ^ s * Module.finrank F E *
          (2 * Module.finrank ℚ F * Real.log 2 + ∑ p ∈ A, Real.log (primeNorm p)) / 2 := by
  induction s with
  | zero =>
    intro E _ hle hdeg
    have heq : E = T :=
      IntermediateField.eq_of_le_of_finrank_eq hle (by rw [hdeg, pow_zero, one_mul])
    subst heq
    simp
  | succ s ih =>
    intro E _ hle hdeg
    obtain ⟨E₁, hEE₁, hE₁T, hdeg₁⟩ := exists_intermediate_index_two E T hle hdeg
    have : FiniteDimensional F E₁ := Module.finite_of_finrank_pos (by
      rw [hdeg₁]; exact Nat.mul_pos two_pos Module.finrank_pos)
    have : NumberField E₁ := NumberField.of_module_finite F E₁
    have hdegT : Module.finrank F T = 2 ^ s * Module.finrank F E₁ := by
      rw [hdeg, hdeg₁]
      ring
    have h1 := ih E₁ hE₁T hdegT
    have h2 := log_absoluteDiscriminant_step T E E₁ hEE₁ hE₁T hdeg₁ A hA
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ s)
    rw [hdeg₁] at h1
    push_cast at h1 ⊢
    rw [pow_succ]
    linarith

theorem twoPowerDiscriminantBound : TwoPowerDiscriminantBound := by
  intro F L _ _ _ _ _ K₀ T _ _ _ _ hle s hdeg A _ hA
  have h := log_absoluteDiscriminant_le_of_le T A hA s K₀ hle hdeg
  have hs : (s : ℝ) * 2 ^ (s - 1) = s * 2 ^ s / 2 := by
    cases s with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have he : (s : ℝ) * 2 ^ (s - 1) * Module.finrank F K₀ *
      (2 * Module.finrank ℚ F * Real.log 2 + ∑ p ∈ A, Real.log (primeNorm p)) =
      s * 2 ^ s * Module.finrank F K₀ *
        (2 * Module.finrank ℚ F * Real.log 2 + ∑ p ∈ A, Real.log (primeNorm p)) / 2 := by
    rw [hs]
    ring
  rw [he]
  exact h

end B0198.Moment.Arith
