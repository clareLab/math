module

public import B0199.Moment.Arith.KummerDiscriminants
public import B0199.Moment.Arith.CompositumCharacters
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.Arithmetic.PrincipalDivisors
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField B0198.RamifiedCharacters
open scoped Classical

theorem absoluteDiscriminant_eq_natAbs (K : Type*) [Field K] [NumberField K] :
    absoluteDiscriminant K = ((discr K).natAbs : ℝ) := by
  simp [absoluteDiscriminant]

theorem absoluteDiscriminant_pos (K : Type*) [Field K] [NumberField K] :
    0 < absoluteDiscriminant K := by
  rw [absoluteDiscriminant_eq_natAbs]
  exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)

variable {p : ℕ} [Fact p.Prime]
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_intermediate_index_p (E T : IntermediateField F L) [IsGalois F T]
    [FiniteDimensional F T] (hle : E ≤ T) {s : ℕ}
    (hdeg : Module.finrank F T = p ^ (s + 1) * Module.finrank F E) :
    ∃ E₁ : IntermediateField F L, E ≤ E₁ ∧ E₁ ≤ T ∧
      Module.finrank F E₁ = p * Module.finrank F E ∧
      (E₁.fixingSubgroup.subgroupOf E.fixingSubgroup).Normal := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hNH : T.fixingSubgroup ≤ E.fixingSubgroup := IntermediateField.fixingSubgroup_le hle
  have hposE : 0 < Module.finrank F E := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, mul_zero] at hdeg
    exact Module.finrank_pos.ne' hdeg
  have hrel : T.fixingSubgroup.relIndex E.fixingSubgroup = p ^ (s + 1) := by
    have h2 := Subgroup.relIndex_mul_index hNH
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_right hposE h2
  let N := T.fixingSubgroup.subgroupOf E.fixingSubgroup
  have hcard : Nat.card (E.fixingSubgroup ⧸ N) = p ^ (s + 1) := hrel
  have : Finite (E.fixingSubgroup ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hp0 _).ne')
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := E.fixingSubgroup ⧸ N) p
    (n := s) (by rw [hcard]; exact pow_dvd_pow p (Nat.le_succ s))
  have hKi : K.index = p := by
    have h := K.card_mul_index
    rw [hK, hcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp0 s) h
  have hKn : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hKi, hcard, (Fact.out : p.Prime).pow_minFac (Nat.succ_ne_zero s)])
  let K' : Subgroup E.fixingSubgroup := K.comap (QuotientGroup.mk' N)
  have hK'n : K'.Normal := hKn.comap _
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
  have hK'i : K'.index = p := by
    show (K.comap (QuotientGroup.mk' N)).index = p
    rw [K.index_comap_of_surjective (QuotientGroup.mk'_surjective N), hKi]
  refine ⟨IntermediateField.fixedField H₁, ?_, ?_, ?_, ?_⟩
  · exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr hH₁E
  · calc IntermediateField.fixedField H₁ ≤ IntermediateField.fixedField T.fixingSubgroup :=
          (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
            (by rw [hfix]; exact hNH₁)
      _ = T := InfiniteGalois.fixedField_fixingSubgroup T
  · have : FiniteDimensional F (IntermediateField.fixedField H₁) :=
      (InfiniteGalois.isOpen_iff_finite _).mp (by rw [hfix]; exact hopen)
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix,
      ← Subgroup.relIndex_mul_index hH₁E, Subgroup.relIndex, hsub, hK'i,
      ← IntermediateField.finrank_eq_fixingSubgroup_index]
  · rw [hfix, hsub]
    exact hK'n

theorem exists_kummer_generator (E E₁ : IntermediateField F L) [FiniteDimensional F E]
    [FiniteDimensional F E₁] (hle : E ≤ E₁)
    (hidx : (E₁.fixingSubgroup.subgroupOf E.fixingSubgroup).index = p)
    (hn : (E₁.fixingSubgroup.subgroupOf E.fixingSubgroup).Normal) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hζE : ζ ∈ E) :
    ∃ r : L, r ∈ E₁ ∧ r ∉ E ∧ r ^ p ∈ E := by
  have : NumberField E := NumberField.of_module_finite F E
  have : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  set N := E₁.fixingSubgroup.subgroupOf E.fixingSubgroup with hN
  have hQ : Nat.card (E.fixingSubgroup ⧸ N) = p := hidx
  let φ : (E.fixingSubgroup ⧸ N) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hQ (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let χ₀ : Gal(L/E) →* Multiplicative (ZMod p) :=
    φ.toMonoidHom.comp ((QuotientGroup.mk' N).comp E.fixingSubgroupEquiv.symm.toMonoidHom)
  let ρ : Gal(L/E) →* Gal(L/F) :=
    E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  have hρc : Continuous ρ := continuous_subtype_val.comp (continuous_restriction E)
  have hχ : IsLocallyConstant χ₀ := isLocallyConstant_of_open_ker χ₀
    (E₁.fixingSubgroup.comap ρ) (E₁.fixingSubgroup_isOpen.preimage hρc) fun g hg => by
      show φ (QuotientGroup.mk (E.fixingSubgroupEquiv.symm g)) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hg), map_one]
  have hζbot : ζ ∈ (⊥ : IntermediateField E L) :=
    IntermediateField.algebraMap_mem _ (⟨ζ, hζE⟩ : E)
  obtain ⟨r, hr0, hrp, hσr⟩ := exists_kummer_root (p := p) ⟨χ₀, hχ⟩ ⊥ ζ hζ hζbot
  have hall : ∀ σ : Gal(L/E), σ ∈ (⊥ : IntermediateField E L).fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact σ.commutes c
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup E₁]
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg => ?_
    have hgE : g ∈ E.fixingSubgroup := IntermediateField.fixingSubgroup_le hle hg
    have e := hσr (E.fixingSubgroupEquiv ⟨g, hgE⟩) (hall _)
    have hχg : χ₀ (E.fixingSubgroupEquiv ⟨g, hgE⟩) = 1 := by
      show φ (QuotientGroup.mk (E.fixingSubgroupEquiv.symm (E.fixingSubgroupEquiv ⟨g, hgE⟩))) = 1
      rw [MulEquiv.symm_apply_apply,
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hg), map_one]
    have e' : (E.fixingSubgroupEquiv ⟨g, hgE⟩) r = r := by
      rw [show (⟨χ₀, hχ⟩ : PChar p E L).1 = χ₀ from rfl, hχg] at e
      simpa using e
    exact e'
  · intro hrE
    obtain ⟨g, hgE, hgN⟩ : ∃ g ∈ E.fixingSubgroup, g ∉ E₁.fixingSubgroup := by
      by_contra! h
      have htop : N = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨g, hg⟩ -
        exact Subgroup.mem_subgroupOf.mpr (h g hg)
      rw [htop, Subgroup.index_top] at hidx
      exact (Fact.out : p.Prime).one_lt.ne hidx
    have e := hσr (E.fixingSubgroupEquiv ⟨g, hgE⟩) (hall _)
    have hfix : (E.fixingSubgroupEquiv ⟨g, hgE⟩) r = r :=
      (E.fixingSubgroupEquiv ⟨g, hgE⟩).commutes (⟨r, hrE⟩ : E)
    have hne : χ₀ (E.fixingSubgroupEquiv ⟨g, hgE⟩) ≠ 1 := by
      show φ (QuotientGroup.mk (E.fixingSubgroupEquiv.symm (E.fixingSubgroupEquiv ⟨g, hgE⟩))) ≠ 1
      rw [MulEquiv.symm_apply_apply, Ne, map_eq_one_iff _ φ.injective, QuotientGroup.eq_one_iff]
      exact fun h => hgN (Subgroup.mem_subgroupOf.mp h)
    rw [hfix] at e
    have hk : ζ ^ (Multiplicative.toAdd (χ₀ (E.fixingSubgroupEquiv ⟨g, hgE⟩))).val = 1 :=
      (mul_right_cancel₀ hr0 (e.symm.trans (one_mul r).symm) :)
    have hd := (hζ.pow_eq_one_iff_dvd _).mp hk
    have hv0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
    apply hne
    rw [← ofAdd_toAdd (χ₀ _), (ZMod.val_eq_zero _).mp hv0, ofAdd_zero]
  · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hrp
    rw [← hb]
    exact b.2

omit [IsAlgClosure F L] in
theorem map_prod_le_of_mem (E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F)) (P : PrimeIdeal E) (hP : B0198.Moment.Arith.primeBelow E P ∈ A) :
    (∏ q ∈ A, q.asIdeal).map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  exact Ideal.prod_le_inf.trans (Finset.inf_le hP)

omit [IsAlgClosure F L] in
theorem absNorm_map_prod (E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F)) :
    (Ideal.absNorm ((∏ q ∈ A, q.asIdeal).map (algebraMap (𝓞 F) (𝓞 E))) : ℝ) =
      (∏ q ∈ A, primeNorm q) ^ Module.finrank F E := by
  rw [Ideal.absNorm_algebraMap, map_prod, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  push_cast
  rfl

theorem dvd_multiplicity_of_inertia (T E : IntermediateField F L) [NumberField E]
    (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup)
    (a : 𝓞 E) (ha : a ≠ 0) (z : L) (hzT : z ∈ T)
    (hz : z ^ p = algebraMap E L (algebraMap (𝓞 E) E a)) (P : PrimeIdeal E)
    (hP : B0198.Moment.Arith.primeBelow E P ∉ A) : p ∣ multiplicity P.asIdeal (Ideal.span {a}) := by
  have : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  obtain ⟨Q, prime, lies⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
  have lies' : Q.LiesOver (B0198.Moment.Arith.primeBelow E P).asIdeal :=
    Ideal.LiesOver.trans Q P.asIdeal (B0198.Moment.Arith.primeBelow E P).asIdeal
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
  have hd := inertia_divisibility E L P Q prime lies p (Fact.out : p.Prime).pos
    (Units.mk0 _ ha') z (by rw [Units.val_mk0]; exact hz) hfix
  rw [ord_integral P a ha] at hd
  exact_mod_cast hd

theorem log_absoluteDiscriminant_step_p (T E E₁ : IntermediateField F L)
    [FiniteDimensional F E] [FiniteDimensional F E₁] [NumberField E] [NumberField E₁]
    (hEE₁ : E ≤ E₁) (hE₁T : E₁ ≤ T) (hdeg : Module.finrank F E₁ = p * Module.finrank F E)
    (hn : (E₁.fixingSubgroup.subgroupOf E.fixingSubgroup).Normal) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hζE : ζ ∈ E) (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) :
    Real.log (absoluteDiscriminant E₁) ≤ p * Real.log (absoluteDiscriminant E) +
      Module.finrank F E * (p * Module.finrank ℚ F * Real.log p +
        (p - 1 : ℕ) ^ 2 * ∑ q ∈ A, Real.log (primeNorm q)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let : Algebra E E₁ := (IntermediateField.inclusion hEE₁).toRingHom.toAlgebra
  have : IsScalarTower F E E₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hp : Module.finrank E E₁ = p := by
    have h := Module.finrank_mul_finrank F E E₁
    rw [hdeg] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_comm _ _))
  have hidx : (E₁.fixingSubgroup.subgroupOf E.fixingSubgroup).index = p := by
    have h2 := Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_le hEE₁)
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index, hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h2
  obtain ⟨r, hrE₁, hrE, hrp⟩ := exists_kummer_generator E E₁ hEE₁ hidx hn hζ hζE
  have hr0 : r ≠ 0 := fun h => hrE (h ▸ zero_mem E)
  set b : E := ⟨r ^ p, hrp⟩ with hbdef
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 E) b
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hinjE := FaithfulSMul.algebraMap_injective (𝓞 E) E
  have hyE : algebraMap (𝓞 E) E y ≠ 0 := (map_ne_zero_iff _ hinjE).mpr hy0
  set Y : L := algebraMap E L (algebraMap (𝓞 E) E y) with hY
  set X : L := algebraMap E L (algebraMap (𝓞 E) E x) with hX
  have hY0 : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hyE
  have hbXY : r ^ p = X / Y := by
    have e := congrArg (algebraMap E L) hxy
    rw [map_div₀] at e
    exact e.symm
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hX, map_zero, map_zero, zero_div] at hbXY
    exact hr0 (pow_eq_zero_iff hp0.ne' |>.mp hbXY)
  set a : 𝓞 E := x * y ^ (p - 1) with ha
  have ha0 : a ≠ 0 := mul_ne_zero hx0 (pow_ne_zero _ hy0)
  set w : E₁ := algebraMap (𝓞 E) E₁ y * ⟨r, hrE₁⟩ with hw
  have hwL : (w : L) = Y * r := rfl
  have hwp : algebraMap (𝓞 E) E₁ a = w ^ p := by
    apply Subtype.ext
    show algebraMap E L (algebraMap (𝓞 E) E a) = ((w ^ p : E₁) : L)
    rw [IntermediateField.coe_pow, hwL, mul_pow, hbXY, ha, map_mul, map_mul, map_pow, map_pow,
      ← hX, ← hY, ← pow_sub_one_mul hp0.ne' Y]
    field_simp
  have hwE : ∀ z : E, algebraMap E E₁ z ≠ w := by
    intro z hz
    apply hrE
    have e := congrArg (fun u : E₁ => (u : L)) hz
    rw [hwL] at e
    have hr : r = (z : L) / Y := by
      rw [show ((algebraMap E E₁ z : E₁) : L) = (z : L) from rfl] at e
      rw [e]
      field_simp
    rw [hr]
    exact div_mem z.2 (algebraMap (𝓞 E) E y).2
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  set I := (∏ q ∈ A, q.asIdeal).map (algebraMap (𝓞 F) (𝓞 E)) with hIdef
  have hN : 0 < (Ideal.absNorm I : ℝ) := by
    rw [hIdef, absNorm_map_prod]
    exact pow_pos (Finset.prod_pos fun q _ =>
      lt_of_lt_of_le (by norm_num) (primeNorm_two_le q)) _
  have hI : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hN
    simp at hN
  have hram : ∀ P : PrimeIdeal E, ¬ p ∣ multiplicity P.asIdeal (Ideal.span {a}) →
      I ≤ P.asIdeal := by
    intro P hP
    by_cases hPA : B0198.Moment.Arith.primeBelow E P ∈ A
    · exact map_prod_le_of_mem E A P hPA
    · have hz : ((w : E₁) : L) ^ p = algebraMap E L (algebraMap (𝓞 E) E a) := by
        rw [← IntermediateField.coe_pow, ← hwp]
        rfl
      exact absurd (dvd_multiplicity_of_inertia T E A hA a ha0 (w : L) (hE₁T w.2) hz P hPA) hP
  have hb := natAbs_discr_kummer_le hp w a ha0 hwp hwE I hI hram
  have hcast : absoluteDiscriminant E₁ ≤ (p : ℝ) ^ (p * Module.finrank ℚ E) *
      (Ideal.absNorm I : ℝ) ^ ((p - 1) ^ 2) * absoluteDiscriminant E ^ p := by
    rw [absoluteDiscriminant_eq_natAbs, absoluteDiscriminant_eq_natAbs]
    exact_mod_cast hb
  have hd0 := absoluteDiscriminant_pos E
  have hlog := Real.log_le_log (absoluteDiscriminant_pos E₁) hcast
  rw [Real.log_mul (mul_pos (pow_pos hpR _) (pow_pos hN _)).ne' (pow_pos hd0 p).ne',
    Real.log_mul (pow_pos hpR _).ne' (pow_pos hN _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  have hNlog : Real.log (Ideal.absNorm I : ℝ) =
      Module.finrank F E * ∑ q ∈ A, Real.log (primeNorm q) := by
    rw [hIdef, absNorm_map_prod, Real.log_pow,
      Real.log_prod fun q _ => (lt_of_lt_of_le (by norm_num) (primeNorm_two_le q)).ne']
  have hm : Module.finrank ℚ E = Module.finrank ℚ F * Module.finrank F E := by
    have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    exact (Module.finrank_mul_finrank ℚ F E).symm
  rw [hNlog, hm] at hlog
  push_cast at hlog ⊢
  linarith

theorem log_absoluteDiscriminant_le_of_le_p (T : IntermediateField F L) [FiniteDimensional F T]
    [IsGalois F T] [NumberField T] (A : Finset (PrimeIdeal F))
    (hA : ∀ q : PrimeIdeal F, q ∉ A → ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver q.asIdeal →
      Q.inertia Gal(L/F) ≤ T.fixingSubgroup) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (s : ℕ) :
    ∀ (E : IntermediateField F L) [FiniteDimensional F E] [NumberField E], ζ ∈ E → E ≤ T →
      Module.finrank F T = p ^ s * Module.finrank F E →
      Real.log (absoluteDiscriminant T) ≤ p ^ s * Real.log (absoluteDiscriminant E) +
        s * p ^ s * Module.finrank F E * (p * Module.finrank ℚ F * Real.log p +
          (p - 1 : ℕ) ^ 2 * ∑ q ∈ A, Real.log (primeNorm q)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  set B : ℝ := p * Module.finrank ℚ F * Real.log p +
    (p - 1 : ℕ) ^ 2 * ∑ q ∈ A, Real.log (primeNorm q) with hBdef
  have hB : 0 ≤ B := by
    have h1 : 0 ≤ Real.log p := Real.log_nonneg hp1
    have h2 : 0 ≤ ∑ q ∈ A, Real.log (primeNorm q) := Finset.sum_nonneg fun q _ =>
      Real.log_nonneg (le_trans (by norm_num) (primeNorm_two_le q))
    positivity
  induction s with
  | zero =>
    intro E _ _ _ hle hdeg
    have heq : E = T :=
      IntermediateField.eq_of_le_of_finrank_eq hle (by rw [hdeg, pow_zero, one_mul])
    subst heq
    simp
  | succ s ih =>
    intro E _ _ hζE hle hdeg
    obtain ⟨E₁, hEE₁, hE₁T, hdeg₁, hn⟩ := exists_intermediate_index_p E T hle hdeg
    have : FiniteDimensional F E₁ := Module.finite_of_finrank_pos (by
      rw [hdeg₁]; exact Nat.mul_pos hp0 Module.finrank_pos)
    have : NumberField E₁ := NumberField.of_module_finite F E₁
    have hdegT : Module.finrank F T = p ^ s * Module.finrank F E₁ := by
      rw [hdeg, hdeg₁]
      ring
    have h1 := ih E₁ (hEE₁ hζE) hE₁T hdegT
    have h2 := log_absoluteDiscriminant_step_p T E E₁ hEE₁ hE₁T hdeg₁ hn hζ hζE A hA
    rw [← hBdef] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ p ^ s)
    have hEF : (0 : ℝ) ≤ Module.finrank F E := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left hp1
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) s) (mul_nonneg hEF hB))
    rw [hdeg₁] at h1
    push_cast at h1 h4 ⊢
    rw [pow_succ]
    linarith

end B0199.Moment.Arith
