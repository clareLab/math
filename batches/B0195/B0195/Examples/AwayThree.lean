module

public import B0195.Examples.Congruence
public import Mathlib.Data.ZMod.QuotientGroup

public section

namespace B0195

open Matrix B0174 B0135 GroupApproximation Filter MeasureTheory ProbabilityTheory
open scoped MatrixGroups

theorem map_elementarySL_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : Fin 3) (s : R) :
    Matrix.SpecialLinearGroup.map f (elementarySL i j s) = elementarySL i j (f s) := by
  by_cases hij : i = j
  · simp [elementarySL, hij]
  · apply Subtype.ext
    ext a b
    show f ((elementarySL i j s).1 a b) = (elementarySL i j (f s)).1 a b
    rw [coe_elementarySL hij, coe_elementarySL hij, Matrix.transvection, Matrix.transvection,
      Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply, Matrix.single_apply,
      Matrix.single_apply]
    split_ifs <;> simp

theorem eq_zero_of_forall_two_pow_dvd {x : ℤ} (h : ∀ j : ℕ, (2 : ℤ) ^ (j + 1) ∣ x) : x = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h x.natAbs) ?_
  rw [Int.natAbs_pow]
  have : x.natAbs < 2 ^ x.natAbs := Nat.lt_two_pow_self
  calc x.natAbs < 2 ^ x.natAbs := this
    _ ≤ 2 ^ (x.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    _ = (2 : ℤ).natAbs ^ (x.natAbs + 1) := rfl

theorem coprime_three_two_pow (j : ℕ) : Nat.Coprime 3 (2 ^ (j + 1)) :=
  Nat.Coprime.pow_right _ (by decide)

theorem awayThreeReduction_algebraMap (m : ℕ) (h : Nat.Coprime 3 m) (a : ℤ) :
    awayThreeReduction m h (algebraMap ℤ (Localization.Away (3 : ℤ)) a) = (a : ZMod m) := by
  unfold awayThreeReduction
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem awayThreeReduction_comp (m : ℕ) (h : Nat.Coprime 3 m) :
    (awayThreeReduction m h).comp (algebraMap ℤ (Localization.Away (3 : ℤ))) =
      Int.castRingHom (ZMod m) :=
  RingHom.ext_int _ _

theorem awayThreeReduction_cast {m m' : ℕ} (hm : Nat.Coprime 3 m) (hm' : Nat.Coprime 3 m')
    (hdvd : m ∣ m') (r : Localization.Away (3 : ℤ)) :
    ZMod.castHom hdvd (ZMod m) (awayThreeReduction m' hm' r) =
      awayThreeReduction m hm r := by
  have : (ZMod.castHom hdvd (ZMod m)).comp (awayThreeReduction m' hm') =
      awayThreeReduction m hm :=
    IsLocalization.ringHom_ext (Submonoid.powers (3 : ℤ)) (RingHom.ext_int _ _)
  exact congrArg (fun f : Localization.Away (3 : ℤ) →+* ZMod m => f r) this

theorem eq_zero_of_forall_reduction {r : Localization.Away (3 : ℤ)}
    (h : ∀ j : ℕ, awayThreeReduction (2 ^ (j + 1)) (coprime_three_two_pow j) r = 0) :
    r = 0 := by
  obtain ⟨k, a, hka⟩ := IsLocalization.Away.surj (3 : ℤ) r
  have ha : a = 0 := by
    refine eq_zero_of_forall_two_pow_dvd fun j => ?_
    have := congrArg (awayThreeReduction (2 ^ (j + 1)) (coprime_three_two_pow j)) hka
    rw [map_mul, map_pow, h j, zero_mul, awayThreeReduction_algebraMap] at this
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd a (2 ^ (j + 1))).1 this.symm
    exact_mod_cast h2
  rw [ha, map_zero] at hka
  have hu : IsUnit (algebraMap ℤ (Localization.Away (3 : ℤ)) 3 ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit (3 : ℤ)).pow k
  exact (hu.mul_left_eq_zero).1 hka

theorem algebraMap_injective_awayThree :
    Function.Injective (algebraMap ℤ (Localization.Away (3 : ℤ))) :=
  IsLocalization.injective (Localization.Away (3 : ℤ)) (M := Submonoid.powers (3 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (3 : ℤ) ≠ 0))

theorem awayThreeGroupReduction_apply (m : ℕ) (h : Nat.Coprime 3 m) (k : awayThreeGroup)
    (a b : Fin 3) :
    ((awayThreeGroupReduction m h k : SL(3, ZMod m)) : Matrix (Fin 3) (Fin 3) (ZMod m)) a b =
      awayThreeReduction m h ((k : SL(3, Localization.Away (3 : ℤ))).1 a b) :=
  rfl

theorem mem_ker_awayThreeGroupReduction (m : ℕ) (h : Nat.Coprime 3 m)
    (k : awayThreeGroup) :
    k ∈ (awayThreeGroupReduction m h).ker ↔ ∀ a b, awayThreeReduction m h
      ((k : SL(3, Localization.Away (3 : ℤ))).1 a b - (1 : Matrix (Fin 3) (Fin 3) _) a b) = 0 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hk a b
    have := congrArg (fun x : SL(3, ZMod m) => (x : Matrix (Fin 3) (Fin 3) (ZMod m)) a b) hk
    simp only [awayThreeGroupReduction_apply, Matrix.SpecialLinearGroup.coe_one] at this
    rw [map_sub, this]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · intro hk
    apply Subtype.ext
    ext a b
    have := hk a b
    rw [map_sub, sub_eq_zero] at this
    rw [awayThreeGroupReduction_apply, Matrix.SpecialLinearGroup.coe_one, this]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

theorem zpowers_eq_toSubgroup (a : ℤ) :
    Subgroup.zpowers (Multiplicative.ofAdd a) = (AddSubgroup.zmultiples a).toSubgroup := by
  ext x
  show x ∈ Subgroup.zpowers _ ↔ Multiplicative.toAdd x ∈ AddSubgroup.zmultiples a
  rw [Subgroup.mem_zpowers_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← ofAdd_zsmul]; exact (congrArg Multiplicative.ofAdd hk).trans (ofAdd_toAdd x)⟩

theorem index_zpowers_ofAdd (a : ℤ) :
    (Subgroup.zpowers (Multiplicative.ofAdd a)).index = a.natAbs := by
  rw [zpowers_eq_toSubgroup, AddSubgroup.index_toSubgroup, Int.index_zmultiples]

theorem mem_zpowers_ofAdd_iff (a : ℤ) (x : Multiplicative ℤ) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd a) ↔ a ∣ Multiplicative.toAdd x := by
  rw [zpowers_eq_toSubgroup]
  exact Int.mem_zmultiples_iff

theorem iInf_zpowers_two_pow :
    ⨅ j : ℕ, Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (j + 1))) = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  have h := eq_zero_of_forall_two_pow_dvd fun j =>
    (mem_zpowers_ofAdd_iff _ x).1 (Subgroup.mem_iInf.1 hx j)
  exact Subgroup.mem_bot.2 (by rw [← ofAdd_toAdd x, h]; rfl)

instance (j : ℕ) : NeZero (2 ^ (j + 1)) := ⟨by positivity⟩

theorem awayThreeChain_residual : IsResidualChain awayThreeChain := by
  refine ⟨fun j => ?_, fun j => ⟨?_⟩, fun i j hij => ?_, ?_⟩
  · unfold awayThreeChain
    infer_instance
  · rw [awayThreeChain, Subgroup.index_prod, index_zpowers_ofAdd]
    refine mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero) (by positivity)
  · refine Subgroup.prod_mono (fun k hk => ?_) (fun x hx => ?_)
    · rw [mem_ker_awayThreeGroupReduction] at hk ⊢
      intro a b
      rw [← awayThreeReduction_cast (coprime_three_two_pow i) (coprime_three_two_pow j)
        (pow_dvd_pow 2 (Nat.succ_le_succ hij)), hk a b, map_zero]
    · rw [mem_zpowers_ofAdd_iff] at hx ⊢
      exact (pow_dvd_pow 2 (Nat.succ_le_succ hij)).trans hx
  · refine le_bot_iff.1 fun x hx => ?_
    have h2 : x.2 ∈ ⨅ j : ℕ, Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (j + 1))) :=
      Subgroup.mem_iInf.2 fun j => (Subgroup.mem_prod.1 (Subgroup.mem_iInf.1 hx j)).2
    rw [iInf_zpowers_two_pow, Subgroup.mem_bot] at h2
    have h1 : x.1 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      ext a b
      have := eq_zero_of_forall_reduction fun j =>
        (mem_ker_awayThreeGroupReduction _ _ x.1).1
          (Subgroup.mem_prod.1 (Subgroup.mem_iInf.1 hx j)).1 a b
      rw [sub_eq_zero] at this
      exact this
    exact Subgroup.mem_bot.2 (Prod.ext h1 h2)

theorem awayThreeSubgroup_index : awayThreeSubgroup.index = 0 := by
  have : Infinite (Multiplicative ℤ) := Infinite.of_injective _ Multiplicative.ofAdd.injective
  have hle : awayThreeSubgroup ≤ (⊤ : Subgroup awayThreeGroup).prod ⊥ :=
    Subgroup.prod_mono le_top le_rfl
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot,
    Nat.card_eq_zero_of_infinite, mul_zero, zero_dvd_iff] at hdvd
  exact hdvd

theorem mem_awayThreeGroup_of_integer (g : SL(3, ℤ)) :
    Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (3 : ℤ))) g ∈
      awayThreeGroup :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

theorem transvection_mem_awayThreeGroup : awayThreeTransvection ∈ awayThreeGroup :=
  Subgroup.subset_closure (Or.inr rfl)

theorem awayThreeTransvection_eq : awayThreeTransvection =
    elementarySL 0 1 (2 * IsLocalization.Away.invSelf (3 : ℤ)) := by
  apply Subtype.ext
  rw [coe_elementarySL (by decide)]
  rfl

theorem sup_ker_eq_top (j : ℕ) :
    (Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (3 : ℤ)))).range.subgroupOf
      awayThreeGroup ⊔ (awayThreeGroupReduction (2 ^ (j + 1))
        (coprime_three_two_pow j)).ker = ⊤ := by
  set n := 2 ^ (j + 1)
  set hn := coprime_three_two_pow j
  set S := (Matrix.SpecialLinearGroup.map
      (algebraMap ℤ (Localization.Away (3 : ℤ)))).range.subgroupOf
      awayThreeGroup ⊔ (awayThreeGroupReduction n hn).ker with hS
  have hgen : awayThreeGroup ≤ S.map awayThreeGroup.subtype := by
    refine Subgroup.closure_le _ |>.2 fun x hx => ?_
    rcases hx with ⟨g, rfl⟩ | hx
    · exact ⟨⟨_, mem_awayThreeGroup_of_integer g⟩,
        Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 ⟨g, rfl⟩), rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨⟨awayThreeTransvection, transvection_mem_awayThreeGroup⟩, ?_, rfl⟩
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective
        (awayThreeReduction n hn (2 * IsLocalization.Away.invSelf (3 : ℤ)))
      let v : awayThreeGroup := ⟨_, mem_awayThreeGroup_of_integer (elementarySL 0 1 a)⟩
      have hv : v ∈ (Matrix.SpecialLinearGroup.map
          (algebraMap ℤ (Localization.Away (3 : ℤ)))).range.subgroupOf awayThreeGroup :=
        Subgroup.mem_subgroupOf.2 ⟨_, rfl⟩
      have hw : v⁻¹ * ⟨awayThreeTransvection, transvection_mem_awayThreeGroup⟩ ∈
          (awayThreeGroupReduction n hn).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        show Matrix.SpecialLinearGroup.map (awayThreeReduction n hn)
            (Matrix.SpecialLinearGroup.map (algebraMap ℤ _) (elementarySL 0 1 a)) =
          Matrix.SpecialLinearGroup.map (awayThreeReduction n hn) awayThreeTransvection
        rw [awayThreeTransvection_eq, map_elementarySL_ringHom, map_elementarySL_ringHom,
          map_elementarySL_ringHom, awayThreeReduction_algebraMap, ha]
      have : (⟨awayThreeTransvection, transvection_mem_awayThreeGroup⟩ :
          awayThreeGroup) = v * (v⁻¹ * ⟨awayThreeTransvection,
            transvection_mem_awayThreeGroup⟩) := by group
      rw [this]
      exact Subgroup.mul_mem_sup hv hw
  refine eq_top_iff.2 fun k _ => ?_
  obtain ⟨k', hk', hkk'⟩ := hgen k.2
  have : k' = k := Subtype.ext hkk'
  rw [← this]
  exact hk'

theorem sup_awayThreeChain (j : ℕ) :
    awayThreeSubgroup ⊔ awayThreeChain j = (⊤ : Subgroup awayThreeGroup).prod
      (Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (j + 1)))) := by
  refine le_antisymm (sup_le (Subgroup.prod_mono le_top bot_le)
    (Subgroup.prod_mono le_top le_rfl)) fun x hx => ?_
  have h1 := (sup_ker_eq_top j).symm ▸ Subgroup.mem_top x.1
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  have hx2 := (Subgroup.mem_prod.1 hx).2
  have : x = (y, 1) * (z, x.2) := by rw [Prod.mk_mul_mk, hyz, one_mul]
  rw [this]
  exact Subgroup.mul_mem_sup (Subgroup.mem_prod.2 ⟨hy, Subgroup.one_mem _⟩)
    (Subgroup.mem_prod.2 ⟨hz, hx2⟩)

theorem algebraMap_ne_two_invSelf (n : ℤ) :
    algebraMap ℤ (Localization.Away (3 : ℤ)) n ≠ 2 * IsLocalization.Away.invSelf (3 : ℤ) := by
  intro h
  have h3 := congrArg (fun r => algebraMap ℤ (Localization.Away (3 : ℤ)) 3 * r) h
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, ← map_mul,
    show (2 : Localization.Away (3 : ℤ)) = algebraMap ℤ _ 2 by simp] at h3
  have := algebraMap_injective_awayThree h3
  omega

theorem awayThree_top_prod_bot_ne :
    (⊤ : Subgroup awayThreeGroup).prod ⊥ ≠ awayThreeSubgroup := by
  intro h
  have hmem : ((⟨awayThreeTransvection, transvection_mem_awayThreeGroup⟩ :
      awayThreeGroup), (1 : Multiplicative ℤ)) ∈ awayThreeSubgroup := by
    rw [← h]
    exact Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
  obtain ⟨g, hg⟩ := Subgroup.mem_subgroupOf.1 (Subgroup.mem_prod.1 hmem).1
  have := congrArg (fun x : SL(3, Localization.Away (3 : ℤ)) => x.1 0 1) hg
  simp only at this
  exact algebraMap_ne_two_invSelf (g.1 0 1) (this.trans (by
    rw [awayThreeTransvection_eq, coe_elementarySL (by decide)]
    simp [Matrix.transvection]))

theorem algebraMap_specialLinear_injective :
    Function.Injective (Matrix.SpecialLinearGroup.map
      (algebraMap ℤ (Localization.Away (3 : ℤ))) : SL(3, ℤ) → _) := by
  intro g g' h
  apply Subtype.ext
  ext a b
  have := congrArg (fun x : SL(3, Localization.Away (3 : ℤ)) => x.1 a b) h
  exact algebraMap_injective_awayThree this

noncomputable def awayThreeEmbedding : awayThreeSubgroup →* SL(3, ℤ) :=
  (MonoidHom.ofInjective algebraMap_specialLinear_injective).symm.toMonoidHom.comp
    { toFun := fun h => ⟨((h : awayThreeGroup × Multiplicative ℤ).1 :
          SL(3, Localization.Away (3 : ℤ))),
        Subgroup.mem_subgroupOf.1 (Subgroup.mem_prod.1 h.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem map_awayThreeEmbedding (h : awayThreeSubgroup) :
    Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (3 : ℤ)))
      (awayThreeEmbedding h) =
      ((h : awayThreeGroup × Multiplicative ℤ).1 : SL(3, Localization.Away (3 : ℤ))) := by
  have := (MonoidHom.ofInjective algebraMap_specialLinear_injective).apply_symm_apply
    ⟨((h : awayThreeGroup × Multiplicative ℤ).1 : SL(3, Localization.Away (3 : ℤ))),
      Subgroup.mem_subgroupOf.1 (Subgroup.mem_prod.1 h.2).1⟩
  exact congrArg Subtype.val this

def integerElement (g : SL(3, ℤ)) : awayThreeSubgroup :=
  ⟨(⟨_, mem_awayThreeGroup_of_integer g⟩, 1),
    Subgroup.mem_prod.2 ⟨Subgroup.mem_subgroupOf.2 ⟨g, rfl⟩, Subgroup.one_mem _⟩⟩

theorem awayThreeEmbedding_integerElement (g : SL(3, ℤ)) :
    awayThreeEmbedding (integerElement g) = g := by
  apply algebraMap_specialLinear_injective
  rw [map_awayThreeEmbedding]
  rfl

theorem uniformExpansion_awayThree :
    UniformExpansion awayThreeSubgroup awayThreeChain := by
  obtain ⟨Q, ε, hQ⟩ := specialLinear_hasKazhdanPropertyT
  have hrange : awayThreeEmbedding.range = ⊤ :=
    eq_top_iff.2 fun g _ => ⟨integerElement g, awayThreeEmbedding_integerElement g⟩
  have hfin : awayThreeEmbedding.range.FiniteIndex := by
    rw [hrange]
    infer_instance
  refine kazhdan_uniform_expansion _ awayThreeSubgroup awayThreeChain SL(3, ℤ) Q ε hQ
    awayThreeEmbedding hfin (fun j => principalCongruenceSubgroup 3 (2 ^ (j + 1)))
    (fun j => finiteIndex_principalCongruenceSubgroup _) (Eventually.of_forall fun j => ?_)
  ext h
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, awayThreeChain, Subgroup.mem_prod]
  have h2 : ((h : awayThreeGroup × Multiplicative ℤ)).2 = 1 :=
    Subgroup.mem_bot.1 (Subgroup.mem_prod.1 h.2).2
  rw [h2, mem_ker_awayThreeGroupReduction, mem_principalCongruenceSubgroup]
  simp only [Subgroup.one_mem, and_true]
  have hentry : ∀ a b, ((h : awayThreeGroup × Multiplicative ℤ).1 :
      SL(3, Localization.Away (3 : ℤ))).1 a b =
        algebraMap ℤ _ ((awayThreeEmbedding h).1 a b) := by
    intro a b
    rw [← map_awayThreeEmbedding]
    rfl
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [hentry, show ((1 : Matrix (Fin 3) (Fin 3) (Localization.Away (3 : ℤ))) a b) =
    algebraMap ℤ _ ((1 : Matrix (Fin 3) (Fin 3) ℤ) a b) by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab], ← map_sub,
    awayThreeReduction_algebraMap, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem exists_integer_lift_two (y : SL(3, ZMod 2)) :
    ∃ g : SL(3, ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g = y := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨l, -, -, rfl⟩ := isElementaryProduct_ten y
  refine ⟨(l.map fun x => elementarySL x.1 x.2.1 (x.2.2.val : ℤ)).prod, ?_⟩
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, map_elementarySL_ringHom, eq_intCast, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem reduction_integerElement (g : SL(3, ℤ)) :
    awayThreeGroupReduction 2 (by decide)
      ((integerElement g : awayThreeGroup × Multiplicative ℤ).1) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g := by
  show Matrix.SpecialLinearGroup.map (awayThreeReduction 2 _)
    (Matrix.SpecialLinearGroup.map (algebraMap ℤ _) g) = _
  rw [← MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_comp_map,
    awayThreeReduction_comp]

theorem awayThree_isPretransitive :
    MulAction.IsPretransitive awayThreeSubgroup (SpecialLinearModular 2) := by
  refine ⟨fun x y => ?_⟩
  let x' : SL(3, ZMod 2) := x
  let y' : SL(3, ZMod 2) := y
  obtain ⟨g, hg⟩ := exists_integer_lift_two (y' * x'⁻¹)
  refine ⟨integerElement g, ?_⟩
  have : awayThreeGroupReduction 2 (by decide)
      ((integerElement g : awayThreeGroup × Multiplicative ℤ).1) * x' = y' := by
    rw [reduction_integerElement, hg, inv_mul_cancel_right]
  exact this

theorem awayThree_trivial_action :
    ∀ h ∈ (awayThreeChain 0).subgroupOf awayThreeSubgroup,
      ∀ ℓ : SpecialLinearModular 2, h • ℓ = ℓ := by
  intro h hh ℓ
  let ℓ' : SL(3, ZMod 2) := ℓ
  have h1 := (Subgroup.mem_prod.1 (Subgroup.mem_subgroupOf.1 hh)).1
  have h2 : awayThreeGroupReduction 2 (by decide)
      ((h : awayThreeGroup × Multiplicative ℤ).1) = 1 := by
    rw [← MonoidHom.mem_ker, mem_ker_awayThreeGroupReduction]
    intro a b
    rw [← awayThreeReduction_cast (by decide) (coprime_three_two_pow 0) (by norm_num),
      (mem_ker_awayThreeGroupReduction _ _ _).1 h1 a b, map_zero]
  have : awayThreeGroupReduction 2 (by decide)
      ((h : awayThreeGroup × Multiplicative ℤ).1) * ℓ' = ℓ' := by
    rw [h2, one_mul]
  exact this

theorem away_three_counterexample : AwayThreeCounterexample := by
  have hc := awayThreeChain_residual
  have hexp := uniformExpansion_awayThree
  have htr := awayThree_isPretransitive
  have hinf : Infinite awayThreeSubgroup := by
    have : Infinite SL(3, ℤ) := infinite_specialLinear
    exact Infinite.of_injective integerElement fun g g' h => by
      rw [← awayThreeEmbedding_integerElement g, h, awayThreeEmbedding_integerElement]
  have hinv : ∀ h : awayThreeSubgroup,
      (uniformOn (Set.univ : Set (SpecialLinearModular 2))).map (h • ·) = uniformOn Set.univ :=
    fun h => uniformOn_map_bijective (MulAction.bijective h)
  have hiInf : ⨅ j, (awayThreeSubgroup ⊔ awayThreeChain j) =
      (⊤ : Subgroup awayThreeGroup).prod ⊥ := by
    simp_rw [sup_awayThreeChain]
    ext x
    simp only [Subgroup.mem_iInf, Subgroup.mem_prod, Subgroup.mem_top, true_and]
    rw [← Subgroup.mem_iInf, iInf_zpowers_two_pow]
  refine ⟨hc, awayThreeSubgroup_index, fun j => ?_, hiInf, awayThree_top_prod_bot_ne,
    hexp, htr, ergodicSMul_uniformOn_of_transitive, ?_, ?_⟩
  · rw [sup_awayThreeChain, Subgroup.index_prod, Subgroup.index_top, one_mul,
      index_zpowers_ofAdd]
    simp
  · exact (partitionEntropy_finite_action _ _ _ hc hinf _ _ hinv).2 htr
      ⟨0, awayThree_trivial_action⟩
  · refine (coinduced_entropy_obstruction _ _ _ hc hexp).1 ?_ _ _ (SpecialLinearModular 2) id
      (fun _ => Measurable.of_discrete) hinv (fun _ => MeasurableSet.of_discrete) (fun _ _ => rfl)
      ⟨0, awayThree_trivial_action⟩ fun x => ?_
    · rw [hiInf]
      exact awayThree_top_prod_bot_ne
    · rw [Set.preimage_id, uniformOn_singleton_univ]
      intro h1
      have hcard : 2 ≤ Fintype.card (SpecialLinearModular 2) := by
        refine Fintype.one_lt_card_iff.2 ⟨(1 : SL(3, ZMod 2)), elementarySL 0 1 1, fun h => ?_⟩
        have := congrArg (fun g : SL(3, ZMod 2) => g.1 0 1) h
        simp [elementarySL, Matrix.transvection] at this
      have : (Fintype.card (SpecialLinearModular 2) : ENNReal) = 1 := by
        rw [← _root_.inv_inj, h1, inv_one]
      have h2 : (2 : ENNReal) ≤ Fintype.card (SpecialLinearModular 2) := by exact_mod_cast hcard
      rw [this] at h2
      norm_num at h2

end B0195
