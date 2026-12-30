module

public import B0191.Thompson.NormalClosure
public import B0062.Elementary.PropT
public import B0062.Elementary.FG
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

namespace B0191

open Statements GroupApproximation
open B0062.Statements (EL HasPropertyT)

open scoped commutatorElement

noncomputable section

def unitConj {R : Type*} [Ring R] (u : Rˣ) : R →+* R where
  toFun r := u * r * ↑u⁻¹
  map_one' := by simp
  map_mul' r s := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' r s := by simp only [mul_add, add_mul]

theorem unitConj_apply {R : Type*} [Ring R] (u : Rˣ) (r : R) : unitConj u r = u * r * ↑u⁻¹ :=
  rfl

theorem conj_mem_thompsonHalf {σ u : Equiv.Perm (ℕ → Bool)} (hσ : σ ∈ thompsonV)
    (h0 : ∀ y, σ (prefixAppend [false] y) 0 = false) (hu : u ∈ thompsonHalf) :
    σ * u * σ⁻¹ ∈ thompsonHalf := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hσ
    (Subgroup.mem_inf.1 hu).1) (Subgroup.inv_mem _ hσ), ?_⟩
  rw [mem_fixingSubgroup_iff]
  intro x hx
  have hx' : x 0 = true := hx
  have hσx : σ⁻¹ x 0 = true := by
    by_contra hne
    have hf : σ⁻¹ x 0 = false := by simpa using hne
    obtain ⟨y, hy⟩ := (inCylinder_single_iff false _).2 hf
    have := h0 y
    rw [← hy, perm_apply_inv_self, hx'] at this
    exact absurd this (by decide)
  show σ (u (σ⁻¹ x)) = x
  rw [fixes_of_mem_half hu _ hσx, perm_apply_inv_self]

theorem prefixEmbedding_true_commute {g u : Equiv.Perm (ℕ → Bool)} (hu : u ∈ thompsonHalf) :
    prefixEmbedding [true] g * u = u * prefixEmbedding [true] g := by
  have hfix := fixes_of_mem_half hu
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  cases hx : x 0
  · obtain ⟨y, rfl⟩ := (inCylinder_single_iff false x).2 hx
    have h1 : ¬ InCylinder [true] (u (prefixAppend [false] y)) := by
      rw [inCylinder_single_iff, apply_zero_eq_false hfix]
      decide
    have h2 : ¬ InCylinder [true] (prefixAppend [false] y) := by
      rw [inCylinder_single_iff, prefixAppend_zero]
      decide
    rw [prefixEmbedding_of_not g h1, prefixEmbedding_of_not g h2]
  · obtain ⟨y, rfl⟩ := (inCylinder_single_iff true x).2 hx
    rw [hfix _ hx, prefixEmbedding_prefixAppend, hfix _ (prefixAppend_zero true [] _)]

theorem prefixEmbedding_true_ne_false :
    prefixEmbedding [true] halfSwap ≠ prefixEmbedding [false] halfSwap := by
  intro h
  have h1 := congrArg (fun σ => σ (prefixAppend [false] (prefixAppend [false] fun _ => false))) h
  have hn : ¬ InCylinder [true] (prefixAppend [false] (prefixAppend [false] fun _ => false)) := by
    rw [inCylinder_single_iff, prefixAppend_zero]
    decide
  rw [prefixEmbedding_of_not _ hn, prefixEmbedding_prefixAppend,
    replacesPrefix_halfSwap_false] at h1
  have h2 := congrFun (prefixAppend_injective _ h1) 0
  rw [prefixAppend_zero, prefixAppend_zero] at h2
  exact absurd h2 (by decide)

section

variable (K : Type) [CommRing K]

def groupUnit : thompsonV →* (MonoidAlgebra K thompsonV)ˣ :=
  (MonoidAlgebra.of K thompsonV).toHomUnits

theorem groupUnit_val (v : thompsonV) :
    (groupUnit K v : MonoidAlgebra K thompsonV) = MonoidAlgebra.of K thompsonV v :=
  rfl

theorem groupUnit_inv_val (v : thompsonV) :
    (↑(groupUnit K v)⁻¹ : MonoidAlgebra K thompsonV) = MonoidAlgebra.of K thompsonV v⁻¹ := by
  rw [← map_inv]
  rfl

def scalarMatrix : thompsonV →* GL (Fin 3) (MonoidAlgebra K thompsonV) where
  toFun v := B0062.diagUnit fun _ => groupUnit K v
  map_one' := by
    simp only [map_one]
    exact B0062.diagUnit_one
  map_mul' v w := by
    simp only [map_mul]
    exact (B0062.diagUnit_mul _ _).symm

theorem elementaryUnit_mem_EL (i j : Fin 3) (h : i ≠ j) (r : MonoidAlgebra K thompsonV) :
    elementaryUnit i j h r ∈ EL 3 (MonoidAlgebra K thompsonV) := by
  rw [B0062.EL_eq_elementaryGroup]
  exact elementaryUnit_mem i j h r

theorem scalarMatrix_mem (v : thompsonV) :
    scalarMatrix K v ∈ EL 3 (MonoidAlgebra K thompsonV) := by
  have hQ : thompsonV ≤
      ((EL 3 (MonoidAlgebra K thompsonV)).comap (scalarMatrix K)).map thompsonV.subtype := by
    refine thompsonV_eq_closure_cylinderSwaps.le.trans ((Subgroup.closure_le _).2 ?_)
    rintro σ ⟨a, b, hab, rfl⟩
    obtain ⟨x, hx, k, hk, he⟩ := exists_commutator_eq_cylinderSwap hab
    refine ⟨⁅(⟨x, hx⟩ : thompsonV), ⟨k, hk⟩⁆, ?_, by rw [he]; rfl⟩
    change B0062.diagUnit (fun _ => groupUnit K ⁅(⟨x, hx⟩ : thompsonV), ⟨k, hk⟩⁆) ∈
      EL 3 (MonoidAlgebra K thompsonV)
    rw [map_commutatorElement, B0062.EL_eq_elementaryGroup]
    exact B0062.scalar_commutator_mem _ _
  obtain ⟨w, hw, hwv⟩ := hQ v.2
  rw [show w = v from Subtype.ext hwv] at hw
  exact hw

def scalarElement : thompsonV →* EL 3 (MonoidAlgebra K thompsonV) :=
  (scalarMatrix K).codRestrict _ (scalarMatrix_mem K)

theorem scalarElement_coe (v : thompsonV) :
    ((scalarElement K v : EL 3 (MonoidAlgebra K thompsonV)) :
      GL (Fin 3) (MonoidAlgebra K thompsonV)) = B0062.diagUnit fun _ => groupUnit K v :=
  rfl

instance countable_EL [Countable K] : Countable (EL 3 (MonoidAlgebra K thompsonV)) := by
  have : Countable (Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → MonoidAlgebra K thompsonV))
  have : Countable (GL (Fin 3) (MonoidAlgebra K thompsonV)) := Units.val_injective.countable
  infer_instance

theorem hasPropertyT_EL (hR : IsFinitelyGeneratedRing (MonoidAlgebra K thompsonV)) :
    HasPropertyT (EL 3 (MonoidAlgebra K thompsonV)) := by
  rw [B0062.EL_eq_elementaryGroup]
  exact B0062.hasPropertyT_elementaryGroup hR (by norm_num) (MonoidHom.id _)
    Function.surjective_id

def halfElementaryMap :
    elementaryGroup (Fin 3) (MonoidAlgebra K thompsonHalf) →* EL 3 (MonoidAlgebra K thompsonV) :=
  (MulEquiv.subgroupCongr (B0062.EL_eq_elementaryGroup 3 (MonoidAlgebra K thompsonV)).symm
    ).toMonoidHom.comp (elementaryGroupMap (MonoidAlgebra.mapDomainRingHom K halfInclusion))

theorem halfElementaryMap_coe (g : elementaryGroup (Fin 3) (MonoidAlgebra K thompsonHalf)) :
    ((halfElementaryMap K g : EL 3 (MonoidAlgebra K thompsonV)) :
      GL (Fin 3) (MonoidAlgebra K thompsonV)) =
      elementaryMatrixUnitMap (MonoidAlgebra.mapDomainRingHom K halfInclusion)
        (g : (Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonHalf))ˣ) :=
  rfl

theorem mem_half_of_eq {g : EL 3 (MonoidAlgebra K thompsonV)} (i j : Fin 3) (h : i ≠ j)
    (a : MonoidAlgebra K thompsonHalf)
    (hg : ((g : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) =
      1 + Matrix.single i j (MonoidAlgebra.mapDomainRingHom K halfInclusion a)) :
    g ∈ halfElementarySubgroup K :=
  Subgroup.subset_closure ⟨i, j, _, h, ⟨a, rfl⟩, hg⟩

theorem range_eq_closure_image {G M : Type*} [Group G] [Group M] (S : Set G)
    (φ : Subgroup.closure S →* M) :
    φ.range = Subgroup.closure (φ '' ((↑) ⁻¹' S)) := by
  rw [MonoidHom.range_eq_map, ← Subgroup.closure_closure_coe_preimage, MonoidHom.map_closure]

theorem halfElementaryMap_range :
    (halfElementaryMap K).range = halfElementarySubgroup K := by
  have h := range_eq_closure_image _ (halfElementaryMap K : Subgroup.closure
    {z | ∃ (i j : Fin 3) (h : i ≠ j) (a : MonoidAlgebra K thompsonHalf),
      elementaryUnit i j h a = z} →* EL 3 (MonoidAlgebra K thompsonV))
  refine h.trans ?_
  rw [halfElementarySubgroup]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, ⟨i, j, hij, a, hxa⟩, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨i, j, _, hij, ⟨a, rfl⟩, ?_⟩
    change ((elementaryMatrixUnitMap (MonoidAlgebra.mapDomainRingHom K halfInclusion)
      (x : (Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonHalf))ˣ) :
        GL (Fin 3) (MonoidAlgebra K thompsonV)) :
          Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) = _
    rw [← hxa, elementaryMatrixUnitMap_elementaryUnit]
    rfl
  · rw [Subgroup.closure_le]
    rintro g ⟨i, j, r, hij, ⟨a, rfl⟩, hg⟩
    refine Subgroup.subset_closure ⟨⟨elementaryUnit i j hij a, elementaryUnit_mem _ _ _ _⟩,
      ⟨i, j, hij, a, rfl⟩, Subtype.ext (Units.ext ?_)⟩
    rw [hg]
    show ((elementaryMatrixUnitMap (MonoidAlgebra.mapDomainRingHom K halfInclusion)
      (elementaryUnit i j hij a) : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
        Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) = _
    rw [elementaryMatrixUnitMap_elementaryUnit]
    rfl

theorem hasPropertyT_half (hR : IsFinitelyGeneratedRing (MonoidAlgebra K thompsonHalf)) :
    HasPropertyT (halfElementarySubgroup K) := by
  have hrange := halfElementaryMap_range K
  refine B0062.hasPropertyT_elementaryGroup hR (by norm_num)
    ((halfElementaryMap K).codRestrict _ fun x => by
      rw [← hrange]
      exact ⟨x, rfl⟩) ?_
  rintro ⟨y, hy⟩
  rw [← hrange] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl⟩

theorem conj_halfRingHom (v : thompsonV) (c : thompsonHalf →* thompsonHalf)
    (hc : ∀ m, v * halfInclusion m * v⁻¹ = halfInclusion (c m))
    (s : MonoidAlgebra K thompsonHalf) :
    MonoidAlgebra.of K thompsonV v * MonoidAlgebra.mapDomainRingHom K halfInclusion s *
      MonoidAlgebra.of K thompsonV v⁻¹ =
      MonoidAlgebra.mapDomainRingHom K halfInclusion (MonoidAlgebra.mapDomainRingHom K c s) := by
  have h : (unitConj (groupUnit K v)).comp (MonoidAlgebra.mapDomainRingHom K halfInclusion) =
      (MonoidAlgebra.mapDomainRingHom K halfInclusion).comp
        (MonoidAlgebra.mapDomainRingHom K c) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, unitConj_apply, groupUnit_val, groupUnit_inv_val,
        MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, map_one, mul_one, one_mul,
        mul_inv_cancel]
    · intro m
      simp only [RingHom.comp_apply, unitConj_apply, groupUnit_val, groupUnit_inv_val,
        MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
      rw [hc m]
  have := RingHom.congr_fun h s
  simpa only [RingHom.comp_apply, unitConj_apply, groupUnit_val, groupUnit_inv_val] using this

theorem conj_elementary (v : thompsonV) {g : EL 3 (MonoidAlgebra K thompsonV)} (i j : Fin 3)
    (h : i ≠ j) (r : MonoidAlgebra K thompsonV)
    (hg : ((g : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) =
      1 + Matrix.single i j r) :
    (((scalarElement K v * g * (scalarElement K v)⁻¹ : EL 3 (MonoidAlgebra K thompsonV)) :
      GL (Fin 3) (MonoidAlgebra K thompsonV)) :
        Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) =
      1 + Matrix.single i j (MonoidAlgebra.of K thompsonV v * r *
        MonoidAlgebra.of K thompsonV v⁻¹) := by
  have hg' : (g : GL (Fin 3) (MonoidAlgebra K thompsonV)) = elementaryUnit i j h r :=
    Units.ext hg
  show ((B0062.diagUnit (fun _ => groupUnit K v) * (g : GL (Fin 3) (MonoidAlgebra K thompsonV)) *
    (B0062.diagUnit (fun _ => groupUnit K v))⁻¹ : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) = _
  rw [hg', B0062.diagUnit_conj_elementaryUnit]
  show 1 + Matrix.single i j ((groupUnit K v : MonoidAlgebra K thompsonV) * r *
    (↑(groupUnit K v)⁻¹ : MonoidAlgebra K thompsonV)) = _
  rw [groupUnit_val, groupUnit_inv_val]

end

end

end B0191
