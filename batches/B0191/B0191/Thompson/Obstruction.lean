module

public import B0191.Thompson.Infranormal
public import B0191.Statements.Estimates
public import B0062.Linear.Main
public import B0190.Groups.Subgroups

@[expose] public section

namespace B0191

open Statements GroupApproximation
open B0062.Statements (EL HasPropertyT IsLinearSofic IsSofic)

universe v

noncomputable section

section

variable (K : Type) [CommRing K]

theorem centralizer_not_normal [Nontrivial K] :
    ¬ (Subgroup.centralizer
      (halfElementarySubgroup K : Set (EL 3 (MonoidAlgebra K thompsonV)))).Normal := by
  intro hnorm
  set X : thompsonV := ⟨halfSwap, cylinderSwap_mem _ _⟩
  set a : thompsonV :=
    ⟨prefixEmbedding [true] halfSwap, prefixEmbedding_mem _ (cylinderSwap_mem _ _)⟩
  have hfs : ∀ s : MonoidAlgebra K thompsonHalf,
      MonoidAlgebra.of K thompsonV a * MonoidAlgebra.mapDomainRingHom K halfInclusion s *
        MonoidAlgebra.of K thompsonV a⁻¹ = MonoidAlgebra.mapDomainRingHom K halfInclusion s := by
    intro s
    rw [conj_halfRingHom K a (MonoidHom.id _) (fun m => ?_) s,
      MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
    apply Subtype.ext
    show prefixEmbedding [true] halfSwap * (m : Equiv.Perm (ℕ → Bool)) *
      (prefixEmbedding [true] halfSwap)⁻¹ = m
    rw [prefixEmbedding_true_commute m.2, mul_inv_cancel_right]
  have hle : halfElementarySubgroup K ≤ Subgroup.centralizer {scalarElement K a} := by
    rw [halfElementarySubgroup, Subgroup.closure_le]
    rintro g ⟨i, j, r, hij, ⟨s, rfl⟩, hg⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have hconj : scalarElement K a * g * (scalarElement K a)⁻¹ = g := by
      apply Subtype.ext
      apply Units.ext
      rw [conj_elementary K a i j hij _ hg, hfs, hg]
    exact mul_inv_eq_iff_eq_mul.1 hconj
  have hA : scalarElement K a ∈ Subgroup.centralizer (halfElementarySubgroup K : Set _) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    exact (Subgroup.mem_centralizer_iff.1 (hle hh) _ (Set.mem_singleton _)).symm
  have hB := hnorm.conj_mem _ hA (scalarElement K X)
  rw [← map_inv, ← map_mul, ← map_mul] at hB
  set w : thompsonV := X * a * X⁻¹
  set s : thompsonHalf := ⟨prefixEmbedding [false] (prefixEmbedding [false] halfSwap),
    prefixEmbedding_false_mem_half (prefixEmbedding_mem _ (cylinderSwap_mem _ _))⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  set E : EL 3 (MonoidAlgebra K thompsonV) :=
    ⟨elementaryUnit 0 1 h01 (MonoidAlgebra.of K thompsonV (halfInclusion s)),
      elementaryUnit_mem_EL K 0 1 h01 _⟩
  have hE : E ∈ halfElementarySubgroup K :=
    mem_half_of_eq K 0 1 h01 (MonoidAlgebra.of K thompsonHalf s) (by rw [halfInclusion_of]; rfl)
  have hcomm := Subgroup.mem_centralizer_iff.1 hB E hE
  have hconj : scalarElement K w * E * (scalarElement K w)⁻¹ = E := by
    rw [← hcomm, mul_inv_cancel_right]
  have hmat := congrArg (fun g : EL 3 (MonoidAlgebra K thompsonV) =>
    ((g : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
      Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) 0 1) hconj
  rw [conj_elementary K w 0 1 h01 (MonoidAlgebra.of K thompsonV (halfInclusion s)) (g := E)
    rfl] at hmat
  have hval : MonoidAlgebra.of K thompsonV w * MonoidAlgebra.of K thompsonV (halfInclusion s) *
      MonoidAlgebra.of K thompsonV w⁻¹ = MonoidAlgebra.of K thompsonV (halfInclusion s) := by
    have h2 : ((E : GL (Fin 3) (MonoidAlgebra K thompsonV)) :
        Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) 0 1 =
        MonoidAlgebra.of K thompsonV (halfInclusion s) := by
      show (1 + Matrix.single 0 1 _ : Matrix (Fin 3) (Fin 3) (MonoidAlgebra K thompsonV)) 0 1 = _
      simp
    rw [h2] at hmat
    simpa [Matrix.single_apply] using hmat
  rw [← map_mul, ← map_mul] at hval
  have hperm := congrArg Subtype.val (MonoidAlgebra.of_injective hval)
  have hw : (w : Equiv.Perm (ℕ → Bool)) = prefixEmbedding [false] halfSwap :=
    conj_prefixEmbedding replacesPrefix_halfSwap_true halfSwap
  change (w : Equiv.Perm (ℕ → Bool)) * prefixEmbedding [false] (prefixEmbedding [false] halfSwap) *
    (w : Equiv.Perm (ℕ → Bool))⁻¹ = prefixEmbedding [false] (prefixEmbedding [false] halfSwap)
    at hperm
  rw [hw, ← map_inv, ← map_mul, ← map_mul] at hperm
  have h3 := prefixEmbedding_injective [false] hperm
  rw [conj_prefixEmbedding replacesPrefix_halfSwap_false halfSwap] at h3
  exact prefixEmbedding_true_ne_false h3

end

def blockOne (R : Type*) [Ring R] :
    Matrix (Fin 3) (Fin 3) R →* Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R where
  toFun A := Matrix.fromBlocks A 0 0 1
  map_one' := Matrix.fromBlocks_one
  map_mul' A B := by
    rw [Matrix.fromBlocks_multiply]
    simp

theorem blockOne_single {R : Type*} [Ring R] (i j : Fin 3) (r : R) :
    blockOne R (1 + Matrix.single i j r) = 1 + Matrix.single (Sum.inl i) (Sum.inl j) r := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockOne, Matrix.single_apply, Matrix.one_apply]

theorem blockOne_injective (R : Type*) [Ring R] : Function.Injective (blockOne R) := by
  intro A B h
  exact (Matrix.fromBlocks_inj.1 h).1

theorem map_blockOne_mem {R : Type*} [Ring R] {g : GL (Fin 3) R} (hg : g ∈ EL 3 R) :
    Units.map (blockOne R) g ∈ elementaryGroup (Fin 3 ⊕ Fin 1) R := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, r, hij, hgr⟩ := hg
    have : Units.map (blockOne R) g =
        elementaryUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) r := by
      apply Units.ext
      rw [Units.coe_map, hgr, blockOne_single]
      rfl
    rw [this]
    exact elementaryUnit_mem _ _ _ _
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    rw [map_inv]
    exact Subgroup.inv_mem _ hx

def blockEmbedding (R : Type*) [Ring R] : EL 3 R →* elementaryGroup (Fin 4) R :=
  (elementaryReindexEquiv (R := R) finSumFinEquiv).toMonoidHom.comp
    (((Units.map (blockOne R)).comp (EL 3 R).subtype).codRestrict _
      fun g => map_blockOne_mem g.2)

theorem blockEmbedding_injective (R : Type*) [Ring R] :
    Function.Injective (blockEmbedding R) := by
  intro g h hgh
  have h1 := (elementaryReindexEquiv (R := R) finSumFinEquiv).injective hgh
  have h2 := congrArg (fun x : elementaryGroup (Fin 3 ⊕ Fin 1) R =>
    ((x : (Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R)ˣ) :
      Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) R)) h1
  exact Subtype.ext (Units.ext (blockOne_injective R h2))

theorem isLinearSofic_EL {K : Type} [CommRing K] {k : Type*} [Field k] (f : K →+* k)
    (hf : Function.Injective f) (hV : IsSofic thompsonV) :
    IsLinearSofic k (EL 3 (MonoidAlgebra K thompsonV)) := by
  classical
  exact B0190.isLinearSofic_of_injective (blockEmbedding _) (blockEmbedding_injective _)
    (B0062.isLinearSofic_elementaryGroup f hf hV)

theorem thompsonObstruction_of (hT : NormalCentralizer) (hV : IsSofic thompsonV) :
    ThompsonObstruction.{v} := by
  have hfg := thompsonV_fg
  have hhalf := thompsonHalf_fg
  have hnot : ∀ (K : Type) [CommRing K] [Nontrivial K] [Countable K],
      IsFinitelyGeneratedRing (MonoidAlgebra K thompsonV) →
      IsFinitelyGeneratedRing (MonoidAlgebra K thompsonHalf) →
      ¬ IsHyperlinear (EL 3 (MonoidAlgebra K thompsonV)) := by
    intro K _ _ _ hR hR' hhyp
    exact centralizer_not_normal K (hT _ _ inferInstance (hasPropertyT_EL K hR)
      (hasPropertyT_half K hR') (isInfranormal_half K) hhyp)
  refine ⟨hV, hfg, ⟨inferInstance, hasPropertyT_EL ℤ (B0062.isFinitelyGeneratedRing_int _ hfg),
    hasPropertyT_half ℤ (B0062.isFinitelyGeneratedRing_int _ hhalf), isInfranormal_half ℤ,
    centralizer_not_normal ℤ, hnot ℤ (B0062.isFinitelyGeneratedRing_int _ hfg)
      (B0062.isFinitelyGeneratedRing_int _ hhalf),
    fun k _ _ => isLinearSofic_EL (Int.castRingHom k) Int.cast_injective hV⟩, ?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, hasPropertyT_EL _ (B0062.isFinitelyGeneratedRing_zmod p _ hfg),
    hasPropertyT_half _ (B0062.isFinitelyGeneratedRing_zmod p _ hhalf),
    isInfranormal_half _, centralizer_not_normal _,
    hnot _ (B0062.isFinitelyGeneratedRing_zmod p _ hfg)
      (B0062.isFinitelyGeneratedRing_zmod p _ hhalf), fun k _ _ => ?_⟩
  exact isLinearSofic_EL (ZMod.castHom (dvd_refl p) k) (ZMod.castHom (dvd_refl p) k).injective hV

end

end B0191
