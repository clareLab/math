module

public import B0080.Rank.Basic
public import Lueck.Nullity.Scalars
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace B0080

open Lueck

variable {k F G I J : Type*} [Field k] [Group F] [Group G]

section

variable (ι : F →* G) (N : Subgroup G) [N.Normal]

noncomputable def quotientMap : F ⧸ N.comap ι →* G ⧸ N :=
  QuotientGroup.map (N.comap ι) N ι le_rfl

theorem quotientMap_mk (γ : F) : quotientMap ι N γ = ((ι γ : G) : G ⧸ N) := rfl

theorem quotientMap_injective : Function.Injective (quotientMap ι N) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  induction x using QuotientGroup.induction_on with
  | H γ =>
    rw [quotientMap_mk, QuotientGroup.eq_one_iff] at hx
    exact (QuotientGroup.eq_one_iff γ).2 hx

theorem coset_mul_eq (q x : G ⧸ N) (hx : x ∈ (quotientMap ι N).range) :
    ((q * x : G ⧸ N) : (G ⧸ N) ⧸ (quotientMap ι N).range) = q :=
  (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hx)).symm

theorem out_inv_mul_mem (q : G ⧸ N) :
    (((q : (G ⧸ N) ⧸ (quotientMap ι N).range)).out)⁻¹ * q ∈ (quotientMap ι N).range :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' (q : (G ⧸ N) ⧸ (quotientMap ι N).range))

noncomputable def cosetCoordinate (q : G ⧸ N) : F ⧸ N.comap ι :=
  (MonoidHom.ofInjective (quotientMap_injective ι N)).symm ⟨_, out_inv_mul_mem ι N q⟩

theorem quotientMap_cosetCoordinate (q : G ⧸ N) :
    quotientMap ι N (cosetCoordinate ι N q) =
      (((q : (G ⧸ N) ⧸ (quotientMap ι N).range)).out)⁻¹ * q := by
  have h := MonoidHom.ofInjective_apply (quotientMap_injective ι N)
    (x := cosetCoordinate ι N q)
  rw [cosetCoordinate, MulEquiv.apply_symm_apply] at h
  exact h.symm

theorem cosetCoordinate_mul (q : G ⧸ N) (γ : F) :
    cosetCoordinate ι N (q * ((ι γ : G) : G ⧸ N)) =
      cosetCoordinate ι N q * (γ : F ⧸ N.comap ι) := by
  apply quotientMap_injective ι N
  rw [quotientMap_cosetCoordinate, coset_mul_eq ι N q ((ι γ : G) : G ⧸ N) ⟨γ, rfl⟩, map_mul,
    quotientMap_cosetCoordinate, quotientMap_mk, mul_assoc]

theorem cosetCoordinate_out_mul (r : (G ⧸ N) ⧸ (quotientMap ι N).range) (y : F ⧸ N.comap ι) :
    cosetCoordinate ι N (r.out * quotientMap ι N y) = y := by
  apply quotientMap_injective ι N
  rw [quotientMap_cosetCoordinate, coset_mul_eq ι N _ _ ⟨y, rfl⟩, QuotientGroup.out_eq',
    inv_mul_cancel_left]

variable [Fintype J]

noncomputable def kernelEquiv (A : Matrix I J (MonoidAlgebra k F)) :
    kernel (A.map fun x => x.mapDomain ι) N ≃ₗ[k]
      ((G ⧸ N) ⧸ (quotientMap ι N).range → kernel A (N.comap ι)) where
  toFun f r := ⟨fun j y => f.1 j (r.out * quotientMap ι N y), mem_kernel.2 fun i y => by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (mem_kernel.1 f.2 i (r.out * quotientMap ι N y))
    rw [Matrix.map_apply, pair_mapDomain]
    congr 1
    funext γ
    simp only [Function.comp_apply, map_mul, quotientMap_mk, mul_assoc]⟩
  invFun Φ := ⟨fun j q => (Φ (q : (G ⧸ N) ⧸ (quotientMap ι N).range)).1 j (cosetCoordinate ι N q),
    mem_kernel.2 fun i q => by
      refine (Finset.sum_congr rfl fun j _ => ?_).trans
        (mem_kernel.1 (Φ (q : (G ⧸ N) ⧸ (quotientMap ι N).range)).2 i (cosetCoordinate ι N q))
      rw [Matrix.map_apply, pair_mapDomain]
      congr 1
      funext γ
      simp only [Function.comp_apply]
      rw [coset_mul_eq ι N q ((ι γ : G) : G ⧸ N) ⟨γ, rfl⟩, cosetCoordinate_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext j q
    change f.1 j (_ * quotientMap ι N (cosetCoordinate ι N q)) = f.1 j q
    rw [quotientMap_cosetCoordinate, mul_inv_cancel_left]
  right_inv Φ := funext fun r => Subtype.ext <| funext fun j => funext fun y => by
    change (Φ ((r.out * quotientMap ι N y : G ⧸ N) : (G ⧸ N) ⧸ (quotientMap ι N).range)).1 j
      (cosetCoordinate ι N (r.out * quotientMap ι N y)) = (Φ r).1 j y
    rw [cosetCoordinate_out_mul, coset_mul_eq ι N _ _ ⟨y, rfl⟩, QuotientGroup.out_eq']

theorem nullity_map [N.FiniteIndex] (A : Matrix I J (MonoidAlgebra k F)) :
    nullity (A.map fun x => x.mapDomain ι) N =
      Nat.card ((G ⧸ N) ⧸ (quotientMap ι N).range) * nullity A (N.comap ι) := by
  classical
  let := Fintype.ofFinite ((G ⧸ N) ⧸ (quotientMap ι N).range)
  rw [nullity, (kernelEquiv ι N A).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rfl

theorem index_eq_card_mul_index [N.FiniteIndex] :
    N.index = Nat.card ((G ⧸ N) ⧸ (quotientMap ι N).range) * (N.comap ι).index := by
  rw [Subgroup.index, Subgroup.card_eq_card_quotient_mul_card_subgroup (quotientMap ι N).range,
    ← Nat.card_congr (MonoidHom.ofInjective (quotientMap_injective ι N)).toEquiv]
  rfl

theorem normalizedNullity_map [N.FiniteIndex] (A : Matrix I J (MonoidAlgebra k F)) :
    normalizedNullity (A.map fun x => x.mapDomain ι) N = normalizedNullity A (N.comap ι) := by
  have hc : (0 : ℝ) < Nat.card ((G ⧸ N) ⧸ (quotientMap ι N).range) := by
    have := Fintype.ofFinite ((G ⧸ N) ⧸ (quotientMap ι N).range)
    exact_mod_cast Nat.card_pos
  rw [normalizedNullity, normalizedNullity, nullity_map, index_eq_card_mul_index ι N,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hc.ne']

theorem normalizedRank_map [Fintype I] [N.FiniteIndex] (A : Matrix I J (MonoidAlgebra k F)) :
    normalizedRank (A.map fun x => x.mapDomain ι) N = normalizedRank A (N.comap ι) := by
  rw [normalizedRank_eq_sub, normalizedRank_eq_sub, normalizedNullity_map]

end

end B0080
