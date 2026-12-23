module

public import B0080.Rank.Regular
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0080

open MonoidAlgebra Module

noncomputable section

variable {k G Q I J : Type*} [Field k] [Group G] [Group Q] [Fintype Q] [DecidableEq Q]

omit [Group G] in
theorem mapDomain_finsetSum {H ι : Type*} (f : G → H) (s : Finset ι)
    (a : ι → MonoidAlgebra k G) :
    (∑ i ∈ s, a i).mapDomain f = ∑ i ∈ s, (a i).mapDomain f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapDomain_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mapDomain_add, ih]

omit [Fintype Q] in
theorem permutationImage_ker (f : G →* Q) (hf : Function.Surjective f)
    (A : Matrix I J (MonoidAlgebra k G)) :
    permutationImage A f.ker = (regularMatrix (A.map (MonoidAlgebra.mapDomain f))).submatrix
      (Equiv.prodCongr (Equiv.refl I) (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv)
      (Equiv.prodCongr (Equiv.refl J)
        (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv) := by
  set e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have he : ∀ b : G, e (b : G ⧸ f.ker) = f b := fun b => rfl
  have key : ∀ (g : G) (x y : G ⧸ f.ker), g • y = x ↔ f g = e x * (e y)⁻¹ := by
    intro g x y
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← e.injective.eq_iff, he, he, map_mul,
        eq_mul_inv_iff_mul_eq]
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [permutationImage, regularMatrix, Matrix.of_apply, Matrix.map_apply,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  refine Finsupp.sum_congr fun g _ => ?_
  by_cases h : g • y = x
  · simp [h, (key g x y).mp h]
  · have h' : ¬f g = e x * (e y)⁻¹ := fun h' => h ((key g x y).mpr h')
    simp [h, h']

theorem normalizedRank_ker [Fintype J] (f : G →* Q) (hf : Function.Surjective f)
    (A : Matrix I J (MonoidAlgebra k G)) :
    normalizedRank A f.ker =
      (regularMatrix (A.map (MonoidAlgebra.mapDomain f))).rank / Fintype.card Q := by
  have hidx : f.ker.index = Fintype.card Q := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
      Nat.card_eq_fintype_card]
  let := Fintype.ofEquiv Q (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.symm
  rw [normalizedRank, hidx, permutationImage_ker f hf]
  congr 2
  rw [← Matrix.rank_submatrix (regularMatrix (A.map (MonoidAlgebra.mapDomain f)))
    (Equiv.prodCongr (Equiv.refl I) (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv)
    (Equiv.prodCongr (Equiv.refl J) (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv),
    Matrix.rank_eq_finrank_span_cols]
  rfl

theorem cayleyAdjacency_eq (N : Subgroup G) (S : Finset G) :
    cayleyAdjacency k N S = (permutationImage
      (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) N).submatrix
      (Equiv.punitProd (G ⧸ N)).symm (Equiv.punitProd (G ⧸ N)).symm := by
  classical
  ext x y
  simp only [cayleyAdjacency, permutationImage, Matrix.of_apply, Matrix.submatrix_apply,
    Equiv.punitProd_symm_apply, coeff_sum, coeff_single]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by simp [ite_add_zero])]
  simp only [Finsupp.sum_single_index, ite_self]
  rw [Finset.sum_boole]

theorem normalizedAdjacencyRank_ker (f : G →* Q) (hf : Function.Surjective f) (S : Finset G) :
    normalizedAdjacencyRank k f.ker S =
      (regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) =>
        ∑ s ∈ S, MonoidAlgebra.single (f s) (1 : k))).rank / Fintype.card Q := by
  let := Fintype.ofEquiv Q (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.symm
  have h : normalizedAdjacencyRank k f.ker S = normalizedRank
      (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) f.ker := by
    rw [normalizedAdjacencyRank, normalizedRank, cayleyAdjacency_eq]
    congr 2
    have e := Matrix.rank_submatrix (permutationImage
      (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)) f.ker)
      (Equiv.punitProd (G ⧸ f.ker)).symm (Equiv.punitProd (G ⧸ f.ker)).symm
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at e
    exact e
  have hm : (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single s (1 : k)).map
      (MonoidAlgebra.mapDomain f) =
      Matrix.of fun (_ : Unit) (_ : Unit) => ∑ s ∈ S, MonoidAlgebra.single (f s) (1 : k) := by
    ext
    simp [mapDomain_finsetSum, mapDomain_single]
  rw [h, normalizedRank_ker f hf, hm]

end

end B0080
