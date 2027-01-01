module

public import B0194.Rank.CyclicRestriction
public import B0194.Rank.AmplifiedMatrix

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} {K : Subgroup H}
  (ψ : H →* Multiplicative ℤ) {C : Type} [Group C] [Fintype C]
  (b : Multiplicative ℤ →* C)

def exchangeEquiv {D : Type} {m l : ℕ} (C : Type) [Fintype C] (e : Fin l ≃ Fin m × D) :
    Fin (Fintype.card (Fin l × C)) ≃ Fin (Fintype.card (Fin m × C)) × D :=
  (Fintype.equivFin _).symm.trans ((exchangeFactors e).trans
    (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)))

omit [Group C] in
theorem exchangeEquiv_apply {D : Type} {m l : ℕ} (e : Fin l ≃ Fin m × D)
    (i : Fin (Fintype.card (Fin l × C))) :
    exchangeEquiv C e i =
      let a := (Fintype.equivFin (Fin l × C)).symm i
      (Fintype.equivFin _ ((e a.1).1, a.2), (e a.1).2) := rfl

theorem CyclicInvariant.cyclicHom
    {χ : K.map H.subtype →* Multiplicative ℤ} (hc : CyclicInvariant (p.comap φ) χ) :
    CyclicInvariant ((p.amplification C).comap (cyclicHom φ ψ b))
      (χ.comp (subgroupEquivMap K).toMonoidHom) := by
  intro D _ _ t T m n A l s e f
  let u := subgroupEquivMap K
  have hu (z : K) : u.toEquiv z = u z := rfl
  let L (a : ℕ) := (Fintype.equivFin (Fin a × C)).symm
  let B := fun g : K.map H.subtype =>
    Matrix.of fun i : Fin (Fintype.card (Fin m × C)) =>
      fun j : Fin (Fintype.card (Fin n × C)) =>
        if b (ψ (u.symm g).val) * (L n j).2 = (L m i).2 then
          A (u.symm g) (L m i).1 (L n j).1 else 0
  let S := T.map u.toEquiv.toEmbedding
  let ρ := B0194.cyclicHom φ ψ b
  have ha : (flatten ((subgroupSum T A).map ρ)).submatrix (L m) (L n) =
      (subgroupSum S B).map φ := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, flatten, Matrix.map_apply, subgroupSum, ρ,
      map_sum, Matrix.sum_apply, cyclicHom_single, S, Finset.sum_map, Equiv.toEmbedding_apply,
      hu, B, Matrix.of_apply, MulEquiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    split
    · rfl
    · simp
  have he : (flatten ((cyclicExpansion (χ.comp u.toMonoidHom) t T A e f).map ρ)).submatrix
      (L l) (L s) =
      (cyclicExpansion χ t S B (exchangeEquiv C e) (exchangeEquiv C f)).map φ := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, flatten, Matrix.map_apply, cyclicExpansion,
      map_sum, Matrix.sum_apply, S, Finset.sum_map, Equiv.toEmbedding_apply,
      hu, B, Matrix.of_apply, MulEquiv.symm_apply_apply, exchangeEquiv_apply, L,
      Equiv.symm_apply_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    refine Finset.sum_congr rfl fun g _ => ?_
    let d := t (χ (u g)) * (f (L s j).1).2 = (e (L l i).1).2
    let a := A g (e (L l i).1).1 (f (L s j).1).1
    change ρ (if d then single g.val a else 0) (L l i).2 (L s j).2 =
      φ (if d then single g.val.val
        (if b (ψ g.val) * (L s j).2 = (L l i).2 then a else 0) else 0)
    by_cases hd : d
    · rw [ite_eq_left hd, ite_eq_left hd]
      rw [show ρ = B0194.cyclicHom φ ψ b from rfl, cyclicHom_single]
      by_cases hc' : b (ψ g.val) * (L s j).2 = (L l i).2
      · rw [ite_eq_left hc', ite_eq_left hc']
      · rw [ite_eq_right hc', ite_eq_right hc']; simp
    · rw [ite_eq_right hd, ite_eq_right hd]; simp
  have hh := hc D t S _ _ B _ _ (exchangeEquiv C e) (exchangeEquiv C f)
  rw [comap_rank, comap_rank, ← ha, ← he] at hh
  change p.rank ((flatten ((cyclicExpansion (χ.comp u.toMonoidHom) t T A e f).map ρ)).submatrix
      (L l) (L s)) / Fintype.card C =
    Fintype.card D * (p.rank ((flatten ((subgroupSum T A).map ρ)).submatrix
      (L m) (L n)) / Fintype.card C)
  rw [hh, mul_div_assoc]

end B0194
