module

public import B0194.Rank.Schur
public import B0194.Rank.RankDenominator
public import B0194.Rank.SoficModels
public import B0194.Rank.HughesFreeScalarExtension

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G C : Type*} [Group G] [Group C] {d : ℕ}

def leftPermutation (e : Fin d ≃ C) : C →* Equiv.Perm (Fin d) where
  toFun x := (e.trans (Equiv.mulLeft x)).trans e.symm
  map_one' := by ext i; simp
  map_mul' x y := by ext i; simp

theorem leftPermutation_entry (e : Fin d ≃ C) (x : C) (i j : Fin d) :
    Matrix.permMatrixHom (R := ℂ) (leftPermutation e x) i j =
      if x * e j = e i then 1 else 0 := by
  rw [Matrix.permMatrixHom_apply, ← Matrix.transpose_permMatrix, Matrix.transpose_apply]
  have h : leftPermutation e x j = i ↔ x * e j = e i := by
    change e.symm (x * e j) = i ↔ _
    exact e.symm_apply_eq
  simp [PEquiv.toMatrix_apply, h]

theorem cyclicInvariant_vnRank (H : Subgroup G) (χ : H →* Multiplicative ℤ) :
    CyclicInvariant (vnRankSylvester G) χ := by
  intro B _ _ b T m n A l s e f
  let d := Fintype.card B
  let u := (Fintype.equivFin B).symm
  let ρ := (leftPermutation u).comp (b.comp χ)
  let π := (Matrix.permMatrixHom (R := ℂ) |>.comp ρ).toHomUnits
  have hp : ∀ g, (π g).val ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun g => permMatrix_unitary (ρ g)
  let L := e.trans (Equiv.prodCongr (Equiv.refl _) u.symm)
  let R := f.trans (Equiv.prodCongr (Equiv.refl _) u.symm)
  have he : cyclicExpansion χ b T A e f =
      ((twistOf π (groupMatrix A T)).submatrix L R).map (mapDomain H.subtype) := by
    refine Matrix.ext fun i j => ?_
    change _ = mapDomainRingHom ℂ H.subtype (twistEntry π
      (∑ g ∈ T, single g (A g (e i).1 (f j).1)) (u.symm (e i).2) (u.symm (f j).2))
    simp only [cyclicExpansion, twistEntry_sum, twistEntry_single, map_sum,
      mapDomainRingHom_apply, mapDomain_single]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hπ (a c : Fin d) : (π g).val a c = if b (χ g) * u c = u a then 1 else 0 :=
      leftPermutation_entry u (b (χ g)) a c
    rw [hπ, u.apply_symm_apply, u.apply_symm_apply]
    split <;> simp
  change vnRank (cyclicExpansion χ b T A e f) = (Fintype.card B : ℝ) * vnRank (subgroupSum T A)
  rw [he, subgroupSum_eq, vnRank_map_injective _ H.subtype_injective,
    vnRank_map_injective _ H.subtype_injective, vnRank_submatrix_equiv,
    vnRank_twistOf_of_unitary π hp]

theorem cyclicInvariant_tau (k : Subfield ℂ) (H : Subgroup G) (χ : H →* Multiplicative ℤ) :
    CyclicInvariant (tauSylvester k G) χ :=
  (cyclicInvariant_vnRank H χ).mapRingHom k.subtype

end B0194
