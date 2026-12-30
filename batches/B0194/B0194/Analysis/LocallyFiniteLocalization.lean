module

public import B0194.Analysis.AffiliatedMatrixRanks
public import B0194.Rank.LocalFiniteness

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct

universe u v w

theorem starRegularClosure_eq {R : Type*} [Ring R] [StarRing R] (T : Subring R)
    (hs : ∀ x ∈ T, star x ∈ T) (hr : ∀ x ∈ T, ∃ y ∈ T, x * y * x = x) :
    starRegularClosure T = T :=
  le_antisymm (sInf_le ⟨le_rfl, hs, hr⟩) (le_sInf fun _ h => h.1)

theorem isMatrixLocalization_id_iff {R : Type u} {U : Type v} [Ring R] [Ring U]
    (f : R →+* U) :
    IsMatrixLocalization.{u,v,u,w} f (RingHom.id _) ↔
      ∀ n (A : Mat R n n), IsUnit (A.map f) → IsUnit A := by
  constructor
  · intro h n A ha
    exact h.1 n A ha
  intro h
  exact ⟨h, fun _ _ g _ => ⟨g, rfl, fun _ he => he⟩⟩

namespace GroupVonNeumannAlgebra

variable {G : Type*} [Group G]

theorem convolution_single (g : G) (c : ℂ) (v : L2 (Fin 1 × G)) :
    (convolution (single g c)).val v =
      c • l2Comp ((Equiv.refl (Fin 1)).prodCongr (Equiv.mulLeft g⁻¹)) v := by
  refine lp.ext (funext fun ⟨i, h⟩ => ?_)
  rw [convolution_apply, lmul_single]
  rfl

theorem star_groupAlgebra_single (g : G) (c : ℂ) :
    star (groupAlgebra G (single g c)) = groupAlgebra G (single g⁻¹ (star c)) := by
  change involution (inclusion (convolution _)) = inclusion (convolution _)
  rw [involution_inclusion]
  refine congrArg inclusion (Subtype.ext (ContinuousLinearMap.ext fun x => ?_))
  change ((convolution (single g c)).val†) x = (convolution (single g⁻¹ (star c))).val x
  apply ext_inner_right ℂ
  intro y
  let e := l2Comp ((Equiv.refl (Fin 1)).prodCongr (Equiv.mulLeft g⁻¹))
  let d := l2Comp ((Equiv.refl (Fin 1)).prodCongr (Equiv.mulLeft g))
  have he : e (d x) = x := by
    refine lp.ext (funext fun p => ?_)
    change (x : Fin 1 × G → ℂ) (p.1, g * (g⁻¹ * p.2)) = _
    rw [mul_inv_cancel_left]
  rw [adjoint_inner_left, convolution_single, convolution_single, inv_inv,
    inner_smul_right, inner_smul_left, show starRingEnd ℂ (star c) = c from star_star c]
  exact congrArg (c * ·) ((congrArg (fun z => ⟪z, e y⟫_ℂ) he.symm).trans
    (e.inner_map_map (d x) y))

theorem star_mem_groupAlgebra (a : MonoidAlgebra ℂ G) :
    star (groupAlgebra G a) ∈ (groupAlgebra G).range := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, star_zero]; exact Subring.zero_mem _
  | add a b ha hb => rw [map_add, star_add]; exact Subring.add_mem _ ha hb
  | single g c => exact ⟨_, (star_groupAlgebra_single g c).symm⟩

def subfieldAlgebra (G : Type*) [Group G] (k : Subfield ℂ) :
    MonoidAlgebra k G →+* Unbounded G := (groupAlgebra G).comp (toComplexHom k G)

theorem star_mem_subfieldAlgebra (k : Subfield ℂ) (hk : IsConjugationStable k)
    (a : MonoidAlgebra k G) : star (subfieldAlgebra G k a) ∈ (subfieldAlgebra G k).range := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, star_zero]; exact Subring.zero_mem _
  | add a b ha hb => rw [map_add, star_add]; exact Subring.add_mem _ ha hb
  | single g c =>
    refine ⟨single g⁻¹ (⟨star c.val, hk _ c.property⟩ : k), ?_⟩
    rw [subfieldAlgebra, RingHom.comp_apply, RingHom.comp_apply, toComplexHom,
      mapRingHom_single, mapRingHom_single, star_groupAlgebra_single]
    rfl

theorem subfieldAlgebra_isUnit_iff (k : Subfield ℂ) {n : ℕ}
    (A : Mat (MonoidAlgebra k G) n n) :
    IsUnit (A.map (subfieldAlgebra G k)) ↔ tau k A = n := by
  change IsUnit ((A.map (toComplexHom k G)).map (groupAlgebra G)) ↔ _
  rw [isUnit_iff_rank, affiliatedRank_groupAlgebra, tau_eq]

theorem regular_range {R U : Type*} [Ring R] [Ring U] [StarRing U] (f : R →+* U)
    (hs : ∀ x, star (f x) ∈ f.range)
    (hr : ∀ A : Mat R 1 1, ∃ B : Mat R 1 1, A * B * A = A) :
    starRegularClosure f.range = f.range := by
  apply starRegularClosure_eq
  · rintro _ ⟨x, rfl⟩
    exact hs x
  rintro _ ⟨x, rfl⟩
  obtain ⟨B, hb⟩ := hr (Matrix.of fun _ _ => x)
  have he : x * B 0 0 * x = x := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) hb
  exact ⟨f (B 0 0), ⟨_, rfl⟩, by rw [← map_mul, ← map_mul, he]⟩

theorem locallyFiniteLocalization : Statements.LocallyFiniteLocalization.{u,v} := by
  intro G _
  refine ⟨Unbounded G, inferInstance, inferInstance, groupAlgebra G, isAffiliatedRing G,
    groupAlgebra_injective, fun k hk => ?_⟩
  obtain ⟨hr, hu, _⟩ := localFinitenessAndUnits G k
  constructor
  · intro hf
    exact regular_range (subfieldAlgebra G k) (star_mem_subfieldAlgebra k hk) (hr.mp hf 1 1)
  rw [isMatrixLocalization_id_iff, hu]
  refine forall_congr' fun n => forall_congr' fun A => ?_
  exact imp_congr (subfieldAlgebra_isUnit_iff k A).symm Iff.rfl

end GroupVonNeumannAlgebra

end B0194
