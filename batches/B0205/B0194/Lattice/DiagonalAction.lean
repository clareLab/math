module

public import B0194.Lattice.SubgroupSelection
public import B0194.Rank.Cut

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {ι H K : Type*} [Fintype ι] [Group H] [Group K] {d : ℕ}
  (D : ι → Matrix.GeneralLinearGroup (Fin d) ℂ)

def diagonalAction (H : Type*) [Group H] :
    L2 ((ι × Fin d) × H) →L[ℂ] L2 ((ι × Fin d) × H) :=
  convolveCLM (fun p q => if p.1 = q.1 then MonoidAlgebra.single 1 ((D p.1).val p.2 q.2)
    else 0)

theorem diagonalAction_commutes : CommutesWithRightTranslations (diagonalAction D H) :=
  convolveCLM_commutes _

def vectorAt (x : L2 ((ι × Fin d) × H)) (i : ι) (h : H) (a : Fin d) : ℂ :=
  (x : (ι × Fin d) × H → ℂ) ((i, a), h)

omit [Fintype ι] [Group H] in
theorem vectorAt_ext {x y : L2 ((ι × Fin d) × H)}
    (e : ∀ i h, vectorAt x i h = vectorAt y i h) : x = y :=
  lp.ext (funext fun p => congrFun (e p.1.1 p.2) p.1.2)

theorem vectorAt_diagonalAction (x : L2 ((ι × Fin d) × H)) (i : ι) (h : H) :
    vectorAt (diagonalAction D H x) i h = (D i).val *ᵥ vectorAt x i h := by
  funext a
  erw [vectorAt, diagonalAction, convolveCLM_apply, convolve_eq_sum_lmul,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_true, lmul_single, inv_one, one_mul]
    rfl
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), lmul_zero_left, Pi.zero_apply, Finset.sum_const_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

theorem diagonalAction_inverse (x : L2 ((ι × Fin d) × H)) :
    diagonalAction D⁻¹ H (diagonalAction D H x) = x := by
  apply vectorAt_ext
  intro i h
  rw [vectorAt_diagonalAction, vectorAt_diagonalAction, mulVec_mulVec, Pi.inv_apply,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

theorem diagonalAction_apply_inverse (x : L2 ((ι × Fin d) × H)) :
    diagonalAction D H (diagonalAction D⁻¹ H x) = x := by
  simpa only [inv_inv] using diagonalAction_inverse D⁻¹ x

def diagonalImage (W : InvariantSubspace (ι × Fin d) H) : InvariantSubspace (ι × Fin d) H :=
  comapInv (diagonalAction D⁻¹ H) (diagonalAction_commutes _) W

theorem mem_diagonalImage {W : InvariantSubspace (ι × Fin d) H} {x : L2 ((ι × Fin d) × H)} :
    x ∈ (diagonalImage D W).1 ↔ diagonalAction D⁻¹ H x ∈ W.1 := Iff.rfl

theorem diagonalImage_eq_map (W : InvariantSubspace (ι × Fin d) H) :
    (diagonalImage D W).1 = W.1.map (diagonalAction D H).toLinearMap := by
  ext x
  rw [mem_diagonalImage]
  constructor
  · exact fun h => ⟨_, h, diagonalAction_apply_inverse D x⟩
  · rintro ⟨y, hy, rfl⟩
    change diagonalAction D⁻¹ H (diagonalAction D H y) ∈ _
    rwa [diagonalAction_inverse]

theorem diagonalImage_inf (W Y : InvariantSubspace (ι × Fin d) H) :
    diagonalImage D (W ⊓ Y) = diagonalImage D W ⊓ diagonalImage D Y := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [InvariantSubspace.val_inf, Submodule.mem_inf, mem_diagonalImage, mem_diagonalImage,
    mem_diagonalImage, InvariantSubspace.val_inf, Submodule.mem_inf]

theorem dim_diagonalImage (W : InvariantSubspace (ι × Fin d) H) :
    InvariantSubspace.dim (diagonalImage D W) = InvariantSubspace.dim W := by
  have e : (diagonalAction D H).ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have h : diagonalAction D H x = 0 := hx
    rw [Submodule.mem_bot, ← diagonalAction_inverse D x, h, map_zero]
  have h := vnDim_map_add_vnDim_ker_inf (diagonalAction D H) (diagonalAction_commutes D)
    W.1 W.2.1 W.2.2
  rw [e, bot_inf_eq, vnDim_bot, add_zero] at h
  rw [InvariantSubspace.dim, diagonalImage_eq_map]
  exact h

theorem diagonalImage_induced {φ : H →* K} (hφ : Function.Injective φ)
    (W : InvariantSubspace (ι × Fin d) H) :
    diagonalImage D (induced hφ W) = induced hφ (diagonalImage D W) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [mem_diagonalImage, mem_induced, mem_induced]
  refine forall_congr' fun k => ?_
  rw [mem_diagonalImage, ← diagonalAction_commutes]
  have e : homRestrict hφ _ (diagonalAction D⁻¹ K (rightTranslate k x)) =
      diagonalAction D⁻¹ H (homRestrict hφ _ (rightTranslate k x)) := by
    apply vectorAt_ext
    intro i h
    change vectorAt (diagonalAction D⁻¹ K (rightTranslate k x)) i (φ h) = _
    rw [vectorAt_diagonalAction, vectorAt_diagonalAction]
    rfl
  rw [e]

theorem diagonalAction_const_mem (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    {Z : InvariantSubspace ι H} {x : L2 ((ι × Fin d) × H)} (hx : x ∈ (ampliation d Z).1) :
    diagonalAction (fun _ => B) H x ∈ (ampliation d Z).1 := by
  intro a
  have e : ampliationComponent a (diagonalAction (fun _ => B) H x) =
      ∑ b, B.val a b • ampliationComponent b x := by
    refine lp.ext (funext fun p => ?_)
    change vectorAt (diagonalAction (fun _ => B) H x) p.1 p.2 a = _
    rw [vectorAt_diagonalAction]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [e]
  exact Z.1.sum_mem fun b _ => Z.1.smul_mem _ (hx b)

end B0194
