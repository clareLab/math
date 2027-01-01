module

public import B0194.Analysis.Resolvent
public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct

section Reindex

variable {α β : Type*}

theorem memℓp_comp_equiv (e : α ≃ β) (v : L2 β) : Memℓp (fun a => (v : β → ℂ) (e a)) 2 := by
  have h := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  exact e.summable_iff.2 h

def l2CompLinear (e : α ≃ β) : L2 β ≃ₗ[ℂ] L2 α where
  toFun v := ⟨fun a => (v : β → ℂ) (e a), memℓp_comp_equiv e v⟩
  invFun w := ⟨fun b => (w : α → ℂ) (e.symm b), memℓp_comp_equiv e.symm w⟩
  map_add' v w := lp.ext (funext fun _ => rfl)
  map_smul' c v := lp.ext (funext fun _ => rfl)
  left_inv v := lp.ext (funext fun b => by simp)
  right_inv w := lp.ext (funext fun a => by simp)

def l2Comp (e : α ≃ β) : L2 β ≃ₗᵢ[ℂ] L2 α :=
  (l2CompLinear e).isometryOfInner fun v w => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact e.tsum_eq (fun b => ⟪(v : β → ℂ) b, (w : β → ℂ) b⟫_ℂ)

theorem l2Comp_apply (e : α ≃ β) (v : L2 β) (a : α) :
    (l2Comp e v : α → ℂ) a = (v : β → ℂ) (e a) :=
  rfl

theorem l2Comp_single {inst : DecidableEq α} {inst' : DecidableEq β} (e : α ≃ β) (b : β)
    (c : ℂ) : l2Comp e (lp.single 2 b c) = lp.single 2 (e.symm b) c := by
  refine lp.ext (funext fun a => ?_)
  rw [l2Comp_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.eq_symm_apply]

end Reindex

section RightTranslation

variable {ι κ G : Type*} [Group G]

def rightTranslate (h : G) : L2 (ι × G) ≃ₗᵢ[ℂ] L2 (ι × G) :=
  l2Comp ((Equiv.refl ι).prodCongr (Equiv.mulRight h))

theorem rightTranslate_apply (h : G) (v : L2 (ι × G)) (p : ι × G) :
    (rightTranslate h v : ι × G → ℂ) p = (v : ι × G → ℂ) (p.1, p.2 * h) :=
  rfl

theorem rightTranslate_single {inst : DecidableEq (ι × G)} (h : G) (i : ι) (g : G) (c : ℂ) :
    rightTranslate h (lp.single 2 (i, g) c) = lp.single 2 (i, g * h⁻¹) c := by
  rw [rightTranslate, l2Comp_single]
  rfl

theorem rightTranslate_rightTranslate (h k : G) (v : L2 (ι × G)) :
    rightTranslate h (rightTranslate k v) = rightTranslate (h * k) v :=
  lp.ext (funext fun p => by simp only [rightTranslate_apply, mul_assoc])

theorem rightTranslate_one (v : L2 (ι × G)) : rightTranslate (1 : G) v = v :=
  lp.ext (funext fun p => by simp only [rightTranslate_apply, mul_one])

theorem inner_rightTranslate_left (h : G) (v w : L2 (ι × G)) :
    ⟪rightTranslate h v, w⟫_ℂ = ⟪v, rightTranslate h⁻¹ w⟫_ℂ := by
  conv_lhs => rw [← rightTranslate_one w, ← mul_inv_cancel h, ← rightTranslate_rightTranslate]
  exact (rightTranslate h).inner_map_map v _

def CommutesWithRightTranslations (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) : Prop :=
  ∀ (h : G) (v : L2 (κ × G)), T (rightTranslate h v) = rightTranslate h (T v)

theorem CommutesWithRightTranslations.adjoint {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) : CommutesWithRightTranslations (T†) := by
  intro h v
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_rightTranslate_left, ← hT,
    ← ContinuousLinearMap.adjoint_inner_left, ← inner_rightTranslate_left]

theorem CommutesWithRightTranslations.comp {ν : Type*} {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    {S : L2 (ν × G) →L[ℂ] L2 (κ × G)} (hT : CommutesWithRightTranslations T)
    (hS : CommutesWithRightTranslations S) : CommutesWithRightTranslations (T ∘L S) := by
  intro h v
  show T (S (rightTranslate h v)) = rightTranslate h (T (S v))
  rw [hS, hT]

theorem CommutesWithRightTranslations.add {T S : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) (hS : CommutesWithRightTranslations S) :
    CommutesWithRightTranslations (T + S) := by
  intro h v
  show T (rightTranslate h v) + S (rightTranslate h v) = rightTranslate h (T v + S v)
  rw [hT, hS, map_add]

theorem CommutesWithRightTranslations.smul {T : L2 (κ × G) →L[ℂ] L2 (ι × G)} (c : ℂ)
    (hT : CommutesWithRightTranslations T) : CommutesWithRightTranslations (c • T) := by
  intro h v
  show c • T (rightTranslate h v) = rightTranslate h (c • T v)
  rw [hT, map_smul]

theorem commutesWithRightTranslations_id :
    CommutesWithRightTranslations (ContinuousLinearMap.id ℂ (L2 (ι × G))) :=
  fun _ _ => rfl

theorem CommutesWithRightTranslations.gramShift {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) (ε : ℝ) :
    CommutesWithRightTranslations (gramShift T ε) :=
  (hT.adjoint.comp hT).add (commutesWithRightTranslations_id.smul _)

theorem CommutesWithRightTranslations.gramEquiv_symm {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) {ε : ℝ} (hε : 0 < ε) :
    CommutesWithRightTranslations ((gramEquiv T hε).symm : L2 (κ × G) →L[ℂ] L2 (κ × G)) := by
  intro h v
  have h1 := hT.gramShift ε h ((gramEquiv T hε).symm v)
  rw [gramShift_gramEquiv_symm] at h1
  have h2 := congrArg (gramEquiv T hε).symm h1
  rw [gramEquiv_symm_gramShift] at h2
  exact h2.symm

end RightTranslation

end B0194
