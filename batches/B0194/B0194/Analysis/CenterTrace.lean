module

public import B0194.Analysis.ConjugacyTrace
public import B0194.Analysis.Convolution

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {G : Type*} [Group G]

theorem centerTrace_invariant (x : L2 G) (g y : G) :
    (centerTrace x : G → ℂ) (g * y * g⁻¹) = (centerTrace x : G → ℂ) y := by
  have hc (z : G) : Continuous (fun w : L2 G => (w : G → ℂ) z) := by
    simp_rw [← inner_single_one_left]
    exact continuous_const.inner continuous_id
  have hh : (conjInvariant G : Set (L2 G)) ⊆
      {w : L2 G | (w : G → ℂ) (g * y * g⁻¹) = (w : G → ℂ) y} := fun _ h => h g y
  exact closure_minimal hh (isClosed_eq (hc _) (hc _))
    ((conjInvariant G).topologicalClosure.starProjection_apply_mem x)

theorem sum_centerTrace (S : Finset G) (hs : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (x : L2 G) : ∑ s ∈ S, (centerTrace x : G → ℂ) s = ∑ s ∈ S, (x : G → ℂ) s := by
  let v : L2 G := ∑ s ∈ S, lp.single 2 s (1 : ℂ)
  have he (y : G) : (v : G → ℂ) y = if y ∈ S then 1 else 0 := by
    unfold v
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp [lp.single_apply]
  have hv : v ∈ conjInvariant G := by
    intro g y
    have hh : g * y * g⁻¹ ∈ S ↔ y ∈ S :=
      ⟨fun h => by simpa [mul_assoc] using hs g⁻¹ _ h, hs g y⟩
    simp only [he, hh]
  have hp : (conjInvariant G).topologicalClosure.starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hv)
  have h (z : L2 G) : ∑ s ∈ S, (z : G → ℂ) s = ⟪v, z⟫_ℂ := by
    unfold v
    rw [sum_inner]
    exact Finset.sum_congr rfl fun s _ => (inner_single_one_left s z).symm
  rw [h, h, centerTrace, ← Submodule.inner_starProjection_left_eq_right, hp]

theorem eq_zero_of_conj_invariant {v : L2 G}
    (hi : ∀ g y : G, (v : G → ℂ) (g * y * g⁻¹) = (v : G → ℂ) y)
    (hv : ∀ S : Finset G, (∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → ∑ s ∈ S, (v : G → ℂ) s = 0) :
    v = 0 := by
  refine lp.ext (funext fun y => ?_)
  change (v : G → ℂ) y = 0
  by_contra hn
  let A := {s : G | (v : G → ℂ) s = (v : G → ℂ) y}
  have ha : A.Finite := by
    by_contra h
    have : Infinite A := Set.infinite_coe_iff.mpr h
    have hs : Summable (fun _ : A => ‖(v : G → ℂ) y‖ ^ 2) := by
      refine ((summable_norm_sq v).comp_injective (Subtype.val_injective (p := (· ∈ A)))).congr
        fun z => ?_
      exact congrArg (fun c : ℂ => ‖c‖ ^ 2) z.2
    exact (by positivity : 0 < ‖(v : G → ℂ) y‖ ^ 2).ne' ((summable_const_iff _).mp hs)
  have hm : ∀ s ∈ ha.toFinset, (v : G → ℂ) s = (v : G → ℂ) y :=
    fun _ h => ha.mem_toFinset.mp h
  have he := hv ha.toFinset fun g s h => ha.mem_toFinset.mpr ((hi g s).trans (hm s h))
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul] at he
  have hp : 0 < ha.toFinset.card := Finset.card_pos.mpr ⟨y, ha.mem_toFinset.mpr rfl⟩
  exact hn ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hp.ne'))

variable {ι : Type*} [Fintype ι]

def centerDimension (T : L2 (ι × G) →L[ℂ] L2 (ι × G)) : L2 G :=
  ∑ i, centerTrace (component i (T (lp.single 2 (i, (1 : G)) 1)))

theorem sum_centerDimension (S : Finset G) (hs : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (T : L2 (ι × G) →L[ℂ] L2 (ι × G)) :
    ∑ s ∈ S, (centerDimension T : G → ℂ) s = classTrace S T := by
  simp only [centerDimension, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_centerTrace S hs, inner_single_one_left, conjugacySum_apply, lp.coeFn_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rightTranslate_apply]
  simp [component]

theorem centerDimension_invariant (T : L2 (ι × G) →L[ℂ] L2 (ι × G)) (g y : G) :
    (centerDimension T : G → ℂ) (g * y * g⁻¹) = (centerDimension T : G → ℂ) y := by
  simp only [centerDimension, lp.coeFn_sum, Finset.sum_apply, centerTrace_invariant]

theorem centerDimension_range {κ : Type*} [Fintype κ]
    (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) (ht : CommutesWithRightTranslations T) :
    centerDimension T.range.topologicalClosure.starProjection =
      centerDimension (T.ker)ᗮ.starProjection := by
  rw [← sub_eq_zero]
  apply eq_zero_of_conj_invariant
  · intro g y
    simp only [lp.coeFn_sub, Pi.sub_apply, centerDimension_invariant]
  · intro S hs
    simp only [lp.coeFn_sub, Pi.sub_apply, Finset.sum_sub_distrib, sum_centerDimension S hs]
    exact sub_eq_zero.mpr (classTrace_range S hs T ht)

end B0194
