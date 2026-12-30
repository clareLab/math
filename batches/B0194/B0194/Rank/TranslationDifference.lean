module

public import B0194.Rank.Sylvester
public import B0194.Groups.FoxCalculus

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {G : Type*} [Group G]

theorem leftTranslate_eq_of_sum (v : L2 G) (S : Finset G)
    (h : ∑ g ∈ S, (v - leftTranslate g v) = 0) :
    ∀ g ∈ S, v = leftTranslate g v := by
  have he (g : G) : ‖v - leftTranslate g v‖ ^ 2 =
      2 * RCLike.re ⟪v, v - leftTranslate g v⟫_ℂ := by
    rw [@norm_sub_sq ℂ _ _ _, inner_sub_right, map_sub, inner_self_eq_norm_sq,
      (leftTranslate g).norm_map]
    ring
  have hs : ∑ g ∈ S, ‖v - leftTranslate g v‖ ^ 2 = 0 := by
    simp_rw [he]
    rw [← Finset.mul_sum, ← map_sum, ← inner_sum, h, inner_zero_right, map_zero, mul_zero]
  intro g hg
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs _ hg)))

theorem exists_finite_subgroup_of_leftTranslate (v : L2 G) (hv : v ≠ 0) (S : Finset G)
    (hs : ∀ g ∈ S, v = leftTranslate g v) :
    ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H := by
  let H : Subgroup G :=
    { carrier := {g | ∀ y, (v : G → ℂ) (g * y) = (v : G → ℂ) y}
      one_mem' := fun y => by rw [one_mul]
      mul_mem' := fun {g h} hg hh y => by
        rw [mul_assoc, hg, hh]
      inv_mem' := fun {g} hg y => by
        simpa using (hg (g⁻¹ * y)).symm }
  refine ⟨H, fun g hg y => ?_, ?_⟩
  · have hh := congrArg (fun x : L2 G => (x : G → ℂ) (g * y)) (hs g hg)
    simpa [leftTranslate_apply] using hh
  obtain ⟨y, hy⟩ : ∃ y : G, (v : G → ℂ) y ≠ 0 := by
    by_contra! h
    exact hv (lp.ext (funext h))
  by_contra h
  have : Infinite H := not_finite_iff_infinite.mp h
  have hi : Function.Injective (fun g : H => g.val * y) :=
    fun _ _ he => Subtype.ext (mul_right_cancel he)
  have hc : Summable (fun _ : H => ‖(v : G → ℂ) y‖ ^ 2) := by
    refine ((summable_norm_sq v).comp_injective hi).congr fun g => ?_
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (g.property y)
  exact (by positivity : 0 < ‖(v : G → ℂ) y‖ ^ 2).ne' ((summable_const_iff _).mp hc)

def translationDifference (k : Subfield ℂ) (S : Finset G) : MonoidAlgebra k G :=
  ∑ g ∈ S, (1 - MonoidAlgebra.single g 1)

theorem augmentation_translationDifference (k : Subfield ℂ) (S : Finset G) :
    augmentation (translationDifference k S) = 0 := by
  simp [translationDifference, augmentation_eq_lift, MonoidAlgebra.lift_single]

theorem translationDifference_apply (k : Subfield ℂ) (S : Finset G) (v : L2 G) :
    lmul (toComplexHom k G (translationDifference k S)) v =
      (↑(∑ g ∈ S, (v - leftTranslate g v)) : G → ℂ) := by
  rw [translationDifference, map_sum, lmul_sum_left, lp.coeFn_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sub, map_one, toComplexHom, MonoidAlgebra.mapRingHom_single, map_one]
  change lmulLeftHom v _ = _
  rw [map_sub]
  change lmul 1 v - lmul (MonoidAlgebra.single g 1) v = _
  funext y
  simp [MonoidAlgebra.one_def, lmul_single, leftTranslate_apply]

theorem tau_translationDifference (k : Subfield ℂ) (S : Finset G)
    (hs : ¬∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H) :
    tau k (Matrix.of fun (_ _ : Fin 1) => translationDifference k S) = 1 := by
  let A := Matrix.of fun (_ _ : Fin 1) => toComplexHom k G (translationDifference k S)
  have hk : (convolveCLM A).ker = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    let v := component 0 x
    have hh : ∑ g ∈ S, (v - leftTranslate g v) = 0 := by
      refine lp.ext (funext fun y => ?_)
      have ht := congrArg (fun z : L2 (Fin 1 × G) => (z : Fin 1 × G → ℂ) (0, y))
        (show convolveCLM A x = 0 from hx)
      change (convolveCLM A x : Fin 1 × G → ℂ) (0, y) = 0 at ht
      rw [convolveCLM_apply, convolve_eq_sum_lmul, Fin.sum_univ_one] at ht
      rw [← translationDifference_apply]
      exact ht
    have hv : v = 0 := by
      by_contra hn
      exact hs (exists_finite_subgroup_of_leftTranslate v hn S (leftTranslate_eq_of_sum v S hh))
    refine lp.ext (funext fun ⟨j, g⟩ => ?_)
    rw [Subsingleton.elim j 0]
    exact congrArg (fun z : L2 G => (z : G → ℂ) g) hv
  have ht := vnRank_add_vnDim_ker A
  rw [hk, vnDim_bot, add_zero, Nat.cast_one] at ht
  exact ht

end B0194
