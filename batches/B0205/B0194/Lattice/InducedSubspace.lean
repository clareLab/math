module

public import B0194.Lattice.InvariantSubspace

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

namespace InvariantSubspace

variable {ι G : Type*} [Group G]

theorem val_top : (⊤ : InvariantSubspace ι G).1 = ⊤ := by
  have hc : IsClosed ((⊤ : Submodule ℂ (L2 (ι × G))) : Set (L2 (ι × G))) := by
    rw [Submodule.top_coe]
    exact isClosed_univ
  have hi : IsRightInvariant (⊤ : Submodule ℂ (L2 (ι × G))) := fun _ _ _ => Submodule.mem_top
  exact top_le_iff.1 (show (⟨⊤, hc, hi⟩ : InvariantSubspace ι G) ≤ ⊤ from le_top)

theorem val_bot : (⊥ : InvariantSubspace ι G).1 = ⊥ := by
  have hc : IsClosed ((⊥ : Submodule ℂ (L2 (ι × G))) : Set (L2 (ι × G))) := by
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  have hi : IsRightInvariant (⊥ : Submodule ℂ (L2 (ι × G))) := fun _ v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  exact le_bot_iff.1 (show (⊥ : InvariantSubspace ι G) ≤ ⟨⊥, hc, hi⟩ from bot_le)

end InvariantSubspace

section Induction

variable {ι H K : Type*} [Group H] [Group K] {φ : H →* K} (hφ : Function.Injective φ)
include hφ

theorem homEmbedding_injective (ι : Type*) :
    Function.Injective fun p : ι × H => (p.1, φ p.2) := fun _ _ h =>
  Prod.ext (Prod.ext_iff.1 h).1 (hφ (Prod.ext_iff.1 h).2)

def homRestrict (ι : Type*) : L2 (ι × K) →L[ℂ] L2 (ι × H) :=
  l2Restrict _ (homEmbedding_injective hφ ι)

def homExtend (ι : Type*) : L2 (ι × H) →L[ℂ] L2 (ι × K) :=
  l2Extend _ (homEmbedding_injective hφ ι)

theorem homRestrict_apply (y : L2 (ι × K)) (i : ι) (h : H) :
    (homRestrict hφ ι y : ι × H → ℂ) (i, h) = (y : ι × K → ℂ) (i, φ h) :=
  rfl

theorem homExtend_apply_self (x : L2 (ι × H)) (i : ι) (h : H) :
    (homExtend hφ ι x : ι × K → ℂ) (i, φ h) = (x : ι × H → ℂ) (i, h) :=
  l2Extend_apply_self _ _ x (i, h)

theorem homExtend_apply_of_not_mem (x : L2 (ι × H)) (i : ι) {k : K} (hk : k ∉ φ.range) :
    (homExtend hφ ι x : ι × K → ℂ) (i, k) = 0 :=
  l2Extend_apply_of_not_mem _ _ x (i, k) fun b hb => hk ⟨b.2, congrArg Prod.snd hb⟩

theorem homRestrict_homExtend (x : L2 (ι × H)) : homRestrict hφ ι (homExtend hφ ι x) = x :=
  l2Restrict_l2Extend _ _ x

theorem inner_homExtend_left (x : L2 (ι × H)) (y : L2 (ι × K)) :
    ⟪homExtend hφ ι x, y⟫_ℂ = ⟪x, homRestrict hφ ι y⟫_ℂ := by
  unfold homExtend homRestrict l2Extend
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem norm_homExtend (x : L2 (ι × H)) : ‖homExtend hφ ι x‖ = ‖x‖ :=
  norm_l2Extend _ _ x

theorem homExtend_single (i : ι) :
    homExtend hφ ι (lp.single 2 (i, (1 : H)) 1) = lp.single 2 (i, (1 : K)) 1 := by
  rw [homExtend, l2Extend_single]
  simp only [map_one]

theorem homRestrict_rightTranslate (h : H) (y : L2 (ι × K)) :
    homRestrict hφ ι (rightTranslate (φ h) y) = rightTranslate h (homRestrict hφ ι y) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h'⟩ := p
  show (y : ι × K → ℂ) (i, φ h' * φ h) = (y : ι × K → ℂ) (i, φ (h' * h))
  rw [map_mul]

theorem homRestrict_rightTranslate_homExtend_of_not_mem (x : L2 (ι × H)) {k : K}
    (hk : k ∉ φ.range) : homRestrict hφ ι (rightTranslate k (homExtend hφ ι x)) = 0 := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h⟩ := p
  show (homExtend hφ ι x : ι × K → ℂ) (i, φ h * k) = 0
  refine homExtend_apply_of_not_mem hφ x i fun hm => hk ?_
  obtain ⟨h', hh'⟩ := hm
  exact ⟨h⁻¹ * h', by rw [map_mul, hh', map_inv, inv_mul_cancel_left]⟩

def inducedSubmodule (X : Submodule ℂ (L2 (ι × H))) : Submodule ℂ (L2 (ι × K)) where
  carrier := {y | ∀ k : K, homRestrict hφ ι (rightTranslate k y) ∈ X}
  add_mem' {y z} hy hz k := by
    rw [map_add, map_add]
    exact X.add_mem (hy k) (hz k)
  zero_mem' k := by
    rw [map_zero, map_zero]
    exact X.zero_mem
  smul_mem' c y hy k := by
    rw [map_smul, map_smul]
    exact X.smul_mem c (hy k)

theorem mem_inducedSubmodule {X : Submodule ℂ (L2 (ι × H))} {y : L2 (ι × K)} :
    y ∈ inducedSubmodule hφ X ↔ ∀ k : K, homRestrict hφ ι (rightTranslate k y) ∈ X :=
  Iff.rfl

theorem isClosed_inducedSubmodule {X : Submodule ℂ (L2 (ι × H))}
    (hX : IsClosed (X : Set (L2 (ι × H)))) :
    IsClosed (inducedSubmodule hφ X : Set (L2 (ι × K))) := by
  have e : (inducedSubmodule hφ X : Set (L2 (ι × K))) =
      ⋂ k : K, (fun y => homRestrict hφ ι (rightTranslate k y)) ⁻¹' (X : Set (L2 (ι × H))) := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [e]
  exact isClosed_iInter fun k =>
    hX.preimage ((homRestrict hφ ι).continuous.comp (rightTranslate k).continuous)

theorem isRightInvariant_inducedSubmodule (X : Submodule ℂ (L2 (ι × H))) :
    IsRightInvariant (inducedSubmodule hφ X) := by
  intro k' y hy k
  rw [rightTranslate_rightTranslate]
  exact hy (k * k')

def induced (X : InvariantSubspace ι H) : InvariantSubspace ι K :=
  ⟨inducedSubmodule hφ X.1, isClosed_inducedSubmodule hφ X.2.1,
    isRightInvariant_inducedSubmodule hφ X.1⟩

theorem mem_induced {X : InvariantSubspace ι H} {y : L2 (ι × K)} :
    y ∈ (induced hφ X).1 ↔ ∀ k : K, homRestrict hφ ι (rightTranslate k y) ∈ X.1 :=
  Iff.rfl

theorem homExtend_mem_induced (X : InvariantSubspace ι H) {x : L2 (ι × H)} (hx : x ∈ X.1) :
    homExtend hφ ι x ∈ (induced hφ X).1 := by
  intro k
  by_cases hk : k ∈ φ.range
  · obtain ⟨h, rfl⟩ := hk
    rw [homRestrict_rightTranslate, homRestrict_homExtend]
    exact X.2.2 h x hx
  · rw [homRestrict_rightTranslate_homExtend_of_not_mem hφ x hk]
    exact X.1.zero_mem

theorem homRestrict_mem_of_mem_induced (X : InvariantSubspace ι H) {y : L2 (ι × K)}
    (hy : y ∈ (induced hφ X).1) : homRestrict hφ ι y ∈ X.1 := by
  have h1 := hy 1
  rwa [rightTranslate_one] at h1

theorem induced_mono {X Y : InvariantSubspace ι H} (h : X ≤ Y) : induced hφ X ≤ induced hφ Y :=
  fun _ hy k => h (hy k)

theorem le_of_induced_le {X Y : InvariantSubspace ι H} (h : induced hφ X ≤ induced hφ Y) :
    X ≤ Y := by
  intro x hx
  have h1 := homRestrict_mem_of_mem_induced hφ Y (h (homExtend_mem_induced hφ X hx))
  rwa [homRestrict_homExtend] at h1

theorem induced_le_induced_iff {X Y : InvariantSubspace ι H} :
    induced hφ X ≤ induced hφ Y ↔ X ≤ Y :=
  ⟨le_of_induced_le hφ, induced_mono hφ⟩

theorem induced_injective : Function.Injective (induced (ι := ι) hφ) := fun _ _ h =>
  le_antisymm (le_of_induced_le hφ h.le) (le_of_induced_le hφ h.ge)

theorem induced_inf (X Y : InvariantSubspace ι H) :
    induced hφ (X ⊓ Y) = induced hφ X ⊓ induced hφ Y := by
  refine Subtype.ext ?_
  rw [InvariantSubspace.val_inf]
  ext y
  simp only [Submodule.mem_inf]
  show (∀ k, homRestrict hφ ι (rightTranslate k y) ∈ (X ⊓ Y).1) ↔
    (∀ k, homRestrict hφ ι (rightTranslate k y) ∈ X.1) ∧
      ∀ k, homRestrict hφ ι (rightTranslate k y) ∈ Y.1
  simp only [InvariantSubspace.val_inf, Submodule.mem_inf, forall_and]

theorem induced_top : induced hφ (⊤ : InvariantSubspace ι H) = ⊤ := by
  refine top_le_iff.1 fun y _ k => ?_
  rw [InvariantSubspace.val_top]
  exact Submodule.mem_top

theorem induced_bot : induced hφ (⊥ : InvariantSubspace ι H) = ⊥ := by
  refine le_bot_iff.1 fun y hy => ?_
  rw [InvariantSubspace.val_bot, Submodule.mem_bot]
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, k⟩ := p
  have h1 := hy k
  rw [InvariantSubspace.val_bot, Submodule.mem_bot] at h1
  have h2 := congrArg (fun z : L2 (ι × H) => (z : ι × H → ℂ) (i, 1)) h1
  simp only [homRestrict_apply, rightTranslate_apply, map_one, one_mul, lp.coeFn_zero,
    Pi.zero_apply] at h2
  rw [lp.coeFn_zero, Pi.zero_apply]
  exact h2

theorem starProjection_induced_single (X : InvariantSubspace ι H) (i : ι) :
    (induced hφ X).1.topologicalClosure.starProjection (lp.single 2 (i, (1 : K)) 1) =
      homExtend hφ ι (X.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : H)) 1)) := by
  have : CompleteSpace (induced hφ X).1 := (induced hφ X).2.1.completeSpace_coe
  have : CompleteSpace X.1 := X.2.1.completeSpace_coe
  rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq (induced hφ X).2.1),
    starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq X.2.1)]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact homExtend_mem_induced hφ X (X.1.starProjection_apply_mem _)
  · intro w hw
    rw [← homExtend_single hφ i, ← map_sub, inner_homExtend_left]
    exact X.1.starProjection_inner_eq_zero _ _ (homRestrict_mem_of_mem_induced hφ X hw)

variable [Fintype ι]

theorem dim_induced (X : InvariantSubspace ι H) :
    InvariantSubspace.dim (induced hφ X) = InvariantSubspace.dim X := by
  unfold InvariantSubspace.dim vnDim
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starProjection_induced_single, norm_homExtend]

theorem induced_sup (X Y : InvariantSubspace ι H) :
    induced hφ (X ⊔ Y) = induced hφ X ⊔ induced hφ Y := by
  have hd := InvariantSubspace.isDimension (ι := ι) (G := H)
  have hdK := InvariantSubspace.isDimension (ι := ι) (G := K)
  have hle : induced hφ X ⊔ induced hφ Y ≤ induced hφ (X ⊔ Y) :=
    sup_le (induced_mono hφ le_sup_left) (induced_mono hφ le_sup_right)
  refine (hdK.eq_of_le_of_le _ _ hle ?_).symm
  have h1 := hd.modular X Y
  have h2 := hdK.modular (induced hφ X) (induced hφ Y)
  rw [← induced_inf, dim_induced, dim_induced, dim_induced] at h2
  rw [dim_induced]
  linarith

end Induction

section Composition

variable {ι H K L : Type*} [Group H] [Group K] [Group L] {φ : H →* K} {ψ : K →* L}
  (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
include hφ hψ

theorem induced_induced (X : InvariantSubspace ι H) :
    induced hψ (induced hφ X) = induced (φ := ψ.comp φ) (hψ.comp hφ) X := by
  refine Subtype.ext (Submodule.ext fun y => ?_)
  show (∀ l : L, ∀ k : K, homRestrict hφ ι (rightTranslate k
      (homRestrict hψ ι (rightTranslate l y))) ∈ X.1) ↔
    ∀ l : L, homRestrict (φ := ψ.comp φ) (hψ.comp hφ) ι (rightTranslate l y) ∈ X.1
  have e : ∀ (l : L) (k : K), homRestrict hφ ι (rightTranslate k
      (homRestrict hψ ι (rightTranslate l y))) =
        homRestrict (φ := ψ.comp φ) (hψ.comp hφ) ι (rightTranslate (ψ k * l) y) := by
    intro l k
    rw [← homRestrict_rightTranslate, rightTranslate_rightTranslate]
    rfl
  simp only [e]
  constructor
  · intro h l
    simpa [map_one, one_mul] using h l 1
  · intro h l k
    exact h _

end Composition

end B0194
