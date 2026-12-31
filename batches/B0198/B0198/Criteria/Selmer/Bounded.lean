module

public import B0198.Corollaries
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}

omit [Group G] [TopologicalSpace G] in
theorem exists_finset_detecting {X Y : Type} [AddCommGroup X] [Module ℚ_[2] X]
    [FiniteDimensional ℚ_[2] X] [AddCommGroup Y] [Module ℚ_[2] Y] (Φ : X →ₗ[ℚ_[2]] (G → Y)) :
    ∃ s : Finset G, ∀ x, (∀ g ∈ s, Φ x g = 0) → Φ x = 0 := by
  classical
  let K : Finset G → Submodule ℚ_[2] X := fun s =>
    ⨅ g ∈ s, LinearMap.ker ((LinearMap.proj g).comp Φ)
  have hK : ∀ s x, x ∈ K s ↔ ∀ g ∈ s, Φ x g = 0 := by
    intro s x
    simp [K, Submodule.mem_iInf]
  have hex : ∃ m, ∃ s : Finset G, Module.finrank ℚ_[2] (K s) = m := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun x hx => funext fun g => ?_⟩
  have hle : K (insert g s) ≤ K s := fun y hy =>
    (hK _ _).2 fun h hh => (hK _ _).1 hy h (Finset.mem_insert_of_mem hh)
  have heq : K (insert g s) = K s :=
    Submodule.eq_of_le_of_finrank_le hle (hs ▸ Nat.find_min' hex ⟨insert g s, rfl⟩)
  have : x ∈ K (insert g s) := heq ▸ (hK _ _).2 hx
  exact (hK _ _).1 this g (Finset.mem_insert_self g s)

theorem mk_eq_mk_iff (σ : G → Space n →ₗ[ℚ_[2]] Space n) (u u' : cocycles σ) :
    (Submodule.Quotient.mk u : H1 σ) = Submodule.Quotient.mk u' ↔
      ∃ x, ∀ g, u.1 g - u'.1 g = σ g x - x := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  rfl

set_option maxHeartbeats 1000000 in
theorem exists_bound_of_integral (σ : G → Space n →ₗ[ℚ_[2]] Space n) (T : Set (Space n))
    (c : ℝ) (hT : ∀ t ∈ T, ‖t‖ ≤ c) (W : Submodule ℚ_[2] (H1 σ)) [FiniteDimensional ℚ_[2] W]
    (ℓ : W →ₗ[ℚ_[2]] ℚ_[2]) :
    ∃ N : ℝ, ∀ (w : W) (u : cocycles σ), Submodule.Quotient.mk u = (w : H1 σ) →
      (∀ g, u.1 g ∈ T) → ‖ℓ w‖ ≤ N := by
  classical
  let b := Module.finBasis ℚ_[2] W
  choose β hβ using fun i => Submodule.Quotient.mk_surjective _ (b i : H1 σ)
  let Φ : ((Fin (Module.finrank ℚ_[2] W) → ℚ_[2]) × Space n) →ₗ[ℚ_[2]] (G → Space n) :=
    { toFun := fun p g => ∑ i, p.1 i • (β i).1 g + (σ g p.2 - p.2)
      map_add' := fun p q => by
        funext g
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          map_add]
        abel
      map_smul' := fun r p => by
        funext g
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, map_smul, RingHom.id_apply, smul_add, smul_sub] }
  have hΦ : ∀ p g, Φ p g = ∑ i, p.1 i • (β i).1 g + (σ g p.2 - p.2) := fun _ _ => rfl
  obtain ⟨s, hs⟩ := exists_finset_detecting Φ
  let E : ((Fin (Module.finrank ℚ_[2] W) → ℚ_[2]) × Space n) →ₗ[ℚ_[2]] (s → Space n) :=
    LinearMap.pi fun g => (LinearMap.proj (g : G)).comp Φ
  let ℓ' : ((Fin (Module.finrank ℚ_[2] W) → ℚ_[2]) × Space n) →ₗ[ℚ_[2]] ℚ_[2] :=
    ℓ.comp (b.equivFun.symm.toLinearMap.comp (LinearMap.fst _ _ _))
  have hcoh : ∀ a : Fin (Module.finrank ℚ_[2] W) → ℚ_[2],
      (Submodule.Quotient.mk (∑ i, a i • β i) : H1 σ) = ((b.equivFun.symm a : W) : H1 σ) := by
    intro a
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    change Submodule.mkQ _ (∑ i, a i • β i) = _
    rw [map_sum]
    simp [hβ]
  have hker : LinearMap.ker E ≤ LinearMap.ker ℓ' := by
    intro p hp
    have h0 : Φ p = 0 := hs p fun g hg => by
      have := congr_fun (LinearMap.mem_ker.mp hp) ⟨g, hg⟩
      simpa [E] using this
    have hu : (Submodule.Quotient.mk (∑ i, p.1 i • β i) : H1 σ) = Submodule.Quotient.mk 0 := by
      rw [mk_eq_mk_iff]
      refine ⟨-p.2, fun g => ?_⟩
      have := congr_fun h0 g
      rw [hΦ, Pi.zero_apply] at this
      have h1 := eq_neg_of_add_eq_zero_left this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ZeroMemClass.coe_zero, Pi.zero_apply, sub_zero, map_neg]
      rw [h1]
      abel
    rw [hcoh, Submodule.Quotient.mk_zero] at hu
    have : b.equivFun.symm p.1 = 0 := Subtype.ext hu
    simp [ℓ', this]
  obtain ⟨P, hP⟩ : ∃ P : (s → Space n) →ₗ[ℚ_[2]] ℚ_[2], P.comp E = ℓ' := by
    obtain ⟨P, hP⟩ := LinearMap.exists_extend
      ((LinearMap.ker E).liftQ ℓ' hker ∘ₗ E.quotKerEquivRange.symm.toLinearMap)
    refine ⟨P, LinearMap.ext fun p => ?_⟩
    have h1 : E.quotKerEquivRange.symm ⟨E p, LinearMap.mem_range_self E p⟩ =
        (LinearMap.ker E).mkQ p := LinearMap.quotKerEquivRange_symm_apply_image E p _
    have := congr($hP ⟨E p, LinearMap.mem_range_self E p⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.mkQ_apply,
      Submodule.liftQ_apply] at this
    exact this
  let P' := LinearMap.toContinuousLinearMap P
  refine ⟨‖P'‖ * max c 0, fun w u hu huT => ?_⟩
  have hw : b.equivFun.symm (b.equivFun w) = w := b.equivFun.symm_apply_apply w
  obtain ⟨x, hx⟩ := (mk_eq_mk_iff σ u (∑ i, b.equivFun w i • β i)).1 (by rw [hu, hcoh, hw])
  have hux : E (b.equivFun w, x) = fun g : s => u.1 g := by
    funext g
    have := hx g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply] at this
    change Φ _ g = _
    rw [hΦ, ← this]
    abel
  have hℓ : ℓ w = P (fun g : s => u.1 g) := by
    rw [← hux, ← LinearMap.comp_apply, hP]
    exact (congrArg ℓ hw).symm
  rw [hℓ]
  calc ‖P (fun g : s => u.1 g)‖ = ‖P' (fun g : s => u.1 g)‖ := rfl
    _ ≤ ‖P'‖ * ‖(fun g : s => u.1 g)‖ := P'.le_opNorm _
    _ ≤ ‖P'‖ * max c 0 := by
        gcongr
        exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun g =>
          (hT _ (huT g)).trans (le_max_left _ _)

end B0198.Criteria
