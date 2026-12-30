module

public import B0194.Lattice.InducedSelection

@[expose] public noncomputable section

namespace B0194

open Matrix SemidirectProduct SemidirectExtension

variable {ι H K : Type*} [Fintype ι] [Group H] [Group K] {φ : H →* K} {d : ℕ}

theorem eq_fellSelection_of_induced (hφ : Function.Injective φ)
    (U : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)
    (W : InvariantSubspace (ι × Fin d) H) (t : ℝ) (Z : InvariantSubspace ι H)
    (he : induced hφ Z = fellSelection U hU (induced hφ W) t) :
    Z = fellSelection (U.comp φ) (fun h => hU (φ h)) W t := by
  let V := U.comp φ
  have hV : ∀ h, (V h).val ∈ unitaryGroup (Fin d) ℂ := fun h => hU (φ h)
  apply le_antisymm
  · apply le_fellSelection
    intro Y
    rw [← fellObjective_induced hφ U hU, ← fellObjective_induced hφ U hU, he]
    exact fellObjective_le _ _ _ _ _
  · apply le_of_induced_le hφ
    rw [he]
    apply le_fellSelection
    intro Y
    refine (fellObjective_le U hU _ _ Y).trans ?_
    rw [← he, fellObjective_induced, fellObjective_induced]
    exact fellObjective_le V hV _ _ _

theorem fellSelection_induced (hφ : Function.Injective φ)
    (U : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)
    (W : InvariantSubspace (ι × Fin d) H) (t : ℝ) :
    fellSelection U hU (induced hφ W) t =
      induced hφ (fellSelection (U.comp φ) (fun h => hU (φ h)) W t) := by
  let i : K →* Extension K := inr
  have hi : Function.Injective i := inr_injective
  let j := i.comp φ
  have hj : Function.Injective j := hi.comp hφ
  let V : Extension K →* Matrix.GeneralLinearGroup (Fin d) ℂ := U.comp rightHom
  have hV : ∀ k, (V k).val ∈ unitaryGroup (Fin d) ℂ := fun k => hU k.right
  have hs : ∀ k ∉ j.range, ∃ ψ : Extension K →* Extension K, Function.Injective ψ ∧
      ψ.comp j = j ∧ V.comp ψ = V ∧ k ∉ ψ.range := by
    intro k hk
    have hm : k.left ≠ 1 ∨ k.right ∉ φ.range := by
      by_cases hl : k.left = 1
      · right
        rintro ⟨g, hg⟩
        exact hk ⟨g, SemidirectProduct.ext hl.symm hg⟩
      · exact Or.inl hl
    obtain ⟨ψ, hψ, hfix, hr, hmiss⟩ := exists_endomorphism φ.range k hm
    exact ⟨ψ, hψ, MonoidHom.ext fun g => hfix _ ⟨g, rfl⟩,
      MonoidHom.ext fun g => congrArg U (hr g), hmiss⟩
  obtain ⟨Z, hZ⟩ := exists_induced_fellSelection hj V hV W t hs
  have ha := eq_fellSelection_of_induced hj V hV W t Z hZ
  have hb : induced hi (induced hφ Z) = fellSelection V hV (induced hi (induced hφ W)) t := by
    rw [induced_induced, induced_induced]
    exact hZ
  have hc := eq_fellSelection_of_induced hi V hV (induced hφ W) t (induced hφ Z) hb
  exact hc.symm.trans (congrArg (induced hφ) ha)

end B0194
