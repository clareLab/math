module

public import B0194.Rank.TwistedLattice
public import B0194.Rank.LocalTreeApproximation

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {ι G H : Type u} [Fintype ι] [Group G] [Group H]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}

theorem twists_of_local_virtuallyLocallyIndicable
    (hl : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Twists π := by
  apply twists_of_local
  intro S
  obtain ⟨L, hs, hv⟩ := hl S
  exact ⟨L, hs, hv.twists _⟩

namespace PPSubspace

variable {i : H →* G} (hi : Function.Injective i) (h : Twists π)
  (hiπ : Twists (π.comp i)) (W : InvariantSubspace (ι × Fin d) H) (t : ℝ)

def twistObjective (W : InvariantSubspace (ι × Fin d) G) (t : ℝ) :=
  objective length (twistedOverlap h W) t

theorem twistObjective_induced (X : PPSubspace ι H) :
    twistObjective h (induced hi W) t ⟨induced hi X.1, X.2.induce hi⟩ =
      twistObjective hiπ W t X := by
  unfold twistObjective objective length
  rw [twistedOverlap_induced h hi hiπ, dim_induced]

theorem twistObjective_congr {σ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}
    (hs : Twists σ) (he : π = σ) (Z : InvariantSubspace (ι × Fin d) G)
    (X : PPSubspace ι G) : twistObjective h Z t X = twistObjective hs Z t X := by
  subst σ
  rfl

theorem twistedSelection_of_induced (Z : PPSubspace ι H)
    (he : induced hi Z.1 = (twistedSelection h (induced hi W) t).1) :
    twistedSelection hiπ W t = Z := by
  let X := twistedSelection hiπ W t
  let f : PPSubspace ι H → PPSubspace ι G := fun Y => ⟨induced hi Y.1, Y.2.induce hi⟩
  have he' : f Z = twistedSelection h (induced hi W) t := Subtype.ext he
  have hl (Y : PPSubspace ι H) : twistObjective h (induced hi W) t (f Y) =
      twistObjective hiπ W t Y := twistObjective_induced hi h hiπ W t Y
  have hmax : twistObjective hiπ W t Z ≤ twistObjective hiπ W t X :=
    (twistedSelectionProblem hiπ W).objective_le_greatestMaximizer t _
  have hu : f X ≤ f Z := by
    rw [he']
    apply (twistedSelectionProblem h (induced hi W)).le_greatestMaximizer
    intro Y
    refine ((twistedSelectionProblem h (induced hi W)).objective_le_greatestMaximizer t Y).trans ?_
    change twistObjective h (induced hi W) t (twistedSelection h (induced hi W) t) ≤
      twistObjective h (induced hi W) t (f X)
    rw [← he', hl, hl]
    exact hmax
  refine le_antisymm (le_of_induced_le hi (show induced hi X.1 ≤ induced hi Z.1 from hu)) ?_
  apply (twistedSelectionProblem hiπ W).le_greatestMaximizer
  intro Y
  change twistObjective hiπ W t Y ≤ twistObjective hiπ W t Z
  rw [← hl, ← hl, he']
  exact (twistedSelectionProblem h _).objective_le_greatestMaximizer _ _

theorem twistedSelection_fixed {ψ : G →* G} (hψ : Function.Injective ψ)
    (he : ψ.comp i = i) (hp : π.comp ψ = π) :
    induced hψ (twistedSelection h (induced hi W) t).1 =
      (twistedSelection h (induced hi W) t).1 := by
  let X := twistedSelection h (induced hi W) t
  have hw : induced hψ (induced hi W) = induced hi W :=
    (induced_induced hi hψ W).trans (induced_congr _ _ he W)
  refine eq_of_le_of_dim_le _ _ ?_ (dim_induced hψ _).ge
  have hs : Twists (π.comp ψ) := hp.symm ▸ h
  have ht := twistObjective_induced hψ h hs (induced hi W) t X
  rw [hw, twistObjective_congr hs t h hp] at ht
  change (⟨induced hψ X.1, X.2.induce hψ⟩ : PPSubspace ι G) ≤ X
  exact (twistedSelectionProblem h _).le_greatestMaximizer t _ fun Y =>
    ((twistedSelectionProblem h _).objective_le_greatestMaximizer t Y).trans ht.ge

end PPSubspace

end B0194
