module

public import B0194.Rank.TwistedSubspace

@[expose] public noncomputable section

namespace B0194.PPSubspace

open InvariantSubspace

universe u

variable {ι κ : Type u} [Fintype ι] [Fintype κ] {G H : Type*} [Group G] [Group H]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ} (h : Twists π)

def twisted (X : PPSubspace ι G) : InvariantSubspace (ι × Fin d) G :=
  (X.2.exists_twistedSubspace h).choose

theorem isTwisted (X : PPSubspace ι G) : IsTwistedSubspace π X.1 (twisted h X) :=
  (X.2.exists_twistedSubspace h).choose_spec

theorem dim_twisted (X : PPSubspace ι G) : dim (twisted h X) = d * dim X.1 :=
  (isTwisted h X).dimension h

theorem twisted_mono : Monotone (twisted (ι := ι) h) :=
  fun X Y he => (isTwisted h X).mono (isTwisted h Y) h he

theorem twisted_inf (X Y : PPSubspace ι G) :
    twisted h (X ⊓ Y) = twisted h X ⊓ twisted h Y := by
  apply eq_of_le_of_dim_le _ _ (le_inf (twisted_mono h inf_le_left) (twisted_mono h inf_le_right))
  have he := (isTwisted h X).distance (isTwisted h Y) h
  rw [dimDist, dimDist, dim_twisted, dim_twisted] at he
  rw [dim_twisted, coe_inf]
  linarith

theorem twisted_sup (X Y : PPSubspace ι G) :
    twisted h (X ⊔ Y) = twisted h X ⊔ twisted h Y := by
  symm
  apply eq_of_le_of_dim_le _ _ (sup_le (twisted_mono h le_sup_left) (twisted_mono h le_sup_right))
  have he := isDimension.modular (twisted h X) (twisted h Y)
  rw [← twisted_inf, dim_twisted, coe_inf, dim_twisted, dim_twisted] at he
  rw [dim_twisted, coe_sup]
  linarith [congrArg ((d : ℝ) * ·) (isDimension.modular X.1 Y.1)]

theorem twisted_bot : twisted (ι := ι) h ⊥ = ⊥ := by
  symm
  apply eq_of_le_of_dim_le _ _ bot_le
  rw [dim_twisted, coe_bot, dim, dim, val_bot, val_bot, vnDim_bot, vnDim_bot, mul_zero]

theorem twisted_top : twisted (ι := ι) h ⊤ = ⊤ := by
  apply eq_of_le_of_dim_le _ _ le_top
  rw [dim_twisted, coe_top, dim, dim, val_top, val_top, vnDim_top, vnDim_top,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]

def twistedOverlap (W : InvariantSubspace (ι × Fin d) G) (X : PPSubspace ι G) : ℝ :=
  dim (W ⊓ twisted h X) / d

theorem twistedSelectionProblem (W : InvariantSubspace (ι × Fin d) G) :
    IsSelectionProblem length (twistedOverlap h W) where
  dimension := dimension
  mono _ _ hle := div_le_div_of_nonneg_right
    (isDimension.mono (inf_le_inf_left W (twisted_mono h hle))) (by positivity)
  supermodular X Y := by
    unfold twistedOverlap
    rw [twisted_sup, twisted_inf, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right
      ((isDimension.isSelectionProblem_inf W).supermodular _ _) (by positivity)
  sub_le X Y hle := by
    unfold twistedOverlap
    rw [← sub_div]
    by_cases hd : d = 0
    · rw [show (d : ℝ) = 0 by simp [hd], div_zero]
      exact sub_nonneg.mpr (dimension.mono hle)
    have he := (isDimension.isSelectionProblem_inf W).sub_le _ _ (twisted_mono h hle)
    rw [dim_twisted, dim_twisted] at he
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d), mul_comm, mul_sub]
    exact he

def twistedSelection (W : InvariantSubspace (ι × Fin d) G) (t : ℝ) : PPSubspace ι G :=
  (twistedSelectionProblem h W).greatestMaximizer t

theorem twistedOverlap_induced {i : H →* G} (hi : Function.Injective i)
    (hiπ : Twists (π.comp i)) (W : InvariantSubspace (ι × Fin d) H) (X : PPSubspace ι H) :
    twistedOverlap h (induced hi W) ⟨induced hi X.1, X.2.induce hi⟩ =
      twistedOverlap hiπ W X := by
  have he := ((isTwisted hiπ X).induce (π := π) hi).unique
    (isTwisted h ⟨induced hi X.1, X.2.induce hi⟩) h
  rw [twistedOverlap, ← he, ← induced_inf, dim_induced]
  rfl

end B0194.PPSubspace
