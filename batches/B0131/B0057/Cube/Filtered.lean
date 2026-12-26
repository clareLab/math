module

public import B0057.Cube.Mobius
public import B0057.Circle.Distance
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0057

open Finset
open scoped BigOperators Classical

variable {X : Type*} [AddCommGroup X]

def alternatingSum {s : ℕ} (Θ : X → UnitAddCircle) (c : Finset (Fin s) → X) : UnitAddCircle :=
  ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) • Θ (c S)

def cubeVertex {s : ℕ} (κ : Finset (Fin s) → X) (S : Finset (Fin s)) : X :=
  ∑ I ∈ S.powerset, κ I

abbrev CubeParameter (F : ℕ → AddSubgroup X) (s : ℕ) : Type _ :=
  (I : Finset (Fin s)) → F I.card

noncomputable def cubeDeviation [Fintype X] (F : ℕ → AddSubgroup X) (s : ℕ)
    (Θ : X → UnitAddCircle) : ℝ :=
  𝔼 κ : CubeParameter F s,
    ‖(AddCircle.toCircle (alternatingSum Θ (cubeVertex fun I => (κ I : X))) : ℂ) - 1‖

theorem cubeDeviation_nonneg [Fintype X] (F : ℕ → AddSubgroup X) (s : ℕ) (Θ : X → UnitAddCircle) :
    0 ≤ cubeDeviation F s Θ :=
  Finset.expect_nonneg fun _ _ => norm_nonneg _

theorem expect_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (i₀ : ι) {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (g : β i₀ → M) : 𝔼 f : (∀ i, β i), g (f i₀) = 𝔼 b, g b := by
  rw [← Fintype.expect_equiv (Equiv.piSplitAt i₀ β).symm (fun q => g q.1) _
    (fun q => by simp [Equiv.piSplitAt]), expect_prod_type]
  exact Finset.expect_congr rfl fun b _ => Fintype.expect_const (g b)

theorem expect_cubeParameter_empty [Fintype X] (F : ℕ → AddSubgroup X) (hF0 : F 0 = ⊤) {s : ℕ}
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (g : X → M) :
    𝔼 κ : CubeParameter F s, g (κ ∅ : X) = 𝔼 w, g w := by
  rw [expect_pi_apply (β := fun I : Finset (Fin s) => F I.card) ∅ (fun a => g (a : X))]
  have hmem : ∀ w : X, w ∈ F (∅ : Finset (Fin s)).card := fun w => by
    rw [card_empty, hF0]
    exact AddSubgroup.mem_top w
  exact Fintype.expect_bijective (fun a : F (∅ : Finset (Fin s)).card => (a : X))
    ⟨Subtype.val_injective, fun w => ⟨⟨w, hmem w⟩, rfl⟩⟩ _ _ fun _ => rfl

theorem sum_powerset_filter_subset_neg_one {s : ℕ} (S J : Finset (Fin s)) :
    ∑ I ∈ S.powerset.filter (· ⊆ J), ((-1 : ℤ) ^ I.card) = if S ∩ J = ∅ then 1 else 0 := by
  have h : S.powerset.filter (· ⊆ J) = (S ∩ J).powerset := by
    ext I
    simp [subset_inter_iff]
  rw [h, sum_powerset_neg_one_pow_card]

theorem cubeVertex_add_correction {s : ℕ} (κ u : Finset (Fin s) → X) (η S : Finset (Fin s)) :
    ∑ I ∈ S.powerset, (κ I + ((-1 : ℤ) ^ I.card) • ∑ J ∈ η.powerset.filter (I ⊆ ·), u J) =
      cubeVertex κ S + ∑ J ∈ (η \ S).powerset, u J := by
  rw [sum_add_distrib, cubeVertex]
  congr 1
  simp only [smul_sum]
  rw [sum_comm' (t' := η.powerset) (s' := fun J => S.powerset.filter (· ⊆ J))]
  · have h1 : ∀ J ∈ η.powerset, ∑ I ∈ S.powerset.filter (· ⊆ J), ((-1 : ℤ) ^ I.card) • u J =
        if S ∩ J = ∅ then u J else 0 := by
      intro J _
      rw [← sum_smul, sum_powerset_filter_subset_neg_one]
      split_ifs <;> simp
    rw [sum_congr rfl h1, ← sum_filter]
    congr 1
    ext J
    simp only [mem_filter, mem_powerset, subset_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, disjoint_iff_inter_eq_empty.2 (by rw [inter_comm]; exact h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [inter_comm]; exact disjoint_iff_inter_eq_empty.1 h2⟩
  · intro I J
    simp only [mem_powerset, mem_filter]
    tauto

theorem expect_norm_le_cubeDeviation [Fintype X] (F : ℕ → AddSubgroup X) (hF : Antitone F)
    (hF0 : F 0 = ⊤) {s : ℕ} (Θ : X → UnitAddCircle) (u : X → Finset (Fin s) → X)
    (hu : ∀ w I, u w I ∈ F I.card)
    (hc : ∀ η : Finset (Fin s), Function.Injective fun w => w + ∑ J ∈ η.powerset, u w J) :
    𝔼 w, ‖(AddCircle.toCircle (alternatingSum Θ fun S => w + ∑ J ∈ S.powerset, u w J) : ℂ) -
      1‖ ≤ 2 ^ s * cubeDeviation F s Θ := by
  set c : X → Finset (Fin s) → X := fun w S => w + ∑ J ∈ S.powerset, u w J with hcdef
  rw [← expect_cubeParameter_empty F hF0
    (fun w => ‖(AddCircle.toCircle (alternatingSum Θ (c w)) : ℂ) - 1‖)]
  let T : Finset (Fin s) → CubeParameter F s → CubeParameter F s := fun η κ I =>
    ⟨(κ I : X) + ((-1 : ℤ) ^ I.card) • ∑ J ∈ η.powerset.filter (I ⊆ ·), u (κ ∅ : X) J,
      AddSubgroup.add_mem _ (κ I).2 (AddSubgroup.zsmul_mem _ (AddSubgroup.sum_mem _
        fun J hJ => hF (card_le_card (mem_filter.1 hJ).2) (hu _ J)) _)⟩
  have hT0 : ∀ η κ, ((T η κ ∅ : F _) : X) = c (κ ∅ : X) η := by
    intro η κ
    simp only [T, card_empty, pow_zero, one_smul, hcdef]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext J
    simp
  have hTinj : ∀ η, Function.Injective (T η) := by
    intro η κ κ' h
    have h0 : (κ ∅ : X) = κ' ∅ := hc η (by
      have := congrArg (fun κ => ((κ ∅ : F _) : X)) h
      simp only [hT0] at this
      exact this)
    funext I
    apply Subtype.ext
    have := congrArg (fun κ => ((κ I : F _) : X)) h
    simp only [T, h0] at this
    exact add_right_cancel this
  have hTv : ∀ η κ S, cubeVertex (fun I => ((T η κ I : F _) : X)) S =
      c (κ ∅ : X) (η \ S) + cubeVertex (fun I => (κ I : X)) S - κ ∅ := by
    intro η κ S
    simp only [cubeVertex, T]
    rw [cubeVertex_add_correction (fun I => (κ I : X)) (u (κ ∅ : X)) η S]
    simp only [hcdef, cubeVertex]
    abel
  have hstep : ∀ κ : CubeParameter F s,
      ‖(AddCircle.toCircle (alternatingSum Θ (c (κ ∅ : X))) : ℂ) - 1‖ ≤
        ∑ η : Finset (Fin s), ‖(AddCircle.toCircle (alternatingSum Θ
          (cubeVertex fun I => ((T η κ I : F _) : X))) : ℂ) - 1‖ := by
    intro κ
    have hid := sum_sum_sdiff (fun A S => Θ (c (κ ∅ : X) A + cubeVertex (fun I => (κ I : X)) S -
      κ ∅))
    have hv0 : ∀ η, c (κ ∅ : X) η + cubeVertex (fun I => (κ I : X)) ∅ - κ ∅ = c (κ ∅ : X) η := by
      intro η
      simp [cubeVertex]
    simp only [hv0] at hid
    have hl : alternatingSum Θ (c (κ ∅ : X)) = ∑ η : Finset (Fin s), ((-1 : ℤ) ^ η.card) •
        alternatingSum Θ (cubeVertex fun I => ((T η κ I : F _) : X)) := by
      rw [alternatingSum, ← hid]
      refine sum_congr rfl fun η _ => ?_
      congr 1
      rw [alternatingSum]
      refine sum_congr rfl fun S _ => ?_
      rw [hTv]
    rw [hl]
    exact norm_toCircle_sum_sign_sub_one_le _ _ _
  calc 𝔼 κ : CubeParameter F s, ‖(AddCircle.toCircle (alternatingSum Θ (c (κ ∅ : X))) : ℂ) - 1‖
      ≤ 𝔼 κ : CubeParameter F s, ∑ η : Finset (Fin s), ‖(AddCircle.toCircle (alternatingSum Θ
          (cubeVertex fun I => ((T η κ I : F _) : X))) : ℂ) - 1‖ :=
        Finset.expect_le_expect fun κ _ => hstep κ
    _ = ∑ η : Finset (Fin s), cubeDeviation F s Θ := by
        rw [Finset.expect_sum_comm]
        refine sum_congr rfl fun η _ => ?_
        exact Fintype.expect_bijective (T η) (Finite.injective_iff_bijective.1 (hTinj η)) _ _
          fun _ => rfl
    _ = 2 ^ s * cubeDeviation F s Θ := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end B0057
