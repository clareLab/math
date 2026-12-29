module

public import B0187.Rank.UnitLift

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {k G : Type*} [Field k] [Group G] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

def unitMetric (f : G →* (RankUltraproduct k n ω)ˣ) (g h : G) : ℝ :=
  entryRank (quotientRank k n ω) ((f g).val - (f h).val)

theorem isRankMetric_of_unit_hom (hn : ∀ i, 0 < n i) (f : G →* (RankUltraproduct k n ω)ˣ)
    (hf : Function.Injective f) : IsRankMetric k G (unitMetric f) := by
  classical
  choose u hu using fun g => exists_unit_lift (f g)
  let θ : G → (i : ℕ) → GL (Fin (n i)) k := fun g => if g = 1 then 1 else u g
  have he (g : G) : projection k n ω (modelMatrix θ g) = (f g).val := by
    by_cases hg : g = 1
    · subst g
      have h1 : modelMatrix θ 1 = 1 := funext fun i => by simp [modelMatrix, θ]
      rw [h1, map_one, map_one, Units.val_one]
    · have hθ : θ g = u g := ite_eq_right hg
      rw [← hu]
      unfold modelMatrix
      rw [hθ]
      rfl
  have hh : modelMetric ω θ = unitMetric f := by
    funext g h
    rw [modelMetric, map_sub, he, he]
    rfl
  rw [← hh]
  refine isRankMetric_of_model θ hn (fun i => by simp [θ]) (fun g h => ?_) (fun g hg => ?_)
  · rw [← projection_eq_zero_iff, map_sub, map_mul, he, he, he, map_mul, Units.val_mul, sub_self]
  · rw [hh, unitMetric]
    refine lt_of_le_of_ne ((isSylvesterRank_quotientRank hn).entryRank_nonneg _) fun h => ?_
    exact hg (hf (Units.ext (sub_eq_zero.mp (isFaithful_quotientRank hn _ h.symm))))

end

end B0187
