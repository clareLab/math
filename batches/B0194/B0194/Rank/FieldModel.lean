module

public import B0194.Rank.FieldCompression
public import B0194.Rank.UnitaryApproximation

@[expose] public noncomputable section

namespace B0194

open Module Filter Topology
open scoped Classical

variable (k K : Type*) [Field k] [Field K]

theorem exists_fieldCompression [Algebra k K] (S : Finset Kˣ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (σ : K →+ Mat k d d), 0 < d ∧ σ 1 = 1 ∧
      ∀ a : K, ∀ b ∈ S, ((σ (a * b) - σ a * σ b).rank : ℝ) ≤ δ * d := by
  obtain ⟨n, hn, hl⟩ := exists_fieldWindow k K S hδ
  let V := fieldWindow k K S n
  let W := fieldWindow k K S (n + 1)
  let d := finrank k W
  let e := (finBasis k W).equivFun
  let u := W.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective u := W.subtype_injective.comp e.symm.injective
  obtain ⟨v, hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : LinearMap.range u = W := by
    rw [show u = W.subtype.comp e.symm.toLinearMap from rfl, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top, W.range_subtype]
  have hw : V ≤ W := fieldWindow_mono k K S n
  have hd : 0 < d := fieldWindow_pos k K S _ (Nat.succ_pos n)
  refine ⟨d, fieldCompression u v, hd, fieldCompression_one u v hv, ?_⟩
  intro a b hb
  have hm := fieldCompression_rank u v hv V (by rw [he]; exact hw) a b
    (by rw [he]; exact fieldWindow_mul k K S n b hb)
  have hf : (finrank k V : ℝ) ≤ d := by exact_mod_cast Submodule.finrank_mono hw
  change (d : ℝ) ≤ (1 + δ) * finrank k V at hl
  have hm' : ((fieldCompression u v (a * b) - fieldCompression u v a *
      fieldCompression u v b).rank : ℝ) + finrank k V ≤ d := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left hf hδ.le]

variable {k K} {I : Type*}

def IsFieldModel (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ i, K →+ Mat k (d i) (d i)) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i, σ i 1 = 1) ∧ ∀ a b,
    Tendsto (fun i => ((σ i (a * b) - σ i a * σ i b).rank : ℝ) / d i) ω (𝓝 0)

variable (k K)

theorem exists_fieldModel [Algebra k K] :
    ∃ (d : Finset Kˣ × ℕ → ℕ) (σ : ∀ i, K →+ Mat k (d i) (d i)),
      IsFieldModel (modelFilter Kˣ) d σ := by
  choose d σ hd ho hm using fun i : Finset Kˣ × ℕ =>
    exists_fieldCompression k K i.1 (show 0 < 1 / (i.2 + 1 : ℝ) by positivity)
  refine ⟨d, σ, hd, ho, ?_⟩
  intro a b
  by_cases hb : b = 0
  · subst b
    simp
  let u := Units.mk0 b hb
  refine modelFilter_limit (fun i => by positivity) {u} fun i hi => ?_
  exact (div_le_iff₀ (show (0 : ℝ) < d i by exact_mod_cast hd i)).mpr
    (hm i a u (hi (Finset.mem_singleton_self _)))

end B0194
