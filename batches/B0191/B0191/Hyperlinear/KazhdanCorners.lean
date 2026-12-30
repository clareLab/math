module

public import B0191.Hyperlinear.ExpandingCorners

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups

variable {G : Type} [Group G]

theorem UnitaryModel.eventually_expanding_corners (U : UnitaryModel G)
    (S : Finset G) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    let κ := Q.kazhdanConstant ^ 2 / (4 * S.card)
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      HasExpandingCorners S (U.unitary n) (κ / 4096) ε B := by
  let κ := Q.kazhdanConstant ^ 2 / (4 * S.card)
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  have hk : 0 < κ := by
    have := Q.positive
    unfold κ
    positivity
  let E (t : ℝ) := Real.sqrt 34 * t
  let D (t : ℝ) := 4096 * (4 * E t + 2 * κ * (17 * t) +
    18 * (1 + 5 * κ) * t ^ 6) / κ
  let F (t : ℝ) := 2 * E t + 2 * D t
  let H (t : ℝ) := 4 * (D t + 34 * t +
    (1024 * Real.sqrt (76 * t ^ 7) / κ + 16384 * t ^ 7) + 64 * t ^ 2)
  have hf : Continuous F := by unfold F D E; fun_prop
  have hh : Continuous H := by unfold H D E; fun_prop
  have hf' : F 0 < ε := by simpa [F, D, E]
  have hh' : H 0 < ε := by simpa [H, D, E]
  have h₁ := (hf.continuousAt.eventually (gt_mem_nhds hf')).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h₂ := (hh.continuousAt.eventually (gt_mem_nhds hh')).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h₀, ht₁, ht₂⟩ := (hpos.and (h₁.and h₂)).exists
  have ht : 0 < t := h₀
  refine ⟨1 / t, by positivity, ?_⟩
  filter_upwards [U.eventually_projection_sequence S hs Q hq
    (show 0 < t ^ 7 by positivity)] with n hn
  obtain ⟨r, L, hr, hr', hb, h, hm, hu, hv⟩ := hn
  refine h.expanding_corners (U.positive n) hr hr' hk
    (show 0 < 1 / t ^ 2 by positivity) ht hb hm hu hv (E := E t) (D := D t) ?_ ?_ ht₁.le ?_
  · rw [show 1 / t ^ 2 / t * (34 * t ^ 7) = 34 * (t ^ 2) ^ 2 by field_simp,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 34), Real.sqrt_sq (by positivity)]
    unfold E
    exact le_of_eq (by field_simp)
  · unfold D
    rw [show 17 / (1 / t ^ 2 * t) = 17 * t by field_simp,
      show t ^ 7 / t = t ^ 6 by field_simp]
  · rw [show 64 / (1 / t ^ 2) = 64 * t ^ 2 by field_simp]
    exact ht₂.le

end

end B0191
