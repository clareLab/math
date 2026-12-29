module

public import B0181.Flock.Projection
public import B0178.Representation.Frame

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {a b : α → ℤ} {M : Matroid α}
  {o d u v x : α}

theorem projectionRank_le_two (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    (hx : ¬ M.Indep {u, v, x}) (c : α → ℤ) :
    projectionRank V c {u, v, x} ≤ 2 := by
  apply projectionRank_le_of_isBase hV hM _ c
  intro B hB
  let J : Finset α := {u, v, x}
  have hlt : B ∩ J ⊂ J := by
    refine ⟨Finset.inter_subset_right, fun h => hx (hB.indep.subset ?_)⟩
    have hs : J ⊆ B := h.trans Finset.inter_subset_left
    simpa [J] using (Finset.coe_subset.mpr hs)
  have hc : J.card ≤ 3 := by
    have h₁ := Finset.card_insert_le u ({v, x} : Finset α)
    have h₂ := Finset.card_insert_le v ({x} : Finset α)
    unfold J
    rw [Finset.card_singleton] at h₂
    omega
  change (B ∩ J).card ≤ 2
  exact Nat.le_of_lt_succ ((Finset.card_lt_card hlt).trans_le hc)

theorem projectionRank_two_le (hV : IsFlock K r V) (huv : u ≠ v)
    (h : Function.Bijective (restrictTo (V a) {o, u, v})) (x : α) :
    2 ≤ projectionRank V a {u, v, x} := by
  have hb : Function.Bijective (restrictTo (V a) ↑({o, u, v} : Finset α)) := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact h
  have hs : ({u, v} : Finset α) ⊆ {o, u, v} ∩ {u, v, x} := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp
  exact (Finset.card_pair huv).symm.le.trans
    ((Finset.card_le_card hs).trans (card_inter_le_projectionRank hV hb _))

omit [Fintype α] [DecidableEq α] in
theorem rowSpace_line_apply {f : α → Fin 3 → K} (hu : f u = ![0, 1, 0])
    (hv : f v = ![0, 0, 1]) (hx : f x 0 = 0) {w : α → K} (hw : w ∈ rowSpace f) :
    w x = w u * f x 1 + w v * f x 2 := by
  obtain ⟨c, rfl⟩ := hw
  simp [mulVecLin_of_apply, dotProduct, Fin.sum_univ_succ, hu, hv, hx]

theorem line_apply_eq (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    (hx : ¬ M.Indep {u, v, x}) (huv : u ≠ v)
    (ha : Function.Bijective (restrictTo (V a) {o, u, v}))
    (hb : Function.Bijective (restrictTo (V b) {d, u, v}))
    (hu : a u = b u) (hv : a v = b v) (he : a x = b x)
    {s t s' t' : K} (fa : ∀ w ∈ V a, w x = w u * s + w v * t)
    (fb : ∀ w ∈ V b, w x = w u * s' + w v * t') : s = s' ∧ t = t' := by
  let J : Finset α := {u, v, x}
  have hJ : ∀ i ∈ J, a i = b i := by
    intro i hi
    simp [J] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have H := map_coordinateProjection_eq_of_maximal hV hJ (projectionRank_le_two hV hM hx)
    (projectionRank_two_le hV huv ha x) (projectionRank_two_le hV huv hb x)
  have h (y z : K) : y * s + z * t = y * s' + z * t' := by
    obtain ⟨w, hw⟩ := ha.2 fun j => if j.val = u then y else z
    have hw₁ : (w : α → K) u = y := by simpa using! congrFun hw ⟨u, by simp⟩
    have hw₂ : (w : α → K) v = z := by
      simpa [huv.symm] using! congrFun hw ⟨v, by simp⟩
    have hm : coordinateProjection K J w ∈ (V b).map (coordinateProjection K J) := by
      rw [← H]
      exact ⟨_, w.property, rfl⟩
    obtain ⟨q, hq, hqw⟩ := hm
    have heq (i : α) (hi : i ∈ J) : q i = (w : α → K) i := by
      simpa [coordinateProjection_apply, hi] using congrFun hqw i
    have h₁ := fa _ w.property
    have h₂ := fb q hq
    rw [heq x (by simp [J]), heq u (by simp [J]), heq v (by simp [J])] at h₂
    rw [← hw₁, ← hw₂]
    exact h₁.symm.trans h₂
  exact ⟨by simpa using h 1 0, by simpa using h 0 1⟩

end B0181
