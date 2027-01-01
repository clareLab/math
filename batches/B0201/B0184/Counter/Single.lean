module

public import B0184.Bound.Final
public import Mathlib.Logic.Equiv.Bool

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

def flippedErasure (ε : ℝ) : Table Bool Bool := fun z => erasure ε (z.1, !z.2)

theorem incidentMass_le_one {A : Type} [Fintype A] {P : Table A A} (hP : IsLaw P) (i : A) :
    incidentMass P i ≤ 1 := by
  rw [incidentMass_eq, ← hP.2]
  have hnot : (i, i) ∉ incidentCells P i := by
    simp [incidentCells, offDiagonal]
  rw [← sum_insert hnot]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hP.1 z

theorem card_incidentCells_le {A : Type} [Fintype A] (P : Table A A) (i : A) :
    (incidentCells P i).card ≤ (offDiagonal P).card :=
  card_le_card (filter_subset _ _)

theorem flippedErasure_ff (ε : ℝ) : flippedErasure ε (false, false) = (1 - ε) / 2 := rfl

theorem flippedErasure_ft (ε : ℝ) : flippedErasure ε (false, true) = ε := rfl

theorem flippedErasure_tf (ε : ℝ) : flippedErasure ε (true, false) = 0 := rfl

theorem flippedErasure_tt (ε : ℝ) : flippedErasure ε (true, true) = (1 - ε) / 2 := rfl

theorem offDiagonal_flippedErasure {ε : ℝ} (h0 : 0 < ε) :
    offDiagonal (flippedErasure ε) = {(false, true)} := by
  ext z
  rw [mem_offDiagonal, mem_singleton]
  rcases z with ⟨_ | _, _ | _⟩ <;>
    simp [flippedErasure_ff, flippedErasure_ft, flippedErasure_tf, flippedErasure_tt, h0]

theorem erasure_single_bound {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    erasureDeficit ε 1 ≤ ε * (13 + log (1 + logScale ε)) := by
  have hP := isLaw_erasure h0.le h1.le
  have hQ : ∀ z, flippedErasure ε z = erasure ε ((Equiv.refl Bool).symm z.1,
      (Equiv.boolNot).symm z.2) := fun z => rfl
  have hQlaw : IsLaw (flippedErasure ε) :=
    isLaw_congr (Equiv.refl Bool) Equiv.boolNot hQ hP
  have hdiag : ∀ i, 0 < flippedErasure ε (i, i) := by
    intro i
    rcases i with _ | _ <;> simp [flippedErasure_ff, flippedErasure_tt] <;> linarith
  have hdeg : ∀ i, offDiagonalDegree (flippedErasure ε) i ≤ 1 := by
    intro i
    rw [offDiagonalDegree_eq]
    refine le_trans (card_incidentCells_le _ i) ?_
    rw [offDiagonal_flippedErasure h0, card_singleton]
  have hbound : ∀ r : Extension (erasure ε),
      r.ingletonDeficit ≤ ε * (13 + log (1 + logScale ε)) := by
    intro r
    set r' := r.map (Equiv.refl Bool) Equiv.boolNot hQ
    have hb := incident_degree_bound (flippedErasure ε) hQlaw hdiag 1 le_rfl hdeg r'
      (fun _ => 1 / ε) (fun z hz => by
        rw [offDiagonal_flippedErasure h0, mem_singleton] at hz
        subst hz
        have e : flippedErasure ε (false, true) = ε := rfl
        rw [e, one_div_mul_cancel h0.ne']
        exact max_le (incidentMass_le_one hQlaw _) (incidentMass_le_one hQlaw _))
    rw [offDiagonal_flippedErasure h0, sum_singleton, sum_singleton] at hb
    have e : flippedErasure ε (false, true) = ε := rfl
    rw [e, Nat.cast_one, Real.log_one, add_zero] at hb
    have hmin : min (r'.condInfoAt (false, true)) (4 + log (1 + log (1 / ε))) ≤
        4 + log (1 + log (1 / ε)) := min_le_right _ _
    have hdef : r'.ingletonDeficit = r.ingletonDeficit := by
      unfold Extension.ingletonDeficit
      rw [r.map_costT]
      congr 1
      exact mutualInfo_comp (φ := id) (ψ := not) r.isLaw.1 r.X r.Y Function.injective_id
        Bool.not_injective
    rw [hdef] at hb
    have := mul_le_mul_of_nonneg_left hmin h0.le
    unfold logScale
    linarith
  have hT : M (erasure ε) - ε * (13 + log (1 + logScale ε)) ≤ T (erasure ε) := by
    have := nonempty_extension hP
    refine le_T fun r => ?_
    have h := hbound r
    have hm := r.mutualInfo_source hP
    unfold Extension.ingletonDeficit at h
    linarith
  unfold erasureDeficit deficitRate rate
  rw [T_power_one, Nat.cast_one, div_one]
  linarith

end B0184
