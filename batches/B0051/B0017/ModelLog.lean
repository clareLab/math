module

public import B0017.ProjImages
import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E K : Type} [AddCommGroup E] [Field K] [Fintype K]
  {H : Label → AddSubgroup (W × E)} {v : Label → Triple K}

theorem proj_onto : Function.Surjective (proj (E := E)) := by
  intro u
  obtain ⟨w, hw⟩ := (show ∀ x : V, ∃ y : W, low y = x by decide +kernel) u
  exact ⟨(w, 0), hw⟩

theorem projImage_top : projImage (⊤ : AddSubgroup (W × E)) = ⊤ := by
  ext u
  obtain ⟨x, rfl⟩ := proj_onto (E := E) u
  exact iff_of_true ⟨x, AddSubgroup.mem_top _, rfl⟩ (AddSubgroup.mem_top _)

theorem corresponding (al : PlaneImages H) (full : PairImages H)
    (ok : Model (dependentLines H) v) (s : Finset Label) :
    ∃ k : ℕ, Nat.card ↥(projImage (s.inf H)) = 2^k ∧
      Nat.card ↥(s.inf (zeros v)) = Nat.card K ^ k := by
  rcases Nat.lt_trichotomy s.card 1 with empty | one | many
  · have eq : s = ∅ := card_eq_zero.mp (by omega)
    rw [eq, inf_empty, inf_empty, projImage_top, AddSubgroup.card_top, AddSubgroup.card_top]
    exact ⟨3, by simp [Nat.card_eq_fintype_card, V], by simp [Triple, pow_succ, mul_assoc]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp one
    refine ⟨2, ?_, by rw [inf_singleton, ok.one]⟩
    rw [inf_singleton]
    change Nat.card ↥(projImage (H i) : Set V) = _
    rw [al i, plane_size]
    rfl
  · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp many
    rw [projImage_card al full hi hj ne, ok.size hi hj ne]
    split
    · exact ⟨1, by simp, by simp⟩
    exact ⟨0, by simp, by simp⟩

def natLogb (p a : ℕ) := Real.log a / Real.log p

theorem natLogb_pow (a k : ℕ) (pos : 1 < a) : natLogb a (a^k) = k := by
  have lg := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast pos)
  rw [natLogb, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ lg.ne']

theorem model_log (al : PlaneImages H) (full : PairImages H)
    (ok : Model (dependentLines H) v) (s : Finset Label) :
    natLogb 2 (Nat.card ↥(projImage (s.inf H))) =
      natLogb (Nat.card K) (Nat.card ↥(s.inf (zeros v))) := by
  obtain ⟨k, left, right⟩ := corresponding al full ok s
  rw [left, right, natLogb_pow 2 k (by decide), natLogb_pow _ k (by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card)]

end
end B0017.Z4Cube
