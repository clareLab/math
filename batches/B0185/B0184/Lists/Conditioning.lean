module

public import B0184.Lists.Deficit
public import B0184.Lists.Flagged

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace PositionLists

variable {m : ℕ} (g : PositionLists m) {p : ℝ}

variable {ε : ℝ}

def lowMass (ε : ℝ) (m : ℕ) := (1 - ε) ^ m + oneErasureProb ε m

theorem errorShare_eq (hm : 0 < m) (h0 : 0 < ε) (h1 : ε < 1) :
    lowMass ε m * errorShare ε m = oneErasureProb ε m := by
  have ha : 0 < 1 - ε := sub_pos.mpr h1
  have hpos : 0 < (1 - ε) / (2 * ε) + (1 - ε) / (2 * ε) + (m : ℝ) := by positivity
  have he : (1 - ε) ^ m = (1 - ε) ^ (m - 1) * (1 - ε) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  unfold lowMass errorShare odds oneErasureProb
  rw [he, two_mul]
  field_simp
  ring

theorem errorShare_mem (hm : 0 < m) (h0 : 0 < ε) (h1 : ε < 1) :
    errorShare ε m ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha : 0 < 1 - ε := sub_pos.mpr h1
  have hb : 0 < odds ε := by unfold odds; positivity
  unfold errorShare
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem lowMass_pos (h0 : 0 < ε) (h1 : ε < 1) (m : ℕ) : 0 < lowMass ε m := by
  have ha : 0 < 1 - ε := sub_pos.mpr h1
  unfold lowMass oneErasureProb
  positivity

theorem restricted_cell (hm : 0 < m) (h0 : 0 < ε) (h1 : ε < 1) (hp : p ^ 2 = errorShare ε m)
    (z : Bits m × Bits m) :
    lowMass ε m * law (g.flagWeight p) (fun w => (g.u w, complement (g.v w))) z =
      if erasureCount z ≤ 1 then power (erasure ε) m z else 0 := by
  obtain ⟨x, y⟩ := z
  let f : Bool × g.Ω × Bits m → Bits m × Bits m := fun w =>
    (w.2.2, complement (if w.1 then flipAt w.2.2 (g.S w.2.1) else w.2.2))
  change lowMass ε m * law (g.flagWeight p) (fun w => f (g.directed w, w.2.2)) (x, y) = _
  rw [g.law_directed p f, law_binaryMix, hp, mul_add, ← mul_assoc, errorShare_eq hm h0 h1,
    ← mul_assoc, show lowMass ε m * (1 - errorShare ε m) = (1 - ε) ^ m by
      rw [mul_sub, mul_one, errorShare_eq hm h0 h1, lowMass]; ring]
  have e : law (parityWeight g false) (fun z => f (false, z)) (x, y) =
      if y = complement x then 1 / (2 : ℝ) ^ m else 0 := by
    rw [parityWeight_false]
    change law (prodWeight g.μ (uniformKernel m ()))
      (fun z => (z.2, complement z.2)) (x, y) = _
    rw [law_prodWeight_snd g.isLaw (fun u => (u, complement u))]
    exact law_uniform_complement _ _ _
  rw [e, ← law_smul_weight]
  change law (fun z => oneErasureProb ε m * parityWeight g true z)
    (fun z => (z.2, partner z.2 (g.S z.1))) (x, y) + _ = _
  rw [law_block_left g ε hm, ← erasureCount_eq_one_iff]
  by_cases hy : y = complement x
  · subst y
    simp [erasureCount_complement, power_complement, div_eq_mul_inv, mul_pow]
  rw [ite_eq_right hy, mul_zero, add_zero]
  split_ifs with he hc hc
  · rfl
  · omega
  · exact (power_of_erasureCount_zero ε (by omega) hy).symm
  · rfl

theorem law_conditional (hm : 0 < m) (h0 : 0 < ε) (h1 : ε < 1) (hp : p ^ 2 = errorShare ε m)
    (h : p ∈ Set.Icc (0 : ℝ) 1) :
    law (g.flagWeight p) (fun w => (g.u w, complement (g.v w))) = atMostOneErasure ε m := by
  have hs := congrArg (fun f : Bits m × Bits m → ℝ => ∑ z, f z)
    (funext (g.restricted_cell hm h0 h1 hp))
  change (∑ z, lowMass ε m * law (g.flagWeight p) (fun w => (g.u w, complement (g.v w))) z) =
    ∑ z, (if erasureCount z ≤ 1 then power (erasure ε) m z else 0) at hs
  rw [← mul_sum, law_sum, (g.isLaw_flagWeight h).2, mul_one, ← sum_filter] at hs
  have e : prob (power (erasure ε) m) (fun z => erasureCount z ≤ 1) = lowMass ε m := by
    rw [prob, hs]
    congr 1
    ext z
    simp
  funext z
  change _ = condLaw (power (erasure ε) m) (fun z => erasureCount z ≤ 1) z
  rw [condLaw, e]
  have hz := congrArg (fun x => x / lowMass ε m) (g.restricted_cell hm h0 h1 hp z)
  by_cases hc : erasureCount z ≤ 1 <;>
    simpa [hc, mul_div_cancel_left₀ _ (lowMass_pos h0 h1 m).ne'] using hz

end PositionLists

end B0184
