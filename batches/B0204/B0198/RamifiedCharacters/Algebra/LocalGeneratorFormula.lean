module

public import B0198.RamifiedCharacters.Algebra.UnramifiedCorrection
public import B0198.RamifiedCharacters.Algebra.EndpointValues

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem cochain_zero_centre (q : Refinement V) (i j : Bits) (x y p : Coefficients V)
    (α : R) (h : j.a = true → 2 * α = 0) :
    cochain q i j x y p α = cochain q i j x y p 0 := by
  by_cases hj : j.a = true
  · exact cochain_centre q i j x y p ((h hj).trans (mul_zero _).symm)
  simp [cochain, central, bit, hj]

theorem LocalValues.skew (v : LocalValues k V) (q : Refinement V) {b lam t : Bool}
    {p m l : V} (hv : v.Prescribed b lam t p m l) :
    v.value q b (inertiaBasis k) (frobeniusBasis k) -
      v.value q b (frobeniusBasis k) (inertiaBasis k) =
        endpoint q b lam t p m l (v.J (frobeniusBasis k)) (v.α (frobeniusBasis k)) := by
  obtain ⟨sx, sy, ix, iy, cx, cy, hx⟩ := hv
  have hc : (v.a.i (frobeniusBasis k)).a = true → 2 * v.α (inertiaBasis k) = 0 := by
    rw [iy]
    intro h
    exact hx (Bool.and_eq_true _ _ |>.mp h).1
  have hz : transverse b (0 : V) = 0 := by cases b <;> rfl
  have ht (x : Coefficients V) : top q 0 x = 0 := by
    simp [top, pair, q.zero_left, q.zero_right]
  have hs (s : Bool) : sign s (0 : Coefficients V) = 0 := by cases s <;> simp [sign]
  unfold value localCochain
  rw [cochain_zero_centre q _ _ _ _ _ _ hc, lift_sub, lift_sub, lift_diff, lift_diff]
  simp only [lift, v.unramified, hz, add_zero, ht, SignedTranslation.act, hs,
    translate_zero, sub_zero, sx, sy, ix, iy, cx, cy, zero_sub]
  unfold endpoint transverse
  dsimp only
  abel

theorem local_generator_formula : Statements.LocalGeneratorFormula := by
  intro k V _ h4 q v b lam t p m l hv hq z x y
  refine ⟨v.corrected_cocycle h4 q hv hq, ?_⟩
  have e := endpoint_values q lam t p m l (v.J y) (v.α y) (by rw [hq, mul_zero])
  dsimp only [z, x, y]
  rw [v.skew q hv]
  cases b
  · exact e.1
  exact e.2

end B0198.RamifiedCharacters
