module

public import B0193.Statements.Main

public section

namespace B0193

private theorem scale_valuation {p : ℕ} [Fact p.Prime] {a : PadicInt p} (ha : a ≠ 0)
    (z : PadicInt p) : ∃ t, t * a = (p : PadicInt p) ^ a.valuation * z := by
  let u := PadicInt.unitCoeff ha
  have he : a = ↑u * (p : PadicInt p) ^ a.valuation := PadicInt.unitCoeff_spec ha
  refine ⟨z * ↑u⁻¹, ?_⟩
  calc
    _ = z * ↑u⁻¹ * (↑u * (p : PadicInt p) ^ a.valuation) := congrArg (z * ↑u⁻¹ * ·) he
    _ = _ := by rw [← mul_assoc, mul_assoc z, Units.inv_mul, mul_one, mul_comm]

theorem plane_valuations : Statements.PlaneValuations := by
  intro p hp J hc x hx hn
  have scale (w : PadicPlane p) (hw : w ∈ J) (t : PadicInt p) :
      (Multiplicative.ofAdd (t * w.1.toAdd), Multiplicative.ofAdd (t * w.2.toAdd)) ∈ J := by
    have hu : Continuous (fun a : PadicInt p =>
        (Multiplicative.ofAdd (a * w.1.toAdd), Multiplicative.ofAdd (a * w.2.toAdd))) :=
      (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
    refine PadicInt.denseRange_natCast.induction_on t (hc.preimage hu) ?_
    intro n
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_nsmul, ofAdd_toAdd, ofAdd_toAdd]
    exact J.pow_mem hw n
  constructor
  · intro z
    obtain ⟨t, ht⟩ := scale_valuation hn z
    rw [← ht]
    exact ⟨_, scale x hx t⟩
  · intro y hy hd z
    have hv : ((1 : Multiplicative (PadicInt p)), Multiplicative.ofAdd (planeDet x y)) ∈ J := by
      have h := J.mul_mem (scale y hy x.1.toAdd) (scale x hx (-y.1.toAdd))
      simp only [Prod.mk_mul_mk, ← ofAdd_add, neg_mul, mul_comm y.1.toAdd x.1.toAdd,
        add_neg_cancel, ofAdd_zero, ← sub_eq_add_neg] at h
      exact h
    obtain ⟨t, ht⟩ := scale_valuation hd z
    rw [← ht]
    simpa only [toAdd_one, mul_zero, ofAdd_zero, toAdd_ofAdd] using scale _ hv t

end B0193
