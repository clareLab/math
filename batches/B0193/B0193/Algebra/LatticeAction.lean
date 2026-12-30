module

public import B0193.Algebra.CommutingEndomorphisms
public import B0193.Algebra.UniformDifference

public section

namespace B0193

open MvPolynomial MvPowerSeries.WithPiTopology

theorem lattice_action : Statements.LatticeAction := by
  intro p d hp M _ _ _ _ _ _ _ _ ρ hc
  let v : Fin d → Fin d → PadicInt p := fun i => Pi.single i 1
  let T : Fin d → Module.End (PadicInt p) M := fun i => ρ (.ofAdd (v i)) - 1
  have ht : ∀ i j, Commute (T i) (T j) := by
    intro i j
    have h := (Commute.all (.ofAdd (v i)) (.ofAdd (v j))).map ρ
    exact (h.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  obtain ⟨μ, hC, hX⟩ := polynomial_module T ht
  let := μ
  let R := MvPolynomial (Fin d) (PadicInt p)
  have he (i : Fin d) (x : M) : (1 + X i : R) • x = ρ (.ofAdd (v i)) x := by
    rw [add_smul, one_smul, hX]
    change x + (ρ (.ofAdd (v i)) x - x) = _
    exact add_sub_cancel _ _
  have hn (i : Fin d) (n : ℕ) (x : M) :
      (1 + X i : R) ^ n • x = (ρ (.ofAdd (v i)) ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, he, ih, pow_succ']
      rfl
  have ha := (continuous_series_action (PadicInt p) (Fin d) M).mpr
  have hb : ∀ i : Fin d, Continuous fun x : M => (X i : R) • x := by
    intro i
    simp only [hX]
    exact (hc.comp (continuous_const.prodMk continuous_id)).sub continuous_id
  have hd : ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∀ i : Fin d, ∃ n : ℕ,
      ∀ x : M, (X i : R) ^ n • x ∈ U := by
    intro U ho i
    obtain ⟨n, hu⟩ := uniform_difference ρ hc (v i) U ho
    obtain ⟨e, he'⟩ := uniform_padic_exponent (p := p) U ho
    refine ⟨p ^ n * e, power_difference_mem hp.out (X i : R) n e U ?_ he'⟩
    intro x
    rw [sub_smul, hn, one_smul]
    exact hu x
  obtain ⟨ν, ⟨hs, hext⟩, hu⟩ :=
    ha ⟨by simp only [hC]; exact continuous_smul, hb, hd⟩
  refine ⟨ν, ⟨hs, ?_, ?_⟩, ?_⟩
  · intro a x
    simpa only [coe_C, hC] using hext (C a) x
  · intro i x
    have e : ((1 + X i : MvPolynomial (Fin d) (PadicInt p)) : Series p d) =
        1 + MvPowerSeries.X i := by rw [coe_add, coe_one, coe_X]
    rw [← e]
    exact (hext (1 + X i) x).trans (he i x)
  · intro τ hτ
    let := τ
    apply hu τ
    refine ⟨hτ.1, series_smul_of_generators ?_ ?_⟩
    · intro a x
      rw [hC, hτ.2.1]
    · intro i x
      have h := (hτ.2.2 i x).trans (he i x).symm
      rw [add_smul, one_smul, add_smul, one_smul] at h
      exact add_left_cancel h

end B0193
