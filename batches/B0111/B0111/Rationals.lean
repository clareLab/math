module

public import B0111.ZeroFree
public import B0111.ZerosOffLine

@[expose] public section

noncomputable section

namespace B0111

theorem deep_riemann_hypothesis_fails_over_rationals :
    Statements.DeepRiemannHypothesisFailsOverRationals := by
  obtain ⟨M, hM, hprim, G, g, hdeg, hfe, hsum, hzeros⟩ :=
    exists_diagonal_unitary_with_zeros_off_line
  refine ⟨M, hM, hprim, G, g, hdeg, hfe, hsum, fun r C hC hlim => ?_⟩
  obtain ⟨ρ, hρ⟩ := (hzeros (1 / 2) (by norm_num)).nonempty
  exact ne_zero_of_tendsto_log_cpow_mul_primeCentralPartialProduct 5 M g
    (fun p hp => (hM p hp).1) hfe.1.differentiableOn (fun s hs => by simpa using hfe.2.2.1 s hs)
    r C hC hlim ρ hρ.2.1 hρ.1

end B0111
