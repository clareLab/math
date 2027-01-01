module

public import B0207.Main.CentralMaps
public import B0207.Main.Divergence

@[expose] public section

namespace B0207

open Filter Statements

theorem eventually_not_ballEmbedsWith_blockSequence {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}
    (hD : Tendsto Dk atTop atTop) :
    ∀ D : ℝ, ∀ᶠ N in atTop, ¬ BallEmbedsWith (lp (blockSequence Nk Dk).E 2) N D := by
  refine eventually_not_ballEmbedsWith_of_centralLOneMaps _ fun L₀ hL₀ hX => ?_
  obtain ⟨S, -⟩ := exists_tailSystem hL₀ hX
  exact S.exists_centralLOneMaps hD

theorem slowDistortionBlocks : SlowDistortionBlocks :=
  ⟨12 * lowerConstant, fun Nk _ Dk hD1 hD => ⟨blockSequence Nk Dk,
    fun k N hN => ballEmbedsWith_blockSequence Nk Dk hD1 k N hN,
    eventually_not_ballEmbedsWith_blockSequence hD⟩⟩

theorem arbitrarilySlowHeisenbergDistortion : ArbitrarilySlowHeisenbergDistortion :=
  arbitrarilySlowHeisenbergDistortion_of_slowDistortionBlocks slowDistortionBlocks

theorem noLogPowerLowerBound : NoLogPowerLowerBound :=
  noLogPowerLowerBound_of_arbitrarilySlow arbitrarilySlowHeisenbergDistortion

end B0207
