module

public import MIPRE.MainTheorem
public import MIPRE.Foundations.Halting.CompressorProgram

@[expose] public section

namespace B0127

open MIPRE MIPRE.Halting

attribute [local irreducible] MIPRE.Halting.tab

theorem exists_halting_reduction :
    ∃ g : Nat.Partrec.Code → HaltingGameValue.GameData, Computable g ∧
      ∀ c : Nat.Partrec.Code,
        (HaltingGameValue.HaltsOnEmptyInput c →
          ∃ S : MIPRE.SyncStrategy (g c).syncGame, S.value = 1) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput c → MIPRE.quantumValue (g c).game ≤ 1 / 2) := by
  obtain ⟨O⟩ := exists_obligations MIPRE.gapCompression Cost.selfUniversal .tensor
    MIPRE.gapCompression.sound_tensor
  obtain ⟨s, lvl, hs, hlvl, hcls⟩ := halting_reduction_lower_strings MIPRE.gapCompression
    Cost.selfUniversal .tensor ValueModel.tensor_lowerRE O
  refine ⟨fun c => tab MIPRE.gapCompression Cost.selfUniversal (s c) (lvl c),
    (tab_computable MIPRE.gapCompression Cost.selfUniversal).comp (hs.pair hlvl),
    fun c => ⟨fun hdom => ?_, fun hdom => ?_⟩⟩
  · have hx := (hcls c).1 hdom
    obtain ⟨eX, eA, hμ, hD⟩ := tab_match MIPRE.gapCompression Cost.selfUniversal _ _ hx.1
    obtain ⟨S, -, hS⟩ := Verifier.exists_perfectPCC_syncGame_doubled _ _ _ _ eX eA hμ hD hx.2.2
    exact ⟨S, hS⟩
  · have hx := (hcls c).2 hdom
    exact (tab_value MIPRE.gapCompression Cost.selfUniversal _ _ hx.1).le.trans hx.2.2

end B0127
