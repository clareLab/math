import Mathlib
import B0001.Statements.Levin
import B0001.Statements.Kt
import B0001.Machine.Compile
import B0001.Machine.Stacks
import B0001.Machine.Decoder
import B0001.Machine.Simulator
import B0001.Machine.Decide
import B0001.Machine.Levin
import B0001.Machine.StackEq
import B0001.Machine.Kt

namespace B0001

open B0001.Statements.Levin

noncomputable def universalSimulator : Univ.Simulator :=
  Univ.mkSimulator Univ.stackOps Univ.decoder

theorem satVerifyPoly : SatVerifyPoly :=
  Univ.satVerify_poly

theorem universalExists : UniversalExists := fun V hV => by
  obtain ⟨vcode, hv⟩ := Univ.vcode_exists Univ.compileSpec hV
  exact ⟨Univ.levinSearch universalSimulator vcode,
    Univ.levinSearch_universal universalSimulator Univ.compileSpec V vcode hv⟩

theorem universalPolyIff : UniversalPolyIff :=
  Univ.universalPolyIff_of universalSimulator Univ.compileSpec

theorem universalInvariant : UniversalInvariant :=
  Univ.invariant_of universalPolyIff

theorem soundPolySearcherIff : SoundPolySearcherIff :=
  Univ.iff_of universalSimulator Univ.compileSpec universalExists

theorem compressionIff : CompressionIff := by
  obtain ⟨vcode, hv⟩ := Univ.vcode_exists Univ.compileSpec Univ.satVerify_poly
  have hU := Univ.levinSearch_universal universalSimulator Univ.compileSpec satVerify vcode hv
  obtain ⟨cV, qV, hV⟩ := hv
  obtain ⟨c0, d0, hP⟩ := Univ.ls_prog universalSimulator vcode satVerify cV qV hV
  exact Univ.compressionIff_of Univ.haltsWithin_iff universalPolyIff
    ⟨Univ.levinSearch universalSimulator vcode, hU, c0, d0, fun p x f o hh hv => hP x p f o hh hv⟩

end B0001
