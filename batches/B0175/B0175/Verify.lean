module

public import B0175.Embedding.Extension
public import B0175.Entropy.FiniteSums
public import B0175.Entropy.FreeSequenceEntropy
public import B0175.Entropy.KazhdanSequence
public import B0175.Statements.Main

public section

namespace B0175

theorem R0446 : Statements.FullHaarEntropyRange :=
  fun p hp => ⟨haar_entropy_every_value p hp, haar_entropy_every_value_free_group p hp⟩

theorem R0447 : Statements.EntropySequences :=
  fun p hp => ⟨entropy_sequence_along_automorphism p hp,
    entropy_sequence_along_automorphism_free_group p hp⟩

theorem R0448 : Statements.HaarEntropySums :=
  haar_entropy_sums

theorem R0449 : Statements.AutomorphismExtension :=
  automorphism_extension

#print axioms R0446
#print axioms R0447
#print axioms R0448
#print axioms R0449

end B0175
