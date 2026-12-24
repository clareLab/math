module

public import B0097.TwoBlocksLower
public import B0097.Statements.Main

@[expose] public section

namespace B0097

open Finset Statements

theorem twoBlocksBounds : Statements.TwoBlocksBounds := by
  intro α _ A B a b m n h hA hB ha hb hm hn hh
  subst ha hb hm hn hh
  refine ⟨fun hE => ?_, fun hC P => no_partition hA hB _ hC P⟩
  obtain ⟨C⟩ := nonempty_two_blocks hA hB hE
  exact C.exists_partition (Ground A B) (Meets A B) fun S => Iff.rfl

end B0097
