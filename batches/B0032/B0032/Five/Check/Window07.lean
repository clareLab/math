module

public import B0032.Five.Check.Window06

@[expose] public section

namespace B0032.Five

theorem window07p0 : allFrom step 3584 64 = true := by
  decide +kernel

theorem window07p1 : allFrom step 3648 64 = true := by
  decide +kernel

theorem window07p2 : allFrom step 3712 64 = true := by
  decide +kernel

theorem window07p3 : allFrom step 3776 64 = true := by
  decide +kernel

theorem window07p4 : allFrom step 3840 64 = true := by
  decide +kernel

theorem window07p5 : allFrom step 3904 64 = true := by
  decide +kernel

theorem window07p6 : allFrom step 3968 64 = true := by
  decide +kernel

theorem window07p7 : allFrom step 4032 64 = true := by
  decide +kernel

theorem window07 : allFrom step 3584 512 = true := by
  have h := window07p0
  have h := allFrom_append h window07p1
  have h := allFrom_append h window07p2
  have h := allFrom_append h window07p3
  have h := allFrom_append h window07p4
  have h := allFrom_append h window07p5
  have h := allFrom_append h window07p6
  have h := allFrom_append h window07p7
  exact h

end B0032.Five
