module

public import B0032.Five.Check.Window16

@[expose] public section

namespace B0032.Five

theorem window17p0 : allFrom step 8704 64 = true := by
  decide +kernel

theorem window17p1 : allFrom step 8768 64 = true := by
  decide +kernel

theorem window17p2 : allFrom step 8832 64 = true := by
  decide +kernel

theorem window17p3 : allFrom step 8896 64 = true := by
  decide +kernel

theorem window17p4 : allFrom step 8960 64 = true := by
  decide +kernel

theorem window17p5 : allFrom step 9024 64 = true := by
  decide +kernel

theorem window17p6 : allFrom step 9088 64 = true := by
  decide +kernel

theorem window17p7 : allFrom step 9152 64 = true := by
  decide +kernel

theorem window17 : allFrom step 8704 512 = true := by
  have h := window17p0
  have h := allFrom_append h window17p1
  have h := allFrom_append h window17p2
  have h := allFrom_append h window17p3
  have h := allFrom_append h window17p4
  have h := allFrom_append h window17p5
  have h := allFrom_append h window17p6
  have h := allFrom_append h window17p7
  exact h

end B0032.Five
