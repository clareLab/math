module

public import B0032.Five.Check.Window07

@[expose] public section

namespace B0032.Five

theorem window08p0 : allFrom step 4096 64 = true := by
  decide +kernel

theorem window08p1 : allFrom step 4160 64 = true := by
  decide +kernel

theorem window08p2 : allFrom step 4224 64 = true := by
  decide +kernel

theorem window08p3 : allFrom step 4288 64 = true := by
  decide +kernel

theorem window08p4 : allFrom step 4352 64 = true := by
  decide +kernel

theorem window08p5 : allFrom step 4416 64 = true := by
  decide +kernel

theorem window08p6 : allFrom step 4480 64 = true := by
  decide +kernel

theorem window08p7 : allFrom step 4544 64 = true := by
  decide +kernel

theorem window08 : allFrom step 4096 512 = true := by
  have h := window08p0
  have h := allFrom_append h window08p1
  have h := allFrom_append h window08p2
  have h := allFrom_append h window08p3
  have h := allFrom_append h window08p4
  have h := allFrom_append h window08p5
  have h := allFrom_append h window08p6
  have h := allFrom_append h window08p7
  exact h

end B0032.Five
