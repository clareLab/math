module

public import B0032.Five.Check.Window03

@[expose] public section

namespace B0032.Five

theorem window04p0 : allFrom step 2048 64 = true := by
  decide +kernel

theorem window04p1 : allFrom step 2112 64 = true := by
  decide +kernel

theorem window04p2 : allFrom step 2176 64 = true := by
  decide +kernel

theorem window04p3 : allFrom step 2240 64 = true := by
  decide +kernel

theorem window04p4 : allFrom step 2304 64 = true := by
  decide +kernel

theorem window04p5 : allFrom step 2368 64 = true := by
  decide +kernel

theorem window04p6 : allFrom step 2432 64 = true := by
  decide +kernel

theorem window04p7 : allFrom step 2496 64 = true := by
  decide +kernel

theorem window04 : allFrom step 2048 512 = true := by
  have h := window04p0
  have h := allFrom_append h window04p1
  have h := allFrom_append h window04p2
  have h := allFrom_append h window04p3
  have h := allFrom_append h window04p4
  have h := allFrom_append h window04p5
  have h := allFrom_append h window04p6
  have h := allFrom_append h window04p7
  exact h

end B0032.Five
