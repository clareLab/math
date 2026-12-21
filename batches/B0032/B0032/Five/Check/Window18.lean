module

public import B0032.Five.Check.Window17

@[expose] public section

namespace B0032.Five

theorem window18p0 : allFrom step 9216 64 = true := by
  decide +kernel

theorem window18p1 : allFrom step 9280 64 = true := by
  decide +kernel

theorem window18p2 : allFrom step 9344 64 = true := by
  decide +kernel

theorem window18p3 : allFrom step 9408 64 = true := by
  decide +kernel

theorem window18p4 : allFrom step 9472 64 = true := by
  decide +kernel

theorem window18p5 : allFrom step 9536 64 = true := by
  decide +kernel

theorem window18p6 : allFrom step 9600 64 = true := by
  decide +kernel

theorem window18p7 : allFrom step 9664 64 = true := by
  decide +kernel

theorem window18 : allFrom step 9216 512 = true := by
  have h := window18p0
  have h := allFrom_append h window18p1
  have h := allFrom_append h window18p2
  have h := allFrom_append h window18p3
  have h := allFrom_append h window18p4
  have h := allFrom_append h window18p5
  have h := allFrom_append h window18p6
  have h := allFrom_append h window18p7
  exact h

end B0032.Five
