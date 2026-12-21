module

public import B0032.Five.Check.Window13

@[expose] public section

namespace B0032.Five

theorem window14p0 : allFrom step 7168 64 = true := by
  decide +kernel

theorem window14p1 : allFrom step 7232 64 = true := by
  decide +kernel

theorem window14p2 : allFrom step 7296 64 = true := by
  decide +kernel

theorem window14p3 : allFrom step 7360 64 = true := by
  decide +kernel

theorem window14p4 : allFrom step 7424 64 = true := by
  decide +kernel

theorem window14p5 : allFrom step 7488 64 = true := by
  decide +kernel

theorem window14p6 : allFrom step 7552 64 = true := by
  decide +kernel

theorem window14p7 : allFrom step 7616 64 = true := by
  decide +kernel

theorem window14 : allFrom step 7168 512 = true := by
  have h := window14p0
  have h := allFrom_append h window14p1
  have h := allFrom_append h window14p2
  have h := allFrom_append h window14p3
  have h := allFrom_append h window14p4
  have h := allFrom_append h window14p5
  have h := allFrom_append h window14p6
  have h := allFrom_append h window14p7
  exact h

end B0032.Five
