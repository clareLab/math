module

public import B0032.Five.Check.Window11

@[expose] public section

namespace B0032.Five

theorem window12p0 : allFrom step 6144 64 = true := by
  decide +kernel

theorem window12p1 : allFrom step 6208 64 = true := by
  decide +kernel

theorem window12p2 : allFrom step 6272 64 = true := by
  decide +kernel

theorem window12p3 : allFrom step 6336 64 = true := by
  decide +kernel

theorem window12p4 : allFrom step 6400 64 = true := by
  decide +kernel

theorem window12p5 : allFrom step 6464 64 = true := by
  decide +kernel

theorem window12p6 : allFrom step 6528 64 = true := by
  decide +kernel

theorem window12p7 : allFrom step 6592 64 = true := by
  decide +kernel

theorem window12 : allFrom step 6144 512 = true := by
  have h := window12p0
  have h := allFrom_append h window12p1
  have h := allFrom_append h window12p2
  have h := allFrom_append h window12p3
  have h := allFrom_append h window12p4
  have h := allFrom_append h window12p5
  have h := allFrom_append h window12p6
  have h := allFrom_append h window12p7
  exact h

end B0032.Five
