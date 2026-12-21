module

public import B0032.Five.Check.Window05

@[expose] public section

namespace B0032.Five

theorem window06p0 : allFrom step 3072 64 = true := by
  decide +kernel

theorem window06p1 : allFrom step 3136 64 = true := by
  decide +kernel

theorem window06p2 : allFrom step 3200 64 = true := by
  decide +kernel

theorem window06p3 : allFrom step 3264 64 = true := by
  decide +kernel

theorem window06p4 : allFrom step 3328 64 = true := by
  decide +kernel

theorem window06p5 : allFrom step 3392 64 = true := by
  decide +kernel

theorem window06p6 : allFrom step 3456 64 = true := by
  decide +kernel

theorem window06p7 : allFrom step 3520 64 = true := by
  decide +kernel

theorem window06 : allFrom step 3072 512 = true := by
  have h := window06p0
  have h := allFrom_append h window06p1
  have h := allFrom_append h window06p2
  have h := allFrom_append h window06p3
  have h := allFrom_append h window06p4
  have h := allFrom_append h window06p5
  have h := allFrom_append h window06p6
  have h := allFrom_append h window06p7
  exact h

end B0032.Five
