module

public import B0032.Five.Check.Window19

@[expose] public section

namespace B0032.Five

theorem window20p0 : allFrom step 10240 64 = true := by
  decide +kernel

theorem window20p1 : allFrom step 10304 64 = true := by
  decide +kernel

theorem window20p2 : allFrom step 10368 64 = true := by
  decide +kernel

theorem window20p3 : allFrom step 10432 64 = true := by
  decide +kernel

theorem window20p4 : allFrom step 10496 64 = true := by
  decide +kernel

theorem window20p5 : allFrom step 10560 64 = true := by
  decide +kernel

theorem window20p6 : allFrom step 10624 64 = true := by
  decide +kernel

theorem window20p7 : allFrom step 10688 64 = true := by
  decide +kernel

theorem window20 : allFrom step 10240 512 = true := by
  have h := window20p0
  have h := allFrom_append h window20p1
  have h := allFrom_append h window20p2
  have h := allFrom_append h window20p3
  have h := allFrom_append h window20p4
  have h := allFrom_append h window20p5
  have h := allFrom_append h window20p6
  have h := allFrom_append h window20p7
  exact h

end B0032.Five
