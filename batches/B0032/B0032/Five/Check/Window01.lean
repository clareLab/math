module

public import B0032.Five.Check.Window00

@[expose] public section

namespace B0032.Five

theorem window01p0 : allFrom step 512 64 = true := by
  decide +kernel

theorem window01p1 : allFrom step 576 64 = true := by
  decide +kernel

theorem window01p2 : allFrom step 640 64 = true := by
  decide +kernel

theorem window01p3 : allFrom step 704 64 = true := by
  decide +kernel

theorem window01p4 : allFrom step 768 64 = true := by
  decide +kernel

theorem window01p5 : allFrom step 832 64 = true := by
  decide +kernel

theorem window01p6 : allFrom step 896 64 = true := by
  decide +kernel

theorem window01p7 : allFrom step 960 64 = true := by
  decide +kernel

theorem window01 : allFrom step 512 512 = true := by
  have h := window01p0
  have h := allFrom_append h window01p1
  have h := allFrom_append h window01p2
  have h := allFrom_append h window01p3
  have h := allFrom_append h window01p4
  have h := allFrom_append h window01p5
  have h := allFrom_append h window01p6
  have h := allFrom_append h window01p7
  exact h

end B0032.Five
