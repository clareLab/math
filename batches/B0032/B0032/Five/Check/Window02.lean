module

public import B0032.Five.Check.Window01

@[expose] public section

namespace B0032.Five

theorem window02p0 : allFrom step 1024 64 = true := by
  decide +kernel

theorem window02p1 : allFrom step 1088 64 = true := by
  decide +kernel

theorem window02p2 : allFrom step 1152 64 = true := by
  decide +kernel

theorem window02p3 : allFrom step 1216 64 = true := by
  decide +kernel

theorem window02p4 : allFrom step 1280 64 = true := by
  decide +kernel

theorem window02p5 : allFrom step 1344 64 = true := by
  decide +kernel

theorem window02p6 : allFrom step 1408 64 = true := by
  decide +kernel

theorem window02p7 : allFrom step 1472 64 = true := by
  decide +kernel

theorem window02 : allFrom step 1024 512 = true := by
  have h := window02p0
  have h := allFrom_append h window02p1
  have h := allFrom_append h window02p2
  have h := allFrom_append h window02p3
  have h := allFrom_append h window02p4
  have h := allFrom_append h window02p5
  have h := allFrom_append h window02p6
  have h := allFrom_append h window02p7
  exact h

end B0032.Five
