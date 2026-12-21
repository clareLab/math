module

public import B0032.Five.Check.Window15

@[expose] public section

namespace B0032.Five

theorem window16p0 : allFrom step 8192 64 = true := by
  decide +kernel

theorem window16p1 : allFrom step 8256 64 = true := by
  decide +kernel

theorem window16p2 : allFrom step 8320 64 = true := by
  decide +kernel

theorem window16p3 : allFrom step 8384 64 = true := by
  decide +kernel

theorem window16p4 : allFrom step 8448 64 = true := by
  decide +kernel

theorem window16p5 : allFrom step 8512 64 = true := by
  decide +kernel

theorem window16p6 : allFrom step 8576 64 = true := by
  decide +kernel

theorem window16p7 : allFrom step 8640 64 = true := by
  decide +kernel

theorem window16 : allFrom step 8192 512 = true := by
  have h := window16p0
  have h := allFrom_append h window16p1
  have h := allFrom_append h window16p2
  have h := allFrom_append h window16p3
  have h := allFrom_append h window16p4
  have h := allFrom_append h window16p5
  have h := allFrom_append h window16p6
  have h := allFrom_append h window16p7
  exact h

end B0032.Five
