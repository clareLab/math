module

public import B0032.Five.Check.Window02

@[expose] public section

namespace B0032.Five

theorem window03p0 : allFrom step 1536 64 = true := by
  decide +kernel

theorem window03p1 : allFrom step 1600 64 = true := by
  decide +kernel

theorem window03p2 : allFrom step 1664 64 = true := by
  decide +kernel

theorem window03p3 : allFrom step 1728 64 = true := by
  decide +kernel

theorem window03p4 : allFrom step 1792 64 = true := by
  decide +kernel

theorem window03p5 : allFrom step 1856 64 = true := by
  decide +kernel

theorem window03p6 : allFrom step 1920 64 = true := by
  decide +kernel

theorem window03p7 : allFrom step 1984 64 = true := by
  decide +kernel

theorem window03 : allFrom step 1536 512 = true := by
  have h := window03p0
  have h := allFrom_append h window03p1
  have h := allFrom_append h window03p2
  have h := allFrom_append h window03p3
  have h := allFrom_append h window03p4
  have h := allFrom_append h window03p5
  have h := allFrom_append h window03p6
  have h := allFrom_append h window03p7
  exact h

end B0032.Five
