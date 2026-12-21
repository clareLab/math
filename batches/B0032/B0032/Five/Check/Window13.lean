module

public import B0032.Five.Check.Window12

@[expose] public section

namespace B0032.Five

theorem window13p0 : allFrom step 6656 64 = true := by
  decide +kernel

theorem window13p1 : allFrom step 6720 64 = true := by
  decide +kernel

theorem window13p2 : allFrom step 6784 64 = true := by
  decide +kernel

theorem window13p3 : allFrom step 6848 64 = true := by
  decide +kernel

theorem window13p4 : allFrom step 6912 64 = true := by
  decide +kernel

theorem window13p5 : allFrom step 6976 64 = true := by
  decide +kernel

theorem window13p6 : allFrom step 7040 64 = true := by
  decide +kernel

theorem window13p7 : allFrom step 7104 64 = true := by
  decide +kernel

theorem window13 : allFrom step 6656 512 = true := by
  have h := window13p0
  have h := allFrom_append h window13p1
  have h := allFrom_append h window13p2
  have h := allFrom_append h window13p3
  have h := allFrom_append h window13p4
  have h := allFrom_append h window13p5
  have h := allFrom_append h window13p6
  have h := allFrom_append h window13p7
  exact h

end B0032.Five
