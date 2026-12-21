module

public import B0032.Five.Check.Window24

@[expose] public section

namespace B0032.Five

theorem window25p0 : allFrom step 12800 64 = true := by
  decide +kernel

theorem window25p1 : allFrom step 12864 64 = true := by
  decide +kernel

theorem window25p2 : allFrom step 12928 64 = true := by
  decide +kernel

theorem window25p3 : allFrom step 12992 64 = true := by
  decide +kernel

theorem window25p4 : allFrom step 13056 64 = true := by
  decide +kernel

theorem window25p5 : allFrom step 13120 64 = true := by
  decide +kernel

theorem window25p6 : allFrom step 13184 64 = true := by
  decide +kernel

theorem window25p7 : allFrom step 13248 1 = true := by
  decide +kernel

theorem window25 : allFrom step 12800 449 = true := by
  have h := window25p0
  have h := allFrom_append h window25p1
  have h := allFrom_append h window25p2
  have h := allFrom_append h window25p3
  have h := allFrom_append h window25p4
  have h := allFrom_append h window25p5
  have h := allFrom_append h window25p6
  have h := allFrom_append h window25p7
  exact h

end B0032.Five
