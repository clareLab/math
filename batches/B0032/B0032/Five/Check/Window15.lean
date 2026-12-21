module

public import B0032.Five.Check.Window14

@[expose] public section

namespace B0032.Five

theorem window15p0 : allFrom step 7680 64 = true := by
  decide +kernel

theorem window15p1 : allFrom step 7744 64 = true := by
  decide +kernel

theorem window15p2 : allFrom step 7808 64 = true := by
  decide +kernel

theorem window15p3 : allFrom step 7872 64 = true := by
  decide +kernel

theorem window15p4 : allFrom step 7936 64 = true := by
  decide +kernel

theorem window15p5 : allFrom step 8000 64 = true := by
  decide +kernel

theorem window15p6 : allFrom step 8064 64 = true := by
  decide +kernel

theorem window15p7 : allFrom step 8128 64 = true := by
  decide +kernel

theorem window15 : allFrom step 7680 512 = true := by
  have h := window15p0
  have h := allFrom_append h window15p1
  have h := allFrom_append h window15p2
  have h := allFrom_append h window15p3
  have h := allFrom_append h window15p4
  have h := allFrom_append h window15p5
  have h := allFrom_append h window15p6
  have h := allFrom_append h window15p7
  exact h

end B0032.Five
