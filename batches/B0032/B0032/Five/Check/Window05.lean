module

public import B0032.Five.Check.Window04

@[expose] public section

namespace B0032.Five

theorem window05p0 : allFrom step 2560 64 = true := by
  decide +kernel

theorem window05p1 : allFrom step 2624 64 = true := by
  decide +kernel

theorem window05p2 : allFrom step 2688 64 = true := by
  decide +kernel

theorem window05p3 : allFrom step 2752 64 = true := by
  decide +kernel

theorem window05p4 : allFrom step 2816 64 = true := by
  decide +kernel

theorem window05p5 : allFrom step 2880 64 = true := by
  decide +kernel

theorem window05p6 : allFrom step 2944 64 = true := by
  decide +kernel

theorem window05p7 : allFrom step 3008 64 = true := by
  decide +kernel

theorem window05 : allFrom step 2560 512 = true := by
  have h := window05p0
  have h := allFrom_append h window05p1
  have h := allFrom_append h window05p2
  have h := allFrom_append h window05p3
  have h := allFrom_append h window05p4
  have h := allFrom_append h window05p5
  have h := allFrom_append h window05p6
  have h := allFrom_append h window05p7
  exact h

end B0032.Five
