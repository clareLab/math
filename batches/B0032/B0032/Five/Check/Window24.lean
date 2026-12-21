module

public import B0032.Five.Check.Window23

@[expose] public section

namespace B0032.Five

theorem window24p0 : allFrom step 12288 64 = true := by
  decide +kernel

theorem window24p1 : allFrom step 12352 64 = true := by
  decide +kernel

theorem window24p2 : allFrom step 12416 64 = true := by
  decide +kernel

theorem window24p3 : allFrom step 12480 64 = true := by
  decide +kernel

theorem window24p4 : allFrom step 12544 64 = true := by
  decide +kernel

theorem window24p5 : allFrom step 12608 64 = true := by
  decide +kernel

theorem window24p6 : allFrom step 12672 64 = true := by
  decide +kernel

theorem window24p7 : allFrom step 12736 64 = true := by
  decide +kernel

theorem window24 : allFrom step 12288 512 = true := by
  have h := window24p0
  have h := allFrom_append h window24p1
  have h := allFrom_append h window24p2
  have h := allFrom_append h window24p3
  have h := allFrom_append h window24p4
  have h := allFrom_append h window24p5
  have h := allFrom_append h window24p6
  have h := allFrom_append h window24p7
  exact h

end B0032.Five
