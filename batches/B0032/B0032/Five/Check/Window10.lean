module

public import B0032.Five.Check.Window09

@[expose] public section

namespace B0032.Five

theorem window10p0 : allFrom step 5120 64 = true := by
  decide +kernel

theorem window10p1 : allFrom step 5184 64 = true := by
  decide +kernel

theorem window10p2 : allFrom step 5248 64 = true := by
  decide +kernel

theorem window10p3 : allFrom step 5312 64 = true := by
  decide +kernel

theorem window10p4 : allFrom step 5376 64 = true := by
  decide +kernel

theorem window10p5 : allFrom step 5440 64 = true := by
  decide +kernel

theorem window10p6 : allFrom step 5504 64 = true := by
  decide +kernel

theorem window10p7 : allFrom step 5568 64 = true := by
  decide +kernel

theorem window10 : allFrom step 5120 512 = true := by
  have h := window10p0
  have h := allFrom_append h window10p1
  have h := allFrom_append h window10p2
  have h := allFrom_append h window10p3
  have h := allFrom_append h window10p4
  have h := allFrom_append h window10p5
  have h := allFrom_append h window10p6
  have h := allFrom_append h window10p7
  exact h

end B0032.Five
