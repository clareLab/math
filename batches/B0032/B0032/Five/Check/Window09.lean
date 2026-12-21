module

public import B0032.Five.Check.Window08

@[expose] public section

namespace B0032.Five

theorem window09p0 : allFrom step 4608 64 = true := by
  decide +kernel

theorem window09p1 : allFrom step 4672 64 = true := by
  decide +kernel

theorem window09p2 : allFrom step 4736 64 = true := by
  decide +kernel

theorem window09p3 : allFrom step 4800 64 = true := by
  decide +kernel

theorem window09p4 : allFrom step 4864 64 = true := by
  decide +kernel

theorem window09p5 : allFrom step 4928 64 = true := by
  decide +kernel

theorem window09p6 : allFrom step 4992 64 = true := by
  decide +kernel

theorem window09p7 : allFrom step 5056 64 = true := by
  decide +kernel

theorem window09 : allFrom step 4608 512 = true := by
  have h := window09p0
  have h := allFrom_append h window09p1
  have h := allFrom_append h window09p2
  have h := allFrom_append h window09p3
  have h := allFrom_append h window09p4
  have h := allFrom_append h window09p5
  have h := allFrom_append h window09p6
  have h := allFrom_append h window09p7
  exact h

end B0032.Five
