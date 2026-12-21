module

public import B0032.Five.Check.Window21

@[expose] public section

namespace B0032.Five

theorem window22p0 : allFrom step 11264 64 = true := by
  decide +kernel

theorem window22p1 : allFrom step 11328 64 = true := by
  decide +kernel

theorem window22p2 : allFrom step 11392 64 = true := by
  decide +kernel

theorem window22p3 : allFrom step 11456 64 = true := by
  decide +kernel

theorem window22p4 : allFrom step 11520 64 = true := by
  decide +kernel

theorem window22p5 : allFrom step 11584 64 = true := by
  decide +kernel

theorem window22p6 : allFrom step 11648 64 = true := by
  decide +kernel

theorem window22p7 : allFrom step 11712 64 = true := by
  decide +kernel

theorem window22 : allFrom step 11264 512 = true := by
  have h := window22p0
  have h := allFrom_append h window22p1
  have h := allFrom_append h window22p2
  have h := allFrom_append h window22p3
  have h := allFrom_append h window22p4
  have h := allFrom_append h window22p5
  have h := allFrom_append h window22p6
  have h := allFrom_append h window22p7
  exact h

end B0032.Five
