module

public import B0032.Five.Check.Window22

@[expose] public section

namespace B0032.Five

theorem window23p0 : allFrom step 11776 64 = true := by
  decide +kernel

theorem window23p1 : allFrom step 11840 64 = true := by
  decide +kernel

theorem window23p2 : allFrom step 11904 64 = true := by
  decide +kernel

theorem window23p3 : allFrom step 11968 64 = true := by
  decide +kernel

theorem window23p4 : allFrom step 12032 64 = true := by
  decide +kernel

theorem window23p5 : allFrom step 12096 64 = true := by
  decide +kernel

theorem window23p6 : allFrom step 12160 64 = true := by
  decide +kernel

theorem window23p7 : allFrom step 12224 64 = true := by
  decide +kernel

theorem window23 : allFrom step 11776 512 = true := by
  have h := window23p0
  have h := allFrom_append h window23p1
  have h := allFrom_append h window23p2
  have h := allFrom_append h window23p3
  have h := allFrom_append h window23p4
  have h := allFrom_append h window23p5
  have h := allFrom_append h window23p6
  have h := allFrom_append h window23p7
  exact h

end B0032.Five
