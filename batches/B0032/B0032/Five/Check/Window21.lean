module

public import B0032.Five.Check.Window20

@[expose] public section

namespace B0032.Five

theorem window21p0 : allFrom step 10752 64 = true := by
  decide +kernel

theorem window21p1 : allFrom step 10816 64 = true := by
  decide +kernel

theorem window21p2 : allFrom step 10880 64 = true := by
  decide +kernel

theorem window21p3 : allFrom step 10944 64 = true := by
  decide +kernel

theorem window21p4 : allFrom step 11008 64 = true := by
  decide +kernel

theorem window21p5 : allFrom step 11072 64 = true := by
  decide +kernel

theorem window21p6 : allFrom step 11136 64 = true := by
  decide +kernel

theorem window21p7 : allFrom step 11200 64 = true := by
  decide +kernel

theorem window21 : allFrom step 10752 512 = true := by
  have h := window21p0
  have h := allFrom_append h window21p1
  have h := allFrom_append h window21p2
  have h := allFrom_append h window21p3
  have h := allFrom_append h window21p4
  have h := allFrom_append h window21p5
  have h := allFrom_append h window21p6
  have h := allFrom_append h window21p7
  exact h

end B0032.Five
