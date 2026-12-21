module

public import B0032.Five.Check.Window18

@[expose] public section

namespace B0032.Five

theorem window19p0 : allFrom step 9728 64 = true := by
  decide +kernel

theorem window19p1 : allFrom step 9792 64 = true := by
  decide +kernel

theorem window19p2 : allFrom step 9856 64 = true := by
  decide +kernel

theorem window19p3 : allFrom step 9920 64 = true := by
  decide +kernel

theorem window19p4 : allFrom step 9984 64 = true := by
  decide +kernel

theorem window19p5 : allFrom step 10048 64 = true := by
  decide +kernel

theorem window19p6 : allFrom step 10112 64 = true := by
  decide +kernel

theorem window19p7 : allFrom step 10176 64 = true := by
  decide +kernel

theorem window19 : allFrom step 9728 512 = true := by
  have h := window19p0
  have h := allFrom_append h window19p1
  have h := allFrom_append h window19p2
  have h := allFrom_append h window19p3
  have h := allFrom_append h window19p4
  have h := allFrom_append h window19p5
  have h := allFrom_append h window19p6
  have h := allFrom_append h window19p7
  exact h

end B0032.Five
