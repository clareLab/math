module

public import B0032.Five.Check.Window10

@[expose] public section

namespace B0032.Five

theorem window11p0 : allFrom step 5632 64 = true := by
  decide +kernel

theorem window11p1 : allFrom step 5696 64 = true := by
  decide +kernel

theorem window11p2 : allFrom step 5760 64 = true := by
  decide +kernel

theorem window11p3 : allFrom step 5824 64 = true := by
  decide +kernel

theorem window11p4 : allFrom step 5888 64 = true := by
  decide +kernel

theorem window11p5 : allFrom step 5952 64 = true := by
  decide +kernel

theorem window11p6 : allFrom step 6016 64 = true := by
  decide +kernel

theorem window11p7 : allFrom step 6080 64 = true := by
  decide +kernel

theorem window11 : allFrom step 5632 512 = true := by
  have h := window11p0
  have h := allFrom_append h window11p1
  have h := allFrom_append h window11p2
  have h := allFrom_append h window11p3
  have h := allFrom_append h window11p4
  have h := allFrom_append h window11p5
  have h := allFrom_append h window11p6
  have h := allFrom_append h window11p7
  exact h

end B0032.Five
