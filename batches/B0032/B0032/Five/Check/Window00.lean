module

public import B0032.Five.Cert

@[expose] public section

namespace B0032.Five

theorem window00p0 : allFrom step 0 64 = true := by
  decide +kernel

theorem window00p1 : allFrom step 64 64 = true := by
  decide +kernel

theorem window00p2 : allFrom step 128 64 = true := by
  decide +kernel

theorem window00p3 : allFrom step 192 64 = true := by
  decide +kernel

theorem window00p4 : allFrom step 256 64 = true := by
  decide +kernel

theorem window00p5 : allFrom step 320 64 = true := by
  decide +kernel

theorem window00p6 : allFrom step 384 64 = true := by
  decide +kernel

theorem window00p7 : allFrom step 448 64 = true := by
  decide +kernel

theorem window00 : allFrom step 0 512 = true := by
  have h := window00p0
  have h := allFrom_append h window00p1
  have h := allFrom_append h window00p2
  have h := allFrom_append h window00p3
  have h := allFrom_append h window00p4
  have h := allFrom_append h window00p5
  have h := allFrom_append h window00p6
  have h := allFrom_append h window00p7
  exact h

end B0032.Five
