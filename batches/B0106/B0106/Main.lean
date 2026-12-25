module

public import B0106.Size.ReduceLin

@[expose] public section

namespace B0106

open B0040 B0064 Statements

theorem reduction_every_modulus_size : ReductionEveryModulusSize :=
  fun m hm P w => reduceLin_size P w m hm

end B0106
