module

public import B0197.Separation.Unbounded

@[expose] public section

namespace B0197

open Statements

theorem heisenbergClassesStrict : HeisenbergClassesStrict :=
  heisenbergClassesStrict_of_latticeBallsUnbounded latticeBallsUnbounded

end B0197
