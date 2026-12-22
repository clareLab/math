module

public import B0016.Poly.Oracle.ReadDepth

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016 Cmd

section Cost

open Polynomial

noncomputable def gcost (g : Gen) (p : Polynomial ℕ) : Polynomial ℕ := C g.A * (p + 1) ^ g.D

theorem gcost_eval (g : Gen) (p : Polynomial ℕ) (V : ℕ) :
    (gcost g p).eval V = g.A * (p.eval V + 1) ^ g.D := by
  simp [gcost]

end Cost

end B0016.Poly
