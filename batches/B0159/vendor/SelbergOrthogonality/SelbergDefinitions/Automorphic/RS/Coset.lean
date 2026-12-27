module

public import SelbergDefinitions.Automorphic.Local.Basic
public import SelbergDefinitions.Automorphic.Reduce.Local

@[expose] public section

noncomputable section
open Finset Matrix IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS
variable {n : ℕ}

abbrev pr (v : Place) : ℕ := (primesEquiv v : ℕ)

instance (v : Place) : Fact (pr v).Prime := ⟨(primesEquiv v).2⟩

def eL (v : Place) : Loc v ≃+* ℚ_[pr v] := (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv

def ofP (v : Place) : GL (Fin n) ℚ_[pr v] →* GL (Fin n) (Loc v) :=
  Matrix.GeneralLinearGroup.map (eL v).symm.toRingHom

end Selberg.Automorphic.RS
