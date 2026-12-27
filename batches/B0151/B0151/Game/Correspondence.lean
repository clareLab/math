module

public import B0151.Game.Regular

@[expose] public section

namespace B0151

open B0040

variable {m : ℕ}

theorem hasPerfectFinDimStrategy_iff_hasFinOpSol (hm : 2 ≤ m) (X : Instance m) :
    HasPerfectFinDimStrategy X ↔ X.toLin.HasFinOpSol :=
  ⟨fun ⟨S, hS⟩ => S.hasFinOpSol (by omega) hS, fun h =>
    let ⟨S, _, _, hS⟩ := X.hasPerfectMaxEntangledStrategy (by omega) h
    ⟨S, hS⟩⟩

theorem hasPerfectFinDimStrategy_iff_maxEntangled (hm : 2 ≤ m) (X : Instance m) :
    HasPerfectFinDimStrategy X ↔ HasPerfectMaxEntangledStrategy X :=
  ⟨fun h => X.hasPerfectMaxEntangledStrategy (by omega)
    ((hasPerfectFinDimStrategy_iff_hasFinOpSol hm X).mp h), fun ⟨S, _, _, hS⟩ => ⟨S, hS⟩⟩

theorem hasPerfectCommutingStrategy_iff_hasOpSol (hm : 2 ≤ m) (X : Instance m) :
    HasPerfectCommutingStrategy X ↔ X.toLin.HasOpSol :=
  ⟨fun h => h.hasOpSol (by omega), X.hasPerfectCommutingStrategy hm⟩

end B0151
