module

public import B0199.Moment.Means.MajorantProduct

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def vertexField (fr : Shape D d m) (x' y : Points fr.prefixAxes) : IntermediateField D.F D.L :=
  (prefixPrimes fr x').elim ⊥ fun P₀ => (prefixPrimes fr y).elim ⊥ fun P₁ => controlField fr P₀ P₁

def prefixCompositum (fr : Shape D d m) (x z y : Points fr.prefixAxes) :
    IntermediateField D.F D.L :=
  ⨆ ε : Fin fr.prefixAxes.length → Bool,
    vertexField fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y

theorem vertexField_eq {fr : Shape D d m} {x' y : Points fr.prefixAxes}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} (hx : prefixPrimes fr x' = some P₀)
    (hy : prefixPrimes fr y = some P₁) : vertexField fr x' y = controlField fr P₀ P₁ := by
  unfold vertexField
  rw [hx, hy]
  rfl

theorem fixing_prefixCompositum_le {fr : Shape D d m} {x z y : Points fr.prefixAxes}
    (ε : Fin fr.prefixAxes.length → Bool) {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}
    (hx : prefixPrimes fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) = some P₀)
    (hy : prefixPrimes fr y = some P₁) :
    (prefixCompositum fr x z y).fixingSubgroup ≤ (controlField fr P₀ P₁).fixingSubgroup := by
  rw [← vertexField_eq hx hy]
  exact IntermediateField.fixingSubgroup_le (le_iSup (fun ε =>
    vertexField fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y) ε)

theorem xiForm_add_left (hadd : ResidueFormAdditive) (X X' Y : Xi D d.lattice (m - 2)) :
    xiForm D d.lattice (m - 2) (X + X') Y =
      xiForm D d.lattice (m - 2) X Y + xiForm D d.lattice (m - 2) X' Y := by
  have h := xiForm_sub hadd d.1.1.2 (m - 2) (X + X') X' Y
  rw [add_sub_cancel_right] at h
  rw [h]
  ring

theorem rowPhase_add (hlat : Main.LowLatticesSpec) (fr : Shape D d m) (spec : fr.Specification)
    (w : ZMod D.p) {x z y : Points fr.prefixAxes} {a : fr.axisA.carrier}
    (ha : ∀ ε, RowCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a)
    {h h' : Gal(D.L/D.F)} (hh : h ∈ (prefixCompositum fr x z y).fixingSubgroup) :
    rowPhase fr spec w x z y a (h * h') =
      rowPhase fr spec w x z y a h + rowPhase fr spec w x z y a h' := by
  have hadd := residueFormAdditive_holds hlat
  unfold rowPhase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  obtain ⟨P₀, P₁, e, hx, hy, hae, hc, -⟩ := ha ε
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  have := hc.finite
  let := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  have hK := fixing_prefixCompositum_le ε hx hy
  rw [endpointControl_eq hx hy hae]
  rw [cocycle_add_of_trivial (controlAt_cocycle hc hc.primitive e) hc.trivial (hK hh),
    xiForm_add_left hadd, mul_add, smul_add]

end B0199.Moment.Means
