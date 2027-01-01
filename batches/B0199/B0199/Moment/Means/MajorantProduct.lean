module

public import B0199.Moment.Means.MajorantBlocks

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def RowCutoff (fr : Shape D d m) (x' y : Points fr.prefixAxes) (a : fr.axisA.carrier) : Prop :=
  ∃ P₀ P₁ e, prefixPrimes fr x' = some P₀ ∧ prefixPrimes fr y = some P₁ ∧
    padding D m fr.H fr.recordA a = some e ∧ IsControlConfiguration fr P₀ P₁ ∧
    IsEndpointPrime fr P₀ P₁ e

def ColumnCutoff (fr : Shape D d m) (x' y : Points fr.prefixAxes) (b : fr.axisB.carrier) : Prop :=
  ∃ P₀ P₁ e, prefixPrimes fr x' = some P₀ ∧ prefixPrimes fr y = some P₁ ∧
    padding D m fr.H fr.recordB b = some e ∧ IsControlConfiguration fr P₀ P₁ ∧
    IsEndpointPrime fr P₀ P₁ e

theorem endpointCutoff_iff (fr : Shape D d m) (x' y : Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) :
    endpointCutoff fr x' y a b ↔ RowCutoff fr x' y a ∧ ColumnCutoff fr x' y b := by
  constructor
  · rintro ⟨P₀, P₁, e, e', hx, hy, ha, hb, hc, he, he'⟩
    exact ⟨⟨P₀, P₁, e, hx, hy, ha, hc, he⟩, ⟨P₀, P₁, e', hx, hy, hb, hc, he'⟩⟩
  · rintro ⟨⟨P₀, P₁, e, hx, hy, ha, hc, he⟩, ⟨P₀', P₁', e', hx', hy', hb, -, he'⟩⟩
    have h0 : P₀' = P₀ := Option.some_injective _ (hx'.symm.trans hx)
    have h1 : P₁' = P₁ := Option.some_injective _ (hy'.symm.trans hy)
    subst h0 h1
    exact ⟨P₀', P₁', e, e', hx, hy, ha, hb, hc, he, he'⟩

def rowPhase (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p)
    (x z y : Points fr.prefixAxes) (a : fr.axisA.carrier) (h : Gal(D.L/D.F)) : ZMod D.p :=
  ∑ ε, ((-1 : ℤ) ^ B0198.Moment.Means.flips ε) •
    (w * xiForm D d.lattice (m - 2) (endpointControl fr (endpointVector fr spec (posA m))
      fr.recordA (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a h) (fr.cubeZB spec))

open scoped Classical in
theorem derivative_restrictedPhase (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p)
    (x z y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x' y a b)
        (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
          fr.recordA) x' y a b)) x z a b =
      if h : (∀ ε, RowCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a) ∧
          (∀ ε, ColumnCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y b) ∧
          (padding D m fr.H fr.recordB b).isSome then
        toComplex (zmodCircle D.p (rowPhase fr spec w x z y a
          (selPhi D ((padding D m fr.H fr.recordB b).get h.2.2))))
      else 0 := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  split_ifs with h
  · obtain ⟨hR, hC, hb⟩ := h
    set q := (padding D m fr.H fr.recordB b).get hb with hq
    have hbq : padding D m fr.H fr.recordB b = some q := (Option.some_get hb).symm
    unfold derivative
    rw [B0198.Moment.Means.difference_eq_toComplex _ _ x z
      (fun ε => zmodCircle D.p (w * xiForm D d.lattice (m - 2)
        (endpointControl fr (endpointVector fr spec (posA m)) fr.recordA
          (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a (selPhi D q)) (fr.cubeZB spec)))
      fun ε => ?_]
    · unfold rowPhase
      rw [map_sum]
      simp only [map_zsmul]
      rfl
    · have hg : endpointCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a b :=
        (endpointCutoff_iff _ _ _ _ _).mpr ⟨hR ε, hC ε⟩
      unfold restrictedValue endpointPhase
      beta_reduce
      rw [ite_eq_left hg, hbq]
      rfl
  · unfold derivative
    refine difference_eq_zero_of_vertex _ _ x z ?_
    by_cases hb : (padding D m fr.H fr.recordB b).isSome
    · have hne : ¬ ((∀ ε, RowCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a) ∧
          ∀ ε, ColumnCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y b) :=
        fun h' => h ⟨h'.1, h'.2, hb⟩
      have : ∃ ε, ¬ endpointCutoff fr (B0198.Moment.Means.vertex fr.prefixAxes ε x z) y a b := by
        by_contra hall
        have hall' := fun ε => not_not.mp (not_exists.mp hall ε)
        exact hne ⟨fun ε => ((endpointCutoff_iff _ _ _ _ _).mp (hall' ε)).1,
          fun ε => ((endpointCutoff_iff _ _ _ _ _).mp (hall' ε)).2⟩
      obtain ⟨ε, hε⟩ := this
      exact ⟨ε, by unfold restrictedValue; beta_reduce; rw [ite_eq_right hε]⟩
    · refine ⟨fun _ => false, ?_⟩
      have hn : padding D m fr.H fr.recordB b = none := Option.not_isSome_iff_eq_none.mp hb
      unfold restrictedValue endpointPhase
      beta_reduce
      split_ifs <;> simp [hn]

end B0199.Moment.Means
