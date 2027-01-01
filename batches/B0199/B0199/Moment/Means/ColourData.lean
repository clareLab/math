module

public import B0199.Moment.Means.EndpointDifference

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

abbrev OldIndex (D : Datum) := ↥(enlargedSet D) ⊕ InfinitePlace D.F

def OldIndex.place : OldIndex D → Place D.F
  | .inl q => .inl q.1
  | .inr w => .inr w

theorem isOld_place (v : OldIndex D) : IsOld (enlargedSet D) v.place := by
  rcases v with q | w
  · exact q.2
  · trivial

theorem exists_oldIndex {v : Place D.F} (hv : IsOld (enlargedSet D) v) :
    ∃ w : OldIndex D, w.place = v := by
  rcases v with q | w
  · exact ⟨.inl ⟨q, hv⟩, rfl⟩
  · exact ⟨.inr w, rfl⟩

abbrev EndpointColour (fr : Shape D d m) (J : ℕ) :=
  Option (Option (Fin J) × (↥fr.separators → Xi D d.lattice (m - 2)) ×
    ((v : OldIndex D) → Option ↥(oldRestrictions d (m - 2) v.place)) ×
    (↥fr.inactive → Xi D d.lattice (m - 2)) ×
    (Fin (m - 2) → Bool → Xi D d.lattice (m - 2) × Xi D d.lattice (m - 2)))

open scoped Classical in
def classCode (K : IntermediateField D.F D.L) [NumberField K] (J : ℕ) (e : PrimeIdeal D.F) :
    Option (Fin J) :=
  if h : Nat.card (ClassGroup (𝓞 K) ⧸
      (powMonoidHom D.p : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range) ≤ J then
    some (Fin.castLE h (Finite.equivFin _ (endpointClass K e)))
  else none

theorem classCode_injective (K : IntermediateField D.F D.L) [NumberField K] {J : ℕ}
    (hJ : Nat.card (ClassGroup (𝓞 K) ⧸
      (powMonoidHom D.p : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range) ≤ J)
    {e e' : PrimeIdeal D.F} (h : classCode K J e = classCode K J e') :
    endpointClass K e = endpointClass K e' := by
  unfold classCode at h
  rw [dite_eq_left hJ, dite_eq_left hJ, Option.some_inj] at h
  exact (Finite.equivFin _).injective (Fin.castLE_injective hJ h)

open scoped Classical in
def colourOf (fr : Shape D d m) (z : Xi D d.lattice (m - 2)) (rec : GridRecord D m) (J : ℕ)
    (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) (e : PrimeIdeal D.F)
    (hc : IsControlConfiguration fr P₀ P₁) : EndpointColour fr J :=
  haveI := hc.finiteDimensional
  haveI : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  haveI := hc.finite
  haveI := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  some (classCode (controlField fr P₀ P₁) J e,
    fun g => controlAt fr z rec P₀ P₁ e g.1,
    fun v => if h : ∀ i, ∀ g ∈ decomposition D.L v.place, fr.prefixDifference P₀ P₁ i g = 0
      then some ⟨fun g => controlAt fr z rec P₀ P₁ e g.1, fr.prefixDifference P₀ P₁,
        prefixSolution fr P₀ P₁, ⟨hc.additive, hc.solution.2.1, hc.solution.1,
          hc.locallyConstant⟩, h,
        (controlAt_isLocallyConstant hc e).comp_continuous continuous_subtype_val,
        fun g k => controlAt_cocycle hc hc.primitive e g.1 k.1⟩
      else none,
    fun q => controlAt fr z rec P₀ P₁ e (selPhi D q.1),
    fun i ν => (controlAt fr z rec P₀ P₁ e (selTau D (if ν then P₁ i else P₀ i)),
      controlAt fr z rec P₀ P₁ e (selPhi D (if ν then P₁ i else P₀ i))))

open scoped Classical in
def endpointColour (fr : Shape D d m) (z : Xi D d.lattice (m - 2)) (rec : GridRecord D m)
    (J : ℕ) (x y : Points fr.prefixAxes) (a : Fin (paddedLength D fr.H rec.1)) :
    EndpointColour fr J :=
  if h : ∃ P₀ P₁ e, prefixPrimes fr x = some P₀ ∧ prefixPrimes fr y = some P₁ ∧
      padding D m fr.H rec a = some e ∧ IsControlConfiguration fr P₀ P₁ then
    colourOf fr z rec J h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.2.2.2
  else none

theorem colourOf_congr {fr : Shape D d m} {z : Xi D d.lattice (m - 2)} {rec : GridRecord D m}
    {J : ℕ} {P₀ P₁ P₀' P₁' : Fin (m - 2) → PrimeIdeal D.F} {e e' : PrimeIdeal D.F}
    (h₀ : P₀ = P₀') (h₁ : P₁ = P₁') (he : e = e') (hc : IsControlConfiguration fr P₀ P₁)
    (hc' : IsControlConfiguration fr P₀' P₁') :
    colourOf fr z rec J P₀ P₁ e hc = colourOf fr z rec J P₀' P₁' e' hc' := by
  subst h₀ h₁ he
  rfl

theorem endpointColour_eq {fr : Shape D d m} {z : Xi D d.lattice (m - 2)} {rec : GridRecord D m}
    {J : ℕ} {x y : Points fr.prefixAxes} {a : Fin (paddedLength D fr.H rec.1)}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    (hx : prefixPrimes fr x = some P₀) (hy : prefixPrimes fr y = some P₁)
    (ha : padding D m fr.H rec a = some e) (hc : IsControlConfiguration fr P₀ P₁) :
    endpointColour fr z rec J x y a = colourOf fr z rec J P₀ P₁ e hc := by
  have h : ∃ P₀ P₁ e, prefixPrimes fr x = some P₀ ∧ prefixPrimes fr y = some P₁ ∧
      padding D m fr.H rec a = some e ∧ IsControlConfiguration fr P₀ P₁ :=
    ⟨P₀, P₁, e, hx, hy, ha, hc⟩
  unfold endpointColour
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3, -⟩ := h.choose_spec.choose_spec.choose_spec
  have e1 : h.choose = P₀ := Option.some_injective _ (h1.symm.trans hx)
  have e2 : h.choose_spec.choose = P₁ := Option.some_injective _ (h2.symm.trans hy)
  have e3 : h.choose_spec.choose_spec.choose = e := Option.some_injective _ (h3.symm.trans ha)
  exact colourOf_congr e1 e2 e3 _ _

end B0199.Moment.Means
