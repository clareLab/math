module

public import B0198.Moment.Means.SpecifiedCubes
public import B0198.Moment.Means.PairingAdditivity

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

theorem neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem neg_one_pow_val_sub (x y : ZMod 2) :
    (-1 : ℂ) ^ (x - y).val = (-1) ^ x.val * (-1) ^ y.val := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, neg_one_pow_val_add]

def endpointSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match padding D fr.k fr.X fr.recordB b with
  | some q => (-1) ^ (fr.endpointPairing (Zf x y a (selPhi D.L q))
      (fr.halfResidue spec.column.2.2.2.2)).val
  | none => 1

theorem norm_endpointSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    ‖endpointSign fr spec Zf x y a b‖ ≤ 1 := by
  unfold endpointSign
  split <;> simp

def IsControlFamily {C E : Type} (fr : CubeFrame D) (spec : Specification fr)
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)) : Prop :=
  ∀ (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
    (t₀ t₁ : ActiveTuple fr.k D.F), apart fr.prefixAxes x y → a ≠ r → b ≠ s →
    c x y a = c x y r → d x y b = d x y s → fr.tupleAt x a b = some t₀ →
    fr.tupleAt y r s = some t₁ → (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
    ∃ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f ∧
      fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1
        (fr.halfResidue spec.column.2.2.2.1) (Zf x y r - Zf x y a) ∧
      ∃ Z₂, fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2
        (fr.halfResidue spec.column.2.2.2.2) Z₂

theorem box_hypothesis (hcube : CubePhase) (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (hpad : ∀ e : GridRecord D fr.k, ∃ π, IsPaddingList D fr.k fr.X e π) {C E : Type}
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ : IsControlFamily fr spec c d Zf) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase)
    (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
    (hxy : apart fr.prefixAxes x y) (har : a ≠ r) (hbs : b ≠ s) (hc : c x y a = c x y r)
    (hd : d x y b = d x y s) (hbd : boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s)
    (hP : fr.specifiedFixed spec x a b) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀) x y) a r b s =
      endpointSign fr spec Zf x y a s * endpointSign fr spec Zf x y r s *
        endpointSign fr spec Zf x y r b * endpointSign fr spec Zf x y a b := by
  obtain ⟨t₀, t₁, h₀, h₁, hall, hd₁, hd₂, hd₃⟩ :=
    specified_cube fr spec hpad hxy har hbs hbd hP
  obtain ⟨f, hf, hZ₁, Z₂, hZ₂⟩ := hZ x y a r b s t₀ t₁ hxy har hbs hc hd h₀ h₁ hall
  rw [box_specifiedPhase_eq hcube fr spec h₀ h₁ hall f _ Z₂ F₀ hk hfirst hlifts hd₁ hd₂ hd₃ hf
    hZ₁ hZ₂ hF₀ hrel]
  rw [tupleAt_eq_some_iff] at h₀ h₁
  have e₁ : ∀ a', endpointSign fr spec Zf x y a' b = (-1) ^ (fr.endpointPairing
      (Zf x y a' (selPhi D.L t₀.2.2)) (fr.halfResidue spec.column.2.2.2.2)).val := by
    intro a'
    unfold endpointSign
    rw [h₀.2.2]
  have e₂ : ∀ a', endpointSign fr spec Zf x y a' s = (-1) ^ (fr.endpointPairing
      (Zf x y a' (selPhi D.L t₁.2.2)) (fr.halfResidue spec.column.2.2.2.2)).val := by
    intro a'
    unfold endpointSign
    rw [h₁.2.2]
  rw [Fintype.prod_bool, e₁, e₁, e₂, e₂]
  simp only [↓reduceIte, Bool.false_eq_true, Pi.sub_apply, endpointPairing_sub,
    neg_one_pow_val_sub]
  ring

end B0198.Moment.Means
