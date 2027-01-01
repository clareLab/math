module

public import B0199.Moment.Means.EndpointPhase

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums Finset
open Filter
open scoped ComplexConjugate BigOperators

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def ResidueFormAdditive : Prop :=
  ∀ (D : Datum), ∀ T ∈ lowLattices D, ∀ x x' y : Residue D T 1,
    residueForm D T (x + x') y = residueForm D T x y + residueForm D T x' y

theorem residueForm_sub (h : ResidueFormAdditive) {T : Set (SpaceP D.p D.n)}
    (hT : T ∈ lowLattices D) (x x' y : Residue D T 1) :
    residueForm D T (x - x') y = residueForm D T x y - residueForm D T x' y := by
  have e := h D T hT (x - x') x' y
  rw [sub_add_cancel] at e
  rw [e]
  ring

theorem prefixForm_sub (h : ResidueFormAdditive) {T : Set (SpaceP D.p D.n)}
    (hT : T ∈ lowLattices D) (t : ℕ) (X X' Y : PrefixRingP D T t) :
    prefixForm D T t (X - X') Y = prefixForm D T t X Y - prefixForm D T t X' Y := by
  unfold prefixForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Pi.sub_apply, residueForm_sub h hT, mul_sub]

theorem xiForm_sub (h : ResidueFormAdditive) {T : Set (SpaceP D.p D.n)}
    (hT : T ∈ lowLattices D) (t : ℕ) (X X' Y : Xi D T t) :
    xiForm D T t (X - X') Y = xiForm D T t X Y - xiForm D T t X' Y := by
  unfold xiForm
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [prefixForm_sub h hT]
  ring

def EndpointControls : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), 3 ≤ m → (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∀ C₀ : ℝ, ∃ C₁ : ℝ, ∀ᶠ H : ℝ in atTop, ∀ (fr : Shape D d m) (spec : fr.Specification)
      (u : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
      (c : ZMod D.p), Local.RelationErrorCharacter D u F₀ → c ≠ 0 → fr.H = H →
      (fr.inactive.card : ℝ) ≤ C₀ * (1 + Real.log (Real.log H)) →
      fr.IsFirstEligible spec.column →
      ∃ (C E : Type) (_ : Fintype C) (_ : Fintype E) (_ : Nonempty C) (_ : Nonempty E)
        (col : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
        (col' : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
        (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
          Xi D d.lattice (m - 2))
        (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier →
          fr.axisB.carrier → Prop)
        (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ),
        (Fintype.card (C × E) : ℝ) ≤ Real.exp (C₁ * (1 + Real.log (Real.log H))) ∧
        (∀ (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
          (t₀ t₁ : ActiveTuple m D.F), apart fr.prefixAxes x y → a ≠ r → b ≠ s →
          col x y a = col x y r → col' x y b = col' x y s →
          fr.tupleAt x a b = some t₀ → fr.tupleAt y r s = some t₁ →
          (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
          (G x y a b ∧ G x y a s ∧ G x y r b ∧ G x y r s) ∧
          ∃ Kc : ControlData D d m, fr.IsCubeControl spec t₀ t₁ Kc ∧
            ∀ g, Kc.ZA g = Zf x y r g - Zf x y a g) ∧
        (∀ y x z, 0 ≤ K y x z) ∧
        (∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y →
          apart fr.prefixAxes x z →
          majorant (derivative fr.prefixAxes (fun x' a b => restrictedValue (G x' y a b)
            (endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf x' y a b)) x z) (K y x z)) ∧
        (𝔼 y, 𝔼 x, 𝔼 z, K y x z) ≤ Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)))

theorem colouredFactorisation_of (hcube : CubePhaseP) (hadd : ResidueFormAdditive)
    (hec : EndpointControls) : ColouredFactorisation := by
  intro D d m hm hsign C₀
  obtain ⟨C₁, hC₁⟩ := hec D d m hm hsign C₀
  refine ⟨C₁, ?_⟩
  filter_upwards [hC₁] with H hH
  intro fr spec u F₀ c hrel hc hfr hin hfirst
  obtain ⟨C, E, i1, i2, i3, i4, col, col', Zf, G, K, hcard, hctl, hK0, hK, hKmean⟩ :=
    hH fr spec u F₀ c hrel hc hfr hin hfirst
  refine ⟨C, E, i1, i2, i3, i4, col, col', endpointPhase fr spec ((-1) ^ m * c * c₀ D u) Zf, G,
    K, hcard, fun x y a b => norm_endpointPhase_le _ _ _ _ _ _ _ _, ?_, hK0, hK, hKmean⟩
  intro x y a r b s hxy har hbs hca hcb hbd hP
  obtain ⟨t₀, t₁, h₀, h₁, hall, hne⟩ := specified_cube fr spec hxy har hbs hbd hP
  obtain ⟨hG, Kc, hKc, hZA⟩ := hctl x y a r b s t₀ t₁ hxy har hbs hca hcb h₀ h₁ hall
  exact ⟨hG, box_eq_endpointPhase hcube hm hsign fr spec u F₀ c hrel Zf
    (fun X Y => xiForm_sub hadd d.1.1.2 _ X Y _) h₀ h₁ hall hne Kc hKc hZA⟩

end B0199.Moment.Means
