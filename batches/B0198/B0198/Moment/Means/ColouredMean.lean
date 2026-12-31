module

public import B0198.Moment.Means.BoxHypothesis
public import B0198.Sums.Defs
public import B0198.Sums.Rectangle
public import B0198.Sums.Cubes
public import B0198.Sums.Truncation
public import B0198.Sums.Transfer

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset
open scoped BigOperators

variable {D : Datum}

theorem norm_specifiedPhase_le (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    ‖specifiedPhase fr spec F₀ x a b‖ ≤ 1 := by
  unfold specifiedPhase
  split
  · split_ifs
    · rw [norm_toComplex]
    · simp
  · simp

theorem specifiedPhase_eq_zero (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier)
    (h : ¬ fr.specifiedFixed spec x a b) : specifiedPhase fr spec F₀ x a b = 0 := by
  unfold specifiedPhase
  split
  · next t ht =>
    split_ifs with hs
    · exact absurd ⟨t, ht, hs⟩ h
    · rfl
  · rfl

theorem specified_mean_bound (hcube : CubePhase) (hcorner : MissingCornerClosure)
    (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (hpad : ∀ e : GridRecord D fr.k, ∃ π, IsPaddingList D fr.k fr.X e π) {C E : Type}
    [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ : IsControlFamily fr spec c d Zf) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase)
    (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y → apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes (fun x' a b => endpointSign fr spec Zf x' y a b) x z)
        (K y x z)) :
    ∃ T : ℝ, 0 ≤ T ∧
      ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ^ (2 ^ (fr.prefixAxes.length + 2)) ≤
        (Fintype.card (C × E) : ℝ) ^ 3 * (T + inverseSizeSum fr.prefixAxes +
          inverseSize fr.axisA.carrier + inverseSize fr.axisB.carrier) ∧
      T ^ (2 ^ fr.prefixAxes.length) ≤
        (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum fr.prefixAxes :=
  coloured_cubes fr.prefixAxes fr.axisA.carrier fr.axisB.carrier C E
    (specifiedPhase fr spec F₀) (fr.specifiedFixed spec) c d
    (fun y x a b => endpointSign fr spec Zf x y a b)
    (fun y x r s a => endpointSign fr spec Zf x y a s * endpointSign fr spec Zf x y r s)
    (fun y x r s b => endpointSign fr spec Zf x y r b) K
    (norm_specifiedPhase_le fr spec F₀) (specifiedPhase_eq_zero fr spec F₀)
    (fun y x a b => norm_endpointSign fr spec Zf x y a b)
    (fun y x r s a => by
      rw [norm_mul]
      simpa using mul_le_mul (norm_endpointSign fr spec Zf x y a s)
        (norm_endpointSign fr spec Zf x y r s) (norm_nonneg _) zero_le_one)
    (fun y x r s b => norm_endpointSign fr spec Zf x y r b)
    (fun x y a r b s hxy har hbs _ _ hbd => hcorner D fr spec hk x y a r b s hxy har hbs hbd)
    (fun x y a r b s hxy har hbs hc hd hbd hP =>
      box_hypothesis hcube fr spec F₀ hpad c d Zf hZ hk hfirst hlifts hF₀ hrel x y a r b s hxy
        har hbs hc hd hbd hP)
    hK0 hK

end B0198.Moment.Means
