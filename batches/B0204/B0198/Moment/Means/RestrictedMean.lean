module

public import B0198.Moment.Means.MeanDecay

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset
open scoped BigOperators

variable {D : Datum}

open scoped Classical in
def restrictedSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop)
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  if G x y a b then endpointSign fr spec Zf x y a b else 0

theorem norm_restrictedSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop)
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    ‖restrictedSign fr spec Zf G x y a b‖ ≤ 1 := by
  unfold restrictedSign
  split_ifs
  · exact norm_endpointSign fr spec Zf x y a b
  · simp

theorem restrictedSign_of_mem (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    {G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop}
    {x y : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : G x y a b) : restrictedSign fr spec Zf G x y a b = endpointSign fr spec Zf x y a b := by
  unfold restrictedSign
  rw [ite_eq_left h]

def IsCubeRestriction (fr : CubeFrame D) (spec : Specification fr)
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop) : Prop :=
  ∀ (x y : Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier)
    (t₀ t₁ : ActiveTuple fr.k D.F), apart fr.prefixAxes x y → a ≠ r → b ≠ s →
    fr.tupleAt x a b = some t₀ → fr.tupleAt y r s = some t₁ →
    (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) →
    G x y a b ∧ G x y a s ∧ G x y r b ∧ G x y r s

theorem specified_mean_bound_restricted (hcube : CubePhase) (hcorner : MissingCornerClosure)
    (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {C E : Type} [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ : IsControlFamily fr spec c d Zf) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase)
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop) (hG : IsCubeRestriction fr spec G)
    (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y → apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes (fun x' a b => restrictedSign fr spec Zf G x' y a b) x z)
        (K y x z)) :
    ∃ T : ℝ, 0 ≤ T ∧
      ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ^ (2 ^ (fr.prefixAxes.length + 2)) ≤
        (Fintype.card (C × E) : ℝ) ^ 3 * (T + inverseSizeSum fr.prefixAxes +
          inverseSize fr.axisA.carrier + inverseSize fr.axisB.carrier) ∧
      T ^ (2 ^ fr.prefixAxes.length) ≤
        (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum fr.prefixAxes :=
  coloured_cubes fr.prefixAxes fr.axisA.carrier fr.axisB.carrier C E
    (specifiedPhase fr spec F₀) (fr.specifiedFixed spec) c d
    (fun y x a b => restrictedSign fr spec Zf G x y a b)
    (fun y x r s a => restrictedSign fr spec Zf G x y a s * restrictedSign fr spec Zf G x y r s)
    (fun y x r s b => restrictedSign fr spec Zf G x y r b) K
    (norm_specifiedPhase_le fr spec F₀) (specifiedPhase_eq_zero fr spec F₀)
    (fun y x a b => norm_restrictedSign fr spec Zf G x y a b)
    (fun y x r s a => by
      rw [norm_mul]
      simpa using mul_le_mul (norm_restrictedSign fr spec Zf G x y a s)
        (norm_restrictedSign fr spec Zf G x y r s) (norm_nonneg _) zero_le_one)
    (fun y x r s b => norm_restrictedSign fr spec Zf G x y r b)
    (fun x y a r b s hxy har hbs _ _ hbd => hcorner D fr spec hk x y a r b s hxy har hbs hbd)
    (fun x y a r b s hxy har hbs hc hd hbd hP => by
      obtain ⟨t₀, t₁, h₀, h₁, hall, -⟩ :=
        specified_cube fr spec (fun e => exists_padding fr.k fr.X e) hxy har hbs hbd hP
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hG x y a r b s t₀ t₁ hxy har hbs h₀ h₁ hall
      show box (derivative fr.prefixAxes (specifiedPhase fr spec F₀) x y) a r b s =
        restrictedSign fr spec Zf G x y a s * restrictedSign fr spec Zf G x y r s *
          restrictedSign fr spec Zf G x y r b * restrictedSign fr spec Zf G x y a b
      rw [restrictedSign_of_mem fr spec Zf g₁, restrictedSign_of_mem fr spec Zf g₂,
        restrictedSign_of_mem fr spec Zf g₃, restrictedSign_of_mem fr spec Zf g₄]
      exact box_hypothesis hcube fr spec F₀ (fun e => exists_padding fr.k fr.X e) c d Zf hZ hk
        hfirst hlifts hF₀ hrel x y a r b s hxy har hbs hc hd hbd hP)
    hK0 hK

theorem specified_mean_decay_restricted (hcube : CubePhase) (hcorner : MissingCornerClosure)
    (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {C E : Type} [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ : IsControlFamily fr spec c d Zf) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase)
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop) (hG : IsCubeRestriction fr spec G)
    (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y → apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes (fun x' a b => restrictedSign fr spec Zf G x' y a b) x z)
        (K y x z))
    {A Eₓ B : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ Eₓ) (hB : 0 ≤ B)
    (hcard : (Fintype.card (C × E) : ℝ) ≤ Real.exp B)
    (hKmean : (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum fr.prefixAxes ≤ A * Real.exp (-Eₓ))
    (hweight : inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier ≤ A * Real.exp (-Eₓ)) :
    ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ≤
      2 * A * Real.exp (3 * B) * Real.exp (-Eₓ / 2 ^ (2 * fr.k + 2)) := by
  obtain ⟨T, hT, h₁, h₂⟩ := specified_mean_bound_restricted hcube hcorner fr spec F₀ c d Zf hZ hk
    hfirst hlifts hF₀ hrel G hG K hK0 hK
  have hlen : fr.prefixAxes.length = fr.k := length_axisList _ _
  rw [hlen] at h₁ h₂
  have hc0 : 0 ≤ inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier := by
    have h1 : 0 ≤ inverseSizeSum fr.prefixAxes := by
      unfold inverseSizeSum
      exact List.sum_nonneg fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 : 0 ≤ inverseSize fr.axisA.carrier := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h3 : 0 ≤ inverseSize fr.axisB.carrier := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  exact mean_decay (norm_nonneg _) (Nat.cast_nonneg _) hT hc0 hA hE hB
    (h₁.trans_eq (by ring)) h₂ hKmean hweight hcard

end B0198.Moment.Means
