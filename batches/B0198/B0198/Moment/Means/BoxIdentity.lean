module

public import B0198.Moment.Means.AxisPoints
public import B0198.Moment.Cube.Conditions

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

open scoped Classical in
def specifiedPhase (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match fr.tupleAt x a b with
  | some t =>
    if fr.SatisfiesFixed spec t then
      toComplex (phaseValue fr.d (fr.twistAt t) (fr.k + 1) F₀
        (fr.labelledRepresentative t 3 spec.label))
    else 0
  | none => 0

theorem length_prefixAxes (fr : CubeFrame D) : fr.prefixAxes.length = fr.k :=
  length_axisList _ _

def prefixFlip (fr : CubeFrame D) (ε : Fin fr.prefixAxes.length → Bool) : Fin fr.k → Bool :=
  fun i => ε (Fin.cast (length_prefixAxes fr).symm i)

theorem flips_cast {m n : ℕ} (h : m = n) (ε : Fin m → Bool) :
    flips (fun i : Fin n => ε (Fin.cast h.symm i)) = flips ε := by
  subst h
  rfl

theorem sum_prefixFlip {M : Type} [AddCommMonoid M] (fr : CubeFrame D)
    (g : (Fin fr.k → Bool) → M) :
    ∑ ε : Fin fr.prefixAxes.length → Bool, g (prefixFlip fr ε) = ∑ e, g e :=
  Fintype.sum_equiv (Equiv.arrowCongr (finCongr (length_prefixAxes fr)) (Equiv.refl Bool)) _ _
    fun _ => rfl

theorem prefixFlip_surjective (fr : CubeFrame D) (e : Fin fr.k → Bool) :
    prefixFlip fr (fun j => e (Fin.cast (length_prefixAxes fr) j)) = e := by
  funext i
  rfl

theorem tupleAt_eq_some_iff (fr : CubeFrame D) (x : Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) (t : ActiveTuple fr.k D.F) :
    fr.tupleAt x a b = some t ↔ (∀ i, fr.prefixEntry x i = some (t.1 i)) ∧
      padding D fr.k fr.X fr.recordA a = some t.2.1 ∧
      padding D fr.k fr.X fr.recordB b = some t.2.2 := by
  unfold CubeFrame.tupleAt
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨fun i => (Option.some_get (h.1 i)).symm, (Option.some_get h.2.1).symm,
        (Option.some_get h.2.2).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext (funext fun i => Option.some_injective _ ((Option.some_get _).trans (h1 i)))
        (Prod.ext (Option.some_injective _ ((Option.some_get _).trans h2))
          (Option.some_injective _ ((Option.some_get _).trans h3)))
  · simp only [false_iff]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨fun i => by simp [h1 i], by simp [h2], by simp [h3]⟩

theorem prefixEntry_vertex (fr : CubeFrame D) (ε : Fin fr.prefixAxes.length → Bool)
    (x y : Points fr.prefixAxes) (i : Fin fr.k) :
    fr.prefixEntry (vertex fr.prefixAxes ε x y) i =
      if prefixFlip fr ε i then fr.prefixEntry y i else fr.prefixEntry x i :=
  (congrArg (padding D fr.k fr.X (fr.prefixRecords i))
    (pointValue_vertex fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) ε x y i)).trans
    (apply_ite (padding D fr.k fr.X (fr.prefixRecords i)) _ _ _)

theorem tupleAt_vertex (fr : CubeFrame D) {x y : Points fr.prefixAxes}
    {a r : fr.axisA.carrier} {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple fr.k D.F}
    (h₀ : fr.tupleAt x a b = some t₀) (h₁ : fr.tupleAt y r s = some t₁)
    (ε : Fin fr.prefixAxes.length → Bool) (α β : Bool) :
    fr.tupleAt (vertex fr.prefixAxes ε x y) (if α then r else a) (if β then s else b) =
      some (cubeCorner t₀ t₁ (prefixFlip fr ε, α, β)) := by
  rw [tupleAt_eq_some_iff] at h₀ h₁ ⊢
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [prefixEntry_vertex]
    by_cases hc : prefixFlip fr ε i = true
    · simp [cubeCorner, hc, h₁.1 i]
    · simp [cubeCorner, hc, h₀.1 i]
  · cases α
    · simp [cubeCorner, h₀.2.1]
    · simp [cubeCorner, h₁.2.1]
  · cases β
    · simp [cubeCorner, h₀.2.2]
    · simp [cubeCorner, h₁.2.2]

theorem cornerSign_sum {M : Type} [AddCommGroup M] {k : ℕ}
    (ψ : (Fin k → Bool) × Bool × Bool → M) :
    ∑ E, cornerSign E • ψ E = ∑ e, ((-1 : ℤ) ^ flips e) •
      (ψ (e, false, false) - ψ (e, true, false) - ψ (e, false, true) + ψ (e, true, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have h1 : cornerSign (e, true, true) = (-1 : ℤ) ^ flips e := by
    unfold cornerSign flips
    simp only [↓reduceIte]
    ring
  have h2 : cornerSign (e, true, false) = -(-1 : ℤ) ^ flips e := by
    unfold cornerSign flips
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have h3 : cornerSign (e, false, true) = -(-1 : ℤ) ^ flips e := by
    unfold cornerSign flips
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have h4 : cornerSign (e, false, false) = (-1 : ℤ) ^ flips e := by
    unfold cornerSign flips
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [h1, h2, h3, h4, neg_smul, neg_smul, smul_add, smul_sub, smul_sub]
  abel

theorem box_specifiedPhase (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    {t₀ t₁ : ActiveTuple fr.k D.F}
    (h₀ : fr.tupleAt x a b = some t₀) (h₁ : fr.tupleAt y r s = some t₁)
    (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀) x y) a r b s =
      toComplex (∑ E, cornerSign E • phaseValue fr.d (fr.twistAt (cubeCorner t₀ t₁ E)) (fr.k + 1)
        F₀ (fr.labelledRepresentative (cubeCorner t₀ t₁ E) 3 spec.label)) := by
  set ψ : (Fin fr.k → Bool) × Bool × Bool → B0198.Cohomology.Circle := fun E =>
    phaseValue fr.d (fr.twistAt (cubeCorner t₀ t₁ E)) (fr.k + 1) F₀
      (fr.labelledRepresentative (cubeCorner t₀ t₁ E) 3 spec.label) with hψ
  rw [box_derivative_eq _ _ x y a r b s (fun ε α β => ψ (prefixFlip fr ε, α, β))
    fun ε α β => by
      unfold specifiedPhase
      rw [tupleAt_vertex fr h₀ h₁ ε α β]
      simp only [hall, ↓reduceIte, hψ], cornerSign_sum]
  congr 1
  have hs : ∀ ε : Fin fr.prefixAxes.length → Bool,
      ((-1 : ℤ) ^ flips ε) • (ψ (prefixFlip fr ε, false, false) -
        ψ (prefixFlip fr ε, true, false) - ψ (prefixFlip fr ε, false, true) +
        ψ (prefixFlip fr ε, true, true)) =
      (fun e => ((-1 : ℤ) ^ flips e) • (ψ (e, false, false) - ψ (e, true, false) -
        ψ (e, false, true) + ψ (e, true, true))) (prefixFlip fr ε) := by
    intro ε
    have hf : flips (prefixFlip fr ε) = flips ε := flips_cast (length_prefixAxes fr) ε
    beta_reduce
    rw [hf]
  rw [Finset.sum_congr rfl fun ε _ => hs ε]
  exact sum_prefixFlip fr fun e => ((-1 : ℤ) ^ flips e) • (ψ (e, false, false) -
    ψ (e, true, false) - ψ (e, false, true) + ψ (e, true, true))

theorem box_specifiedPhase_eq (hcube : CubePhase) (fr : CubeFrame D) (spec : Specification fr)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    {t₀ t₁ : ActiveTuple fr.k D.F}
    (h₀ : fr.tupleAt x a b = some t₀) (h₁ : fr.tupleAt y r s = some t₁)
    (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (Z₁ Z₂ : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (hk : 7 ≤ fr.k) (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hd₁ : ∀ i, t₀.1 i ≠ t₁.1 i) (hd₂ : t₀.2.1 ≠ t₁.2.1) (hd₃ : t₀.2.2 ≠ t₁.2.2)
    (hf : PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f)
    (hZ₁ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1
      (fr.halfResidue spec.column.2.2.2.1) Z₁)
    (hZ₂ : fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2
      (fr.halfResidue spec.column.2.2.2.2) Z₂)
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀) x y) a r b s =
      ∏ l : Bool, (-1 : ℂ) ^ (fr.endpointPairing
        (Z₁ (selPhi D.L (if l then t₁.2.2 else t₀.2.2)))
        (fr.halfResidue spec.column.2.2.2.2)).val := by
  rw [box_specifiedPhase fr spec F₀ h₀ h₁ hall,
    hcube D fr spec t₀ t₁ f Z₁ Z₂ F₀ hk hfirst hlifts hd₁ hd₂ hd₃ hall hf hZ₁ hZ₂ hF₀ hrel,
    toComplex_sum]
  exact Finset.prod_congr rfl fun l _ => toComplex_half _

end B0198.Moment.Means
