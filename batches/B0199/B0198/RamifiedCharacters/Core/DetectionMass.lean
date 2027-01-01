module

public import B0198.RamifiedCharacters.Core.DetectionModules
import Mathlib.Analysis.Complex.Exponential

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

def ExponentialCountBound (D : Datum) (P : ℕ → SquareClass D.F → Prop) : Prop :=
  ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ᶠ X : ℕ in atTop,
    ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
      P X a}.ncard : ℝ) ≤ C₁ * X * Real.exp (-c * bOf X)

variable {D : Datum}

theorem exponentialCountBound_mono
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {P Q : ℕ → SquareClass D.F → Prop} (h : ∀ X a, P X a → Q X a)
    (hQ : ExponentialCountBound D Q) : ExponentialCountBound D P := by
  obtain ⟨c, C₁, hc, hC, hev⟩ := hQ
  refine ⟨c, C₁, hc, hC, ?_⟩
  filter_upwards [hev] with X hX
  have hle : {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
      P X a}.ncard ≤
      {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        Q X a}.ncard :=
    Set.ncard_le_ncard (fun a ha => ⟨ha.1, ha.2.1, h X a ha.2.2⟩)
      ((sample_finite (F := D.F) hfin X).subset fun a ha => ha.1)
  exact le_trans (by exact_mod_cast hle) hX

theorem exponentialCountBound_or
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {P Q : ℕ → SquareClass D.F → Prop} (hP : ExponentialCountBound D P)
    (hQ : ExponentialCountBound D Q) : ExponentialCountBound D (fun X a => P X a ∨ Q X a) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, e₁⟩ := hP
  obtain ⟨c₂, C₂, hc₂, hC₂, e₂⟩ := hQ
  refine ⟨min c₁ c₂, C₁ + C₂, lt_min hc₁ hc₂, by linarith, ?_⟩
  filter_upwards [e₁, e₂, eventually_ge_atTop 3] with X f₁ f₂ hX
  have hb := (bOf_pos hX).le
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
      (P X a ∨ Q X a)} ⊆
      {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧ P X a} ∪
      {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧ Q X a} := by
    rintro a ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have hfinU := ((sample_finite (F := D.F) hfin X).subset
    (t := {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧ P X a})
    fun a ha => ha.1).union ((sample_finite (F := D.F) hfin X).subset
    (t := {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧ Q X a})
    fun a ha => ha.1)
  have hcard := (Set.ncard_le_ncard hsub hfinU).trans (Set.ncard_union_le _ _)
  have m₁ : Real.exp (-c₁ * bOf X) ≤ Real.exp (-min c₁ c₂ * bOf X) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hb
    linarith)
  have m₂ : Real.exp (-c₂ * bOf X) ≤ Real.exp (-min c₁ c₂ * bOf X) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hb
    linarith)
  have hcard' : ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
      (P X a ∨ Q X a)}.ncard : ℝ) ≤
      ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        P X a}.ncard : ℝ) +
      ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        Q X a}.ncard : ℝ) := by exact_mod_cast hcard
  calc _ ≤ _ := hcard'
    _ ≤ C₁ * X * Real.exp (-c₁ * bOf X) + C₂ * X * Real.exp (-c₂ * bOf X) := add_le_add f₁ f₂
    _ ≤ C₁ * X * Real.exp (-min c₁ c₂ * bOf X) + C₂ * X * Real.exp (-min c₁ c₂ * bOf X) :=
        add_le_add (mul_le_mul_of_nonneg_left m₁ (mul_nonneg hC₁.le hX0))
          (mul_le_mul_of_nonneg_left m₂ (mul_nonneg hC₂.le hX0))
    _ = (C₁ + C₂) * X * Real.exp (-min c₁ c₂ * bOf X) := by ring

theorem exponentialCountBound_biUnion
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) {ι : Type}
    (s : Finset ι) (P : ι → ℕ → SquareClass D.F → Prop)
    (h : ∀ i ∈ s, ExponentialCountBound D (P i)) :
    ExponentialCountBound D (fun X a => ∃ i ∈ s, P i X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun X => ?_⟩
    have e : {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        ∃ i ∈ (∅ : Finset ι), P i X a} = ∅ := by
      ext a
      simp
    rw [e, Set.ncard_empty, Nat.cast_zero]
    positivity
  | insert j s hj ih =>
    refine exponentialCountBound_mono hfin (Q := fun X a => P j X a ∨ ∃ i ∈ s, P i X a)
      (fun X a hx => ?_) (exponentialCountBound_or hfin (h j (Finset.mem_insert_self j s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    obtain ⟨i, hi, hP⟩ := hx
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inl hP
    · exact Or.inr ⟨i, hi, hP⟩

theorem lattice_count
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) {T : Set (Space D.n)}
    (hTmem : T ∈ lowLattices D) :
    ExponentialCountBound D
      (fun X a => DetectionEvent D (residualField D T) (residueAction D T 1) X a) := by
  have hT : IsStableLattice D.ρ T := (lowLattices_spec D).1 T hTmem
  obtain ⟨M, hM⟩ := hT.1
  have : Finite (Residue D T 1) := Finite.of_injective _ (residueCoordinates_injective hT hM)
  exact detection_count hdet hS _ (finiteDimensional_residualField hT)
    (isGalois_residualField hT) (residueAction D T 1) (residueAction_one_of_stable hT)
    (residueAction_mul hT) (residueAction_zero_of_stable hT 1) (residueAction_add hT) _
    (isOpen_fixingSubgroup_residualField hT) (fun g hg x => residueAction_eq_of_mem hT hg x)
    le_rfl (fun p hp => inertia_le_fixingSubgroup hT hS hp)

theorem dual_count
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) {d : LowDatum D}
    (hd : HasReferencePair d) :
    ExponentialCountBound D
      (fun X a => DetectionEvent D (referenceField d) (dualAction D d.lattice) X a) := by
  have hT := lattice_stable d
  obtain ⟨M, hM⟩ := hT.1
  have : Finite (Residue D d.lattice 1) :=
    Finite.of_injective _ (residueCoordinates_injective hT hM)
  have : Finite (Residue D d.lattice 1 →+ ZMod 2) :=
    finite_addMonoidHom (U := Residue D d.lattice 1)
  have hda : ∀ g l x, dualAction D d.lattice g l x = l (residueAction D d.lattice 1 g⁻¹ x) :=
    fun g l x => by
      unfold dualAction
      exact dual_apply (residueAction D d.lattice 1) (residueAction_add hT)
        (residueAction_zero_of_stable hT 1) g l x
  obtain ⟨l1, lmul, l0, ladd⟩ :=
    dual_laws (residueAction D d.lattice 1) (residueAction_one_of_stable hT)
      (residueAction_mul hT) _ hda
  exact detection_count hdet hS _ (finiteDimensional_referenceField d hd)
    (isGalois_referenceField d hd) (dualAction D d.lattice) l1 lmul l0 ladd _
    (isOpen_fixingSubgroup_residualField hT)
    (dual_trivial _ _ hda _ fun g hg x => residueAction_eq_of_mem hT hg x)
    (fixingSubgroup_referenceField_le hd) (fun p hp => inertia_le_fixingSubgroup hT hS hp)

theorem extended_count
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) {d : LowDatum D}
    (hd : HasReferencePair d) :
    ExponentialCountBound D
      (fun X a => DetectionEvent D (referenceField d) (extendedAction d) X a) := by
  have hT := lattice_stable d
  obtain ⟨M, hM⟩ := hT.1
  have : Finite (Residue D d.lattice 1) :=
    Finite.of_injective _ (residueCoordinates_injective hT hM)
  obtain ⟨e1, emul, e0, eadd⟩ := extendedAction_laws d
  exact detection_count hdet hS _ (finiteDimensional_referenceField d hd)
    (isGalois_referenceField d hd) (extendedAction d) e1 emul e0 eadd _
    (isOpen_fixingSubgroup_residualField hT) (fun g hg m => extendedAction_trivial d hg m)
    (fixingSubgroup_referenceField_le hd) (fun p hp => inertia_le_fixingSubgroup hT hS hp)

theorem extendedDual_count
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) {d : LowDatum D}
    (hd : HasReferencePair d) :
    ExponentialCountBound D
      (fun X a => DetectionEvent D (referenceField d) (extendedDualAction d) X a) := by
  have hT := lattice_stable d
  obtain ⟨M, hM⟩ := hT.1
  have : Finite (Residue D d.lattice 1) :=
    Finite.of_injective _ (residueCoordinates_injective hT hM)
  have : Finite (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
    finite_addMonoidHom (U := Residue D d.lattice 1 × ZMod 2)
  obtain ⟨e1, emul, e0, eadd⟩ := extendedAction_laws d
  have hda : ∀ g l m, extendedDualAction d g l m = l (extendedAction d g⁻¹ m) :=
    fun g l m => by
      unfold extendedDualAction
      exact dual_apply (extendedAction d) eadd e0 g l m
  obtain ⟨l1, lmul, l0, ladd⟩ := dual_laws (extendedAction d) e1 emul _ hda
  exact detection_count hdet hS _ (finiteDimensional_referenceField d hd)
    (isGalois_referenceField d hd) (extendedDualAction d) l1 lmul l0 ladd _
    (isOpen_fixingSubgroup_residualField hT)
    (dual_trivial _ _ hda _ fun g hg m => extendedAction_trivial d hg m)
    (fixingSubgroup_referenceField_le hd) (fun p hp => inertia_le_fixingSubgroup hT hS hp)

theorem notDetGood'_count (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) :
    ExponentialCountBound D (fun X a => ¬ DetGood' D X a) := by
  classical
  refine exponentialCountBound_mono hfin (Q := fun X a =>
      (∃ T ∈ lowLattices D, DetectionEvent D (residualField D T) (residueAction D T 1) X a) ∨
      ∃ d ∈ (Finset.univ : Finset (LowDatum D)).filter HasReferencePair,
        DetectionEvent D (referenceField d) (dualAction D d.lattice) X a ∨
        DetectionEvent D (referenceField d) (extendedAction d) X a ∨
        DetectionEvent D (referenceField d) (extendedDualAction d) X a) ?_ ?_
  · intro X a h
    by_contra hne
    apply h
    refine ⟨fun T hT hE => hne (Or.inl ⟨T, hT, hE⟩), fun d hd => ⟨fun hE => ?_, fun hE => ?_,
      fun hE => ?_⟩⟩
    · exact hne (Or.inr ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, Or.inl hE⟩)
    · exact hne (Or.inr ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, Or.inr (Or.inl hE)⟩)
    · exact hne (Or.inr ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, Or.inr (Or.inr hE)⟩)
  · refine exponentialCountBound_or hfin
      (exponentialCountBound_biUnion hfin _ (fun T X a =>
        DetectionEvent D (residualField D T) (residueAction D T 1) X a)
        fun T hT => lattice_count hdet hS hT)
      (exponentialCountBound_biUnion hfin _ (fun d X a =>
        DetectionEvent D (referenceField d) (dualAction D d.lattice) X a ∨
        DetectionEvent D (referenceField d) (extendedAction d) X a ∨
        DetectionEvent D (referenceField d) (extendedDualAction d) X a) fun d hd => ?_)
    have hd' : HasReferencePair d := (Finset.mem_filter.1 hd).2
    exact exponentialCountBound_or hfin (dual_count hdet hS hd')
      (exponentialCountBound_or hfin (extended_count hdet hS hd')
        (extendedDual_count hdet hS hd'))

theorem mass_eq_ncard {F : Type} [Field F] [NumberField F]
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (P : SquareClass F → Prop) (X : ℕ) :
    mass Set.univ P X = ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ P a}.ncard : ℝ) /
      Nat.card (sample (Set.univ : Set (SquareClass F)) X) := by
  classical
  have := (sample_finite (F := F) hfin X).fintype
  rw [mass, average_eq_fintype_sum]
  congr 1
  have e : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ P a} =
      ((Finset.univ.filter fun x : sample (Set.univ : Set (SquareClass F)) X => P x.1).map
        (Function.Embedding.subtype _) : Set (SquareClass F)) := by
    ext a
    simp
    exact and_comm
  rw [e, Set.ncard_coe_finset, Finset.card_map, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold B0198.Sums.indicator
  split_ifs <;> simp

theorem pow_mul_exp_neg_le {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (M : ℕ) :
    b ^ M * Real.exp (-c * b) ≤ M.factorial / c ^ M := by
  have h := Real.pow_div_factorial_le_exp (c * b) (mul_nonneg hc.le hb) M
  have hpos : 0 < Real.exp (c * b) := Real.exp_pos _
  have hcM : 0 < c ^ M := pow_pos hc M
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ hcM, neg_mul, Real.exp_neg]
  calc b ^ M * (Real.exp (c * b))⁻¹ * c ^ M = (c ^ M * b ^ M) * (Real.exp (c * b))⁻¹ := by ring
    _ ≤ (Real.exp (c * b) * M.factorial) * (Real.exp (c * b))⁻¹ :=
        mul_le_mul_of_nonneg_right h (inv_nonneg.2 hpos.le)
    _ = M.factorial := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem detectionMass_of (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hdet : Arith.FrobeniusDetection)
    (hden : ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X)) : DetectionMass := by
  intro D M
  obtain ⟨c, C₁, hc, hC, hev⟩ := notDetGood'_count (D := D) hfin hdet (hbig D).1
  obtain ⟨c₀, hc₀, hN⟩ := hden D.F
  refine ⟨C₁ / c₀ * (M.factorial / c ^ M), ?_⟩
  filter_upwards [hev, hN, eventually_ge_atTop 3] with X hX hNX hX3
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hNpos : (0 : ℝ) < Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) :=
    lt_of_lt_of_le (mul_pos hc₀ hXpos) hNX
  have hb0 : 0 ≤ bOf X := (bOf_pos hX3).le
  have hsub : ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
      (Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals (regConst' D).1
        (regConst' D).2 X a ∧ ¬ DetGood' D X a)}.ncard : ℝ) ≤
      ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        ¬ DetGood' D X a}.ncard : ℝ) := by
    have hsubN : {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
        (Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals (regConst' D).1
          (regConst' D).2 X a ∧ ¬ DetGood' D X a)}.ncard ≤
        {a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
          ¬ DetGood' D X a}.ncard :=
      Set.ncard_le_ncard (fun a ha => ⟨ha.1, fewSmallPrimes_of_regular ha.2.1, ha.2.2⟩)
        ((sample_finite (F := D.F) hfin X).subset fun a ha => ha.1)
    exact_mod_cast hsubN
  have hC₀ : 0 ≤ C₁ / c₀ := div_nonneg hC.le hc₀.le
  have key : ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
      (Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals (regConst' D).1
        (regConst' D).2 X a ∧ ¬ DetGood' D X a)}.ncard : ℝ) /
      Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) ≤
      C₁ / c₀ * Real.exp (-c * bOf X) := by
    rw [div_le_iff₀ hNpos]
    calc _ ≤ C₁ * X * Real.exp (-c * bOf X) := hsub.trans hX
      _ = C₁ / c₀ * Real.exp (-c * bOf X) * (c₀ * X) := by
          rw [eq_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hc₀.ne']
          ring
      _ ≤ C₁ / c₀ * Real.exp (-c * bOf X) *
          Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) :=
        mul_le_mul_of_nonneg_left hNX (mul_nonneg hC₀ (Real.exp_pos _).le)
  rw [mass_eq_ncard hfin]
  calc _ ≤ C₁ / c₀ * Real.exp (-c * bOf X) * bOf X ^ M :=
        mul_le_mul_of_nonneg_right key (pow_nonneg hb0 M)
    _ = C₁ / c₀ * (bOf X ^ M * Real.exp (-c * bOf X)) := by ring
    _ ≤ C₁ / c₀ * (M.factorial / c ^ M) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hb0 hc M) hC₀

theorem firstMomentBoundsPaired_of_detection
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection)
    (hden : ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X))
    (hmean : FullCountMeans) (hrank : SmallRankOfDetection) (hreq : RequiredChoicesMass) :
    Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of hfin hbig hsup hmean (detectionMass_of hfin hbig hdet hden) hrank
    hreq

end B0198.Moment
