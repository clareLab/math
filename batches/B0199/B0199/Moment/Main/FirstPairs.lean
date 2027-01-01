module

public import B0199.Moment.Main.LabelFilters
public import B0199.Moment.Main.DetectionMass
public import B0198.RamifiedCharacters.Core.FirstPairsOn

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

open scoped Classical in
def zeroExtendedDualTuples (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F)) :
    Finset (P → (Residue D d.lattice 1 →+ ZMod D.p)) :=
  Fintype.piFinset fun x : P => Finset.univ.filter fun l : Residue D d.lattice 1 →+ ZMod D.p =>
    if IsLargePrime H x.1 then l ∈ annFinset D.p (frobeniusMap d x.1).range else l = 0

def OffendingOn (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ) (s : P → Residue D d.lattice 1)
    (l : P → (Residue D d.lattice 1 →+ ZMod D.p)) (p q : PrimeIdeal D.F) : Prop :=
  ∃ (hp : p ∈ P) (hq : q ∈ P), IsLargePrime H p ∧ IsLargePrime H q ∧ IsFarP H Dstar p q ∧
    ∃ σ : Gal(D.L/D.F),
      γ p * dualLift d (s ⟨q, hq⟩) (l ⟨q, hq⟩) (extendedAction d σ (s ⟨p, hp⟩, 1)) +
        γ q * cyclotomicModP D σ *
          dualLift d (s ⟨p, hp⟩) (l ⟨p, hp⟩) (extendedAction d σ⁻¹ (s ⟨q, hq⟩, 1)) ≠ 0

open scoped Classical in
def firstPairTerm (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (Dstar : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (p q : PrimeIdeal D.F) : ℝ :=
  ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset.filter (fun s => s ∈ labelFilter H a),
    ∑ l ∈ (zeroExtendedDualTuples d H P).filter
        (fun l => B0198.Moment.IsFirstPair (logLevel H) (OffendingOn d H P γ Dstar s l) p q),
      (ZMod.stdAddChar (∑ x, l x (secondValue d γ zS x s)) : ℂ).re

theorem cyclotomicModP_mul_inv (σ : Gal(D.L/D.F)) :
    cyclotomicModP D σ * cyclotomicModP D σ⁻¹ = 1 := by
  rw [← cyclotomicModP_mul, mul_inv_cancel, cyclotomicModP_one]

theorem offendingOn_symm {d : LowDatum D} {H : ℝ} {P : Finset (PrimeIdeal D.F)}
    {γ : PrimeIdeal D.F → ZMod D.p} {Dstar : ℝ} {s : P → Residue D d.lattice 1}
    {l : P → (Residue D d.lattice 1 →+ ZMod D.p)} {p q : PrimeIdeal D.F}
    (h : OffendingOn d H P γ Dstar s l p q) : OffendingOn d H P γ Dstar s l q p := by
  obtain ⟨hp, hq, hpL, hqL, hf, σ, hσ⟩ := h
  refine ⟨hq, hp, hqL, hpL, ?_, σ⁻¹, ?_⟩
  · unfold IsFarP at hf ⊢
    rwa [abs_sub_comm]
  · intro h0
    apply hσ
    rw [inv_inv] at h0
    set A := dualLift d (s ⟨q, hq⟩) (l ⟨q, hq⟩) (extendedAction d σ (s ⟨p, hp⟩, 1))
    set B := dualLift d (s ⟨p, hp⟩) (l ⟨p, hp⟩) (extendedAction d σ⁻¹ (s ⟨q, hq⟩, 1))
    have hk := cyclotomicModP_mul_inv (D := D) σ
    linear_combination (cyclotomicModP D σ) * h0 - (γ p * A) * hk

theorem not_offendingOn_self {d : LowDatum D} {H : ℝ} {P : Finset (PrimeIdeal D.F)}
    {γ : PrimeIdeal D.F → ZMod D.p} {Dstar : ℝ} (hD : 0 < Dstar)
    (s : P → Residue D d.lattice 1) (l : P → (Residue D d.lattice 1 →+ ZMod D.p))
    (p : PrimeIdeal D.F) : ¬ OffendingOn d H P γ Dstar s l p p := by
  rintro ⟨-, -, -, -, hf, -⟩
  unfold IsFarP at hf
  rw [sub_self, abs_zero] at hf
  linarith

open scoped Classical in
def zeroExtend {F : Type} [Field F] [NumberField F] {H : ℝ} {P : Finset (PrimeIdeal F)}
    {V : Type} [Zero V] (l : LargePosition H P → V) (x : P) : V :=
  if h : IsLargePrime H x.1 then l ⟨x, h⟩ else 0

theorem zeroExtend_of_large {F : Type} [Field F] [NumberField F] {H : ℝ}
    {P : Finset (PrimeIdeal F)} {V : Type} [Zero V] (l : LargePosition H P → V) (x : P)
    (h : IsLargePrime H x.1) : zeroExtend l x = l ⟨x, h⟩ :=
  dite_eq_left h

theorem zeroExtend_of_not_large {F : Type} [Field F] [NumberField F] {H : ℝ}
    {P : Finset (PrimeIdeal F)} {V : Type} [Zero V] (l : LargePosition H P → V) (x : P)
    (h : ¬ IsLargePrime H x.1) : zeroExtend l x = 0 :=
  dite_eq_right h

theorem zeroExtend_restrict {F : Type} [Field F] [NumberField F] {H : ℝ}
    {P : Finset (PrimeIdeal F)} {V : Type} [Zero V] (l : LargePosition H P → V) :
    (fun i : LargePosition H P => zeroExtend l i.1) = l :=
  funext fun i => zeroExtend_of_large l i.1 i.2

open scoped Classical in
theorem sum_zeroExtend {F : Type} [Field F] [NumberField F] {H : ℝ}
    {P : Finset (PrimeIdeal F)} {V M : Type} [AddCommMonoid V] [AddCommMonoid M]
    (l : LargePosition H P → (V →+ M)) (v : P → V) :
    ∑ x, zeroExtend l x (v x) = ∑ i : LargePosition H P, l i (v i.1) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : P => IsLargePrime H x.1)]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_eq_zero fun x _ => ?_)).trans (add_zero _)
  · rw [zeroExtend_of_large l i.1 i.2]
  · rw [zeroExtend_of_not_large l x.1 x.2, AddMonoidHom.zero_apply]

open scoped Classical in
theorem offMatchingOn_eq_sum_firstPairTerm (d : LowDatum D) (H : ℝ)
    (P : Finset (PrimeIdeal D.F)) (γ : PrimeIdeal D.F → ZMod D.p) {Dstar : ℝ} (hD : 0 < Dstar)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (hkey : Set.InjOn (logLevel H) {p | p ∈ P ∧ IsLargePrime H p}) :
    offMatchingOn d H P γ Dstar a zS =
      ∑ p ∈ P, ∑ q ∈ P.erase p, firstPairTerm d H P γ Dstar a zS p q := by
  unfold offMatchingOn firstPairTerm
  conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∑ l ∈ (dualTuples d H P).filter (fun l => l ∉ matchingSet d H P γ Dstar s),
      (ZMod.stdAddChar (∑ i, l i (secondValue d γ zS i.1 s)) : ℂ).re =
      ∑ l ∈ (zeroExtendedDualTuples d H P).filter
          (fun l => ∃ p q, OffendingOn d H P γ Dstar s l p q),
        (ZMod.stdAddChar (∑ x, l x (secondValue d γ zS x s)) : ℂ).re := by
    refine Finset.sum_nbij' zeroExtend (fun l i => l i.1) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases h : IsLargePrime H x.1
        · rw [ite_eq_left h, zeroExtend_of_large l x h]
          exact Fintype.mem_piFinset.1 hl1 ⟨x, h⟩
        · rw [ite_eq_right h, zeroExtend_of_not_large l x h]
      · by_contra hc
        refine hl2 fun i j hij σ => ?_
        by_contra hne
        refine hc ⟨i.1.1, j.1.1, i.1.2, j.1.2, i.2, j.2, hij, σ, ?_⟩
        show γ i.1.1 * dualLift d (s j.1) (zeroExtend l j.1) (extendedAction d σ (s i.1, 1)) +
          γ j.1.1 * cyclotomicModP D σ *
            dualLift d (s i.1) (zeroExtend l i.1) (extendedAction d σ⁻¹ (s j.1, 1)) ≠ 0
        rw [zeroExtend_of_large l j.1 j.2, zeroExtend_of_large l i.1 i.2]
        exact hne
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · have h := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 i.1)).2
        rwa [ite_eq_left i.2] at h
      · obtain ⟨p, q, hp, hq, hpL, hqL, hf, σ, hσ⟩ := hl2
        intro h
        exact hσ (h ⟨⟨p, hp⟩, hpL⟩ ⟨⟨q, hq⟩, hqL⟩ hf σ)
    · intro l _
      exact zeroExtend_restrict l
    · intro l hl
      obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
      funext x
      by_cases h : IsLargePrime H x.1
      · rw [zeroExtend_of_large _ x h]
      · rw [zeroExtend_of_not_large _ x h]
        have h' := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 x)).2
        rw [ite_eq_right h] at h'
        exact h'.symm
    · intro l _
      rw [sum_zeroExtend]
  rw [e]
  exact B0198.Moment.sum_eq_sum_firstPairs_on P hkey (fun l => OffendingOn d H P γ Dstar s l)
    (fun l p q h => ⟨h.1, h.2.1⟩) (fun l p q h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩⟩)
    (fun l p q h => offendingOn_symm h) (fun l p => not_offendingOn_self hD s l p) _ _

end B0199.Moment
