module

public import B0198.RamifiedCharacters.Core.MatchingSets

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem apply_zmod_smul {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (l : V →+ ZMod 2)
    (c : ZMod 2) (s : V) : l (c • s) = l s * c := by
  rcases zmod_two_cases c with rfl | rfl
  · rw [zero_smul, map_zero, mul_zero]
  · rw [one_smul, mul_one]

theorem apply_secondValue (d : LowDatum D) {a : SquareClass D.F}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (p : oddSupportFinset D a)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (l : Residue D d.lattice 1 →+ ZMod 2) :
    l (secondValue d zS p m) =
      dualLift d (m p).1 l (zS (selPhi D.L p.1)) +
        ∑ q, dualLift d (m p).1 l (sectionExtended d q.1 (m q) (selPhi D.L p.1)) -
          l (frobeniusOffset d p.1 (m p).1) := by
  unfold secondValue
  rw [← map_sum, ← map_add, dualLift_apply, map_sub, map_add, apply_zmod_smul]

open scoped Classical in
theorem sum_apply_secondValue (d : LowDatum D) (X : ℕ) {a : SquareClass D.F}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) :
    ∑ i, l i (secondValue d zS i.1 m) =
      ∑ i, (dualLift d (m i.1).1 (l i) (zS (selPhi D.L i.1.1)) -
          l i (frobeniusOffset d i.1.1 (m i.1).1)) +
        ∑ i, ∑ q, dualLift d (m i.1).1 (l i) (sectionExtended d q.1 (m q) (selPhi D.L i.1.1)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_secondValue]
  ring

theorem sum_subtype_split {α M : Type} [AddCommMonoid M] [Fintype α] [DecidableEq α]
    (Q : α → Prop) [DecidablePred Q] (f : α → M) (i : {x // Q x}) :
    ∑ x, f x = f i.1 + ∑ x ∈ Finset.univ.filter (fun x => ¬ Q x), f x +
      ∑ j ∈ Finset.univ.erase i, f j.1 := by
  have h1 : ∑ x ∈ Finset.univ.filter Q, f x = ∑ j : {x // Q x}, f j.1 :=
    Finset.sum_subtype (Finset.univ.filter Q) (fun x => by simp) f
  have h2 : ∑ j : {x // Q x}, f j.1 = f i.1 + ∑ j ∈ Finset.univ.erase i, f j.1 :=
    (Finset.add_sum_erase _ (fun j : {x // Q x} => f j.1) (Finset.mem_univ i)).symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q f, h1, h2]
  abel

open scoped Classical in
theorem sum_apply_secondValue_pairs (d : LowDatum D) (X : ℕ) {a : SquareClass D.F}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) :
    ∑ i, l i (secondValue d zS i.1 m) =
      ∑ i, (dualLift d (m i.1).1 (l i) (zS (selPhi D.L i.1.1)) -
          l i (frobeniusOffset d i.1.1 (m i.1).1) +
        dualLift d (m i.1).1 (l i) (sectionExtended d i.1.1 (m i.1) (selPhi D.L i.1.1)) +
        ∑ q ∈ Finset.univ.filter (fun q : oddSupportFinset D a => q.1 ∉ largePrimes D X a),
          dualLift d (m i.1).1 (l i) (sectionExtended d q.1 (m q) (selPhi D.L i.1.1))) +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          dualLift d (m i.1).1 (l i) (sectionExtended d j.1.1 (m j.1) (selPhi D.L i.1.1)) := by
  rw [sum_apply_secondValue, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_subtype_split (fun q : oddSupportFinset D a => q.1 ∈ largePrimes D X a)
    (fun q => dualLift d (m i.1).1 (l i) (sectionExtended d q.1 (m q) (selPhi D.L i.1.1))) i]
  abel

end B0198.Moment
