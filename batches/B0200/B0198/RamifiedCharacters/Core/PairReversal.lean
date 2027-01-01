module

public import B0198.RamifiedCharacters.Core.PhaseDecomposition
public import B0198.RamifiedCharacters.Core.InertiaReference
public import B0198.Moment.Means.Conditions

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters
open scoped Pointwise

variable {D : Datum}

theorem zmod_two_ne_iff (a b : ZMod 2) : a ≠ b ↔ a + b ≠ 0 := by
  revert a b
  decide

theorem zmod_two_pair (a b r c : ZMod 2) (h : a + r = c) : a + b = b + r + c := by
  subst h
  revert a b r
  decide

theorem ite_zero_zmod_two {α : Type} (x y : α) : (if (0 : ZMod 2) = 0 then x else y) = x := by
  simp

theorem ite_one_zmod_two {α : Type} (x y : α) : (if (1 : ZMod 2) = 0 then x else y) = y := by
  simp

theorem extendedDualAction_eq (d : LowDatum D) (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedDualAction d g l m = l (extendedAction d g⁻¹ m) := by
  obtain ⟨-, -, e0, eadd⟩ := extendedAction_laws d
  unfold extendedDualAction
  exact dual_apply (extendedAction d) eadd e0 g l m

theorem extendedAction_label (d : LowDatum D) {g : Gal(D.L/D.F)} {s : Residue D d.lattice 1}
    (hcol : d.column g = residueAction D d.lattice 1 g s - s) :
    extendedAction d g (s, 1) = (s, 1) := by
  rw [extendedAction_apply, ite_one_zmod_two, hcol]
  refine Prod.ext ?_ rfl
  show residueAction D d.lattice 1 g s + (residueAction D d.lattice 1 g s - s) = s
  have h : residueAction D d.lattice 1 g s + residueAction D d.lattice 1 g s = 0 := by
    calc _ = residueAction D d.lattice 1 g s + -residueAction D d.lattice 1 g s := by
          rw [residue_neg]
      _ = 0 := add_neg_cancel _
  rw [← add_sub_assoc, h, zero_sub, residue_neg]

theorem extendedDualAction_dualLift (d : LowDatum D) {g : Gal(D.L/D.F)}
    {s : Residue D d.lattice 1} {l : Residue D d.lattice 1 →+ ZMod 2}
    (hl : ∀ t, l (residueAction D d.lattice 1 g t - t) = 0)
    (hcol : d.column g = residueAction D d.lattice 1 g s - s) :
    extendedDualAction d g (dualLift d s l) = dualLift d s l := by
  have hx : ∀ x, l (residueAction D d.lattice 1 g x) = l x := fun x => by
    have h := hl x
    rwa [map_sub, sub_eq_zero] at h
  have key : ∀ m, dualLift d s l (extendedAction d g m) = dualLift d s l m := by
    rintro ⟨x, t⟩
    rw [extendedAction_apply, dualLift_apply, dualLift_apply]
    dsimp only
    rcases zmod_two_cases t with rfl | rfl
    · rw [ite_zero_zmod_two, add_zero, hx]
    · rw [ite_one_zmod_two, hcol, map_add, hl, add_zero, hx]
  have e : ∀ m, extendedAction d g (extendedAction d g⁻¹ m) = m := fun m => by
    rw [← (extendedAction_laws d).2.1, mul_inv_cancel, (extendedAction_laws d).1]
  refine AddMonoidHom.ext fun m => ?_
  rw [extendedDualAction_eq]
  calc dualLift d s l (extendedAction d g⁻¹ m)
      = dualLift d s l (extendedAction d g (extendedAction d g⁻¹ m)) := (key _).symm
    _ = dualLift d s l m := by rw [e]

theorem extendedAction_fullLabel {d : LowDatum D} {X : ℕ} {a : SquareClass D.F}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2} (hm : m ∈ fullLabels d X a zS)
    (p : oddSupportFinset D a) : extendedAction d (selPhi D.L p.1) (m p) = m p := by
  obtain ⟨⟨h2, hcol, -⟩, -⟩ := hm
  have e : m p = ((m p).1, 1) := Prod.ext rfl (h2 p)
  rw [e]
  exact extendedAction_label d (hcol p)

open scoped Classical in
theorem extendedDualAction_fullLabel {d : LowDatum D} {X : ℕ} {a : SquareClass D.F}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2} (hm : m ∈ fullLabels d X a zS)
    {l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)} (hl : l ∈ dualTuples d X a)
    (i : LargePosition D X a) :
    extendedDualAction d (selPhi D.L i.1.1) (dualLift d (m i.1).1 (l i)) =
      dualLift d (m i.1).1 (l i) := by
  obtain ⟨⟨-, hcol, -⟩, -⟩ := hm
  have hli := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl i)).2
  exact extendedDualAction_dualLift d (fun t => hli _ (mem_frobeniusImage.2 ⟨t, rfl⟩)) (hcol i.1)

theorem not_mem_matchingSet_iff {d : LowDatum D} {X : ℕ} {a : SquareClass D.F} {Dstar : ℝ}
    {m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2}
    {l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)} :
    l ∉ matchingSet d X a Dstar m ↔ ∃ i j : LargePosition D X a, IsFar X Dstar i.1.1 j.1.1 ∧
      ∃ σ : Gal(D.L/D.F), dualLift d (m j.1).1 (l j) (extendedAction d σ (m i.1)) +
        dualLift d (m i.1).1 (l i) (extendedAction d σ⁻¹ (m j.1)) ≠ 0 := by
  simp only [matchingSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hc
    refine h fun i j hij σ => ?_
    by_contra hne
    exact hc ⟨i, j, hij, σ, (zmod_two_ne_iff _ _).1 hne⟩
  · rintro ⟨i, j, hij, σ, hne⟩ h
    exact (zmod_two_ne_iff _ _).2 hne (h i j hij σ)

theorem pair_phase_reversal (hrow : Means.RowCharacters) (d : LowDatum D)
    {p q p' q' : PrimeIdeal D.F} {lp lq lp' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2}
    {mp mq mq' : Residue D d.lattice 1 × ZMod 2}
    (hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D)
    (hq : (2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D)
    (hp' : (2 : 𝓞 D.F) ∉ p'.asIdeal ∧ p' ∉ enlargedSet D)
    (hq' : (2 : 𝓞 D.F) ∉ q'.asIdeal ∧ q' ∉ enlargedSet D)
    (hpq : p ≠ q) (hpq' : p ≠ q') (hp'q : p' ≠ q) (hp'q' : p' ≠ q')
    (hlp : extendedDualAction d (selPhi D.L p) lp = lp)
    (hlp' : extendedDualAction d (selPhi D.L p') lp' = lp')
    (hmq : extendedAction d (selPhi D.L q) mq = mq)
    (hmq' : extendedAction d (selPhi D.L q') mq' = mq')
    (holdD : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L v,
        sectionExtendedDual d p lp g - sectionExtendedDual d p' lp' g =
          extendedDualAction d g x - x)
    (holdM : ∀ v : Place D.F, IsOld (enlargedSet D) v → ∃ x : Residue D d.lattice 1 × ZMod 2,
      ∀ g ∈ decomposition D.L v,
        sectionExtended d q mq g - sectionExtended d q' mq' g = extendedAction d g x - x) :
    lp (sectionExtended d q mq (selPhi D.L p)) + lq (sectionExtended d p mp (selPhi D.L q)) =
      lq (sectionExtended d p mp (selPhi D.L q)) +
          sectionExtendedDual d p lp (selPhi D.L q) mq +
        (lp' (sectionExtended d q' mq' (selPhi D.L p')) +
          sectionExtendedDual d p' lp' (selPhi D.L q') mq') := by
  obtain ⟨hrev, -, -⟩ := hrow D d
  exact zmod_two_pair _ _ _ _ (hrev p q p' q' lp lp' mq mq' hp hq hp' hq' hpq hpq' hp'q hp'q'
    hlp hlp' hmq hmq' holdD holdM)

theorem row_separation (hrow : Means.RowCharacters) (hS : D.S ⊆ enlargedSet D)
    (d : LowDatum D) {p p' q : PrimeIdeal D.F}
    {lp lp' lq : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2}
    {mp mp' mq : Residue D d.lattice 1 × ZMod 2}
    (hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D)
    (hp' : (2 : 𝓞 D.F) ∉ p'.asIdeal ∧ p' ∉ enlargedSet D)
    (hq : (2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D)
    (hpq : p ≠ q) (hp'q : p' ≠ q) (hpp' : p ≠ p')
    (hlp : extendedDualAction d (selPhi D.L p) lp = lp)
    (hlp' : extendedDualAction d (selPhi D.L p') lp' = lp')
    (hlq : extendedDualAction d (selPhi D.L q) lq = lq)
    (hmp : extendedAction d (selPhi D.L p) mp = mp)
    (hmp' : extendedAction d (selPhi D.L p') mp' = mp')
    (hmq : extendedAction d (selPhi D.L q) mq = mq) (k : Gal(D.L/D.F))
    (h5 : lq (extendedAction d k mp) + lp (extendedAction d k⁻¹ mq) ≠ 0) :
    k * selTau D.L p * k⁻¹ ∈ (residualField D d.lattice).fixingSubgroup ∧
      lq (sectionExtended d p mp (k * selTau D.L p * k⁻¹)) +
          sectionExtendedDual d p lp (k * selTau D.L p * k⁻¹) mq = 1 ∧
      lq (sectionExtended d p' mp' (k * selTau D.L p * k⁻¹)) +
          sectionExtendedDual d p' lp' (k * selTau D.L p * k⁻¹) mq = 0 := by
  obtain ⟨hτ, -⟩ := selTau_spec_of_odd (L := D.L) p hp.1
  obtain ⟨hP, hlies⟩ := primeAbove_spec (L := D.L) p
  have hρ : D.ρ (selTau D.L p) = 1 :=
    D.unram p (fun h => hp.2 (hS h)) _ hP hlies _ hτ
  obtain ⟨-, hrow2, -⟩ := hrow D d
  refine ⟨?_, ?_, ?_⟩
  · refine (mem_fixingSubgroup_residualField_iff (lattice_stable d) _).2 fun y _ => ?_
    have e1 : D.ρ (k * selTau D.L p * k⁻¹) = 1 := by
      rw [map_mul, map_mul, hρ, mul_one, ← map_mul D.ρ k k⁻¹, mul_inv_cancel, map_one]
    have e : D.ρ (k * selTau D.L p * k⁻¹) y - y = 0 := by
      rw [e1]
      simp
    rw [e]
    exact zero_mem _
  · obtain ⟨-, -, hconj, -⟩ := hrow2 p q lp lq mp mq hp hq hpq hlp hlq hmp hmq
    rcases zmod_two_cases (lq (extendedAction d k mp) + lp (extendedAction d k⁻¹ mq)) with h | h
    · exact absurd h h5
    · exact (hconj k).trans h
  · obtain ⟨-, -, -, hin⟩ := hrow2 p' q lp' lq mp' mq hp' hq hp'q hlp' hlq hmp' hmq
    have hl' : (k • primeAbove D.L p).LiesOver p.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have fix : k⁻¹ • algebraMap (𝓞 D.F) (𝓞 D.L) x = algebraMap (𝓞 D.F) (𝓞 D.L) x :=
        RingOfIntegers.ext ((k⁻¹).commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver (primeAbove D.L p) p.asIdeal x
    refine hin p hp hpp' _ (hP.smul k) hl' _ ?_
    rw [Ideal.inertia_smul]
    exact Subgroup.mem_map.mpr ⟨_, hτ, by simp⟩

end B0198.Moment
