module

public import B0198.RamifiedCharacters.Core.MatchingSets

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

open scoped Classical in
theorem card_missing_labels_le {P V : Type} [Fintype P] [DecidableEq P] [Fintype V]
    (Sol : P → Finset V) (J : Finset P) :
    (({s : P → V | (∀ p, s p ∈ Sol p) ∧ ∃ v, ∀ p ∈ J, s p ≠ v}.ncard : ℕ) : ℝ) ≤
      Fintype.card V * ((∏ p ∈ Finset.univ.filter (· ∉ J), ((Sol p).card : ℝ)) *
        ((Fintype.card V : ℝ) - 1) ^ J.card) := by
  rw [show {s : P → V | (∀ p, s p ∈ Sol p) ∧ ∃ v, ∀ p ∈ J, s p ≠ v} =
      ↑(Finset.univ.filter fun s : P → V => (∀ p, s p ∈ Sol p) ∧ ∃ v, ∀ p ∈ J, s p ≠ v) by
    ext s
    simp, Set.ncard_coe_finset]
  let box : V → Finset (P → V) := fun v =>
    Fintype.piFinset fun p => if p ∈ J then Finset.univ.erase v else Sol p
  have hsub : (Finset.univ.filter fun s : P → V => (∀ p, s p ∈ Sol p) ∧ ∃ v, ∀ p ∈ J, s p ≠ v) ⊆
      Finset.univ.biUnion box := by
    intro s hs
    obtain ⟨hsol, v, hv⟩ := (Finset.mem_filter.1 hs).2
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, Fintype.mem_piFinset.2 fun p => ?_⟩
    by_cases hp : p ∈ J
    · rw [ite_eq_left hp]
      exact Finset.mem_erase.2 ⟨hv p hp, Finset.mem_univ _⟩
    · rw [ite_eq_right hp]
      exact hsol p
  have hbox : ∀ v, ((box v).card : ℝ) = (∏ p ∈ Finset.univ.filter (· ∉ J), ((Sol p).card : ℝ)) *
      ((Fintype.card V : ℝ) - 1) ^ J.card := by
    intro v
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    simp only [box, Fintype.card_piFinset, Nat.cast_prod]
    rw [show (∏ p, (((if p ∈ J then Finset.univ.erase v else Sol p).card : ℕ) : ℝ)) =
        ∏ p, (if p ∈ J then ((Fintype.card V : ℝ) - 1) else ((Sol p).card : ℝ)) from
      Finset.prod_congr rfl fun p _ => by
        by_cases hp : p ∈ J
        · rw [ite_eq_left hp, ite_eq_left hp, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, Nat.cast_sub hV, Nat.cast_one]
        · rw [ite_eq_right hp, ite_eq_right hp]]
    rw [Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      mul_comm]
  calc _ ≤ ((Finset.univ.biUnion box).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ v, ((box v).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = _ := by rw [Finset.sum_congr rfl fun v _ => hbox v, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]

open scoped Classical in
theorem card_matching_le_two_intervals (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (Dstar : ℝ) (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (J₁ J₂ : Set (LargePosition D X a))
    (h₁ : AddSubgroup.closure {x | ∃ i ∈ J₁, ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (m i.1)} = ⊤)
    (h₂ : AddSubgroup.closure {x | ∃ i ∈ J₂, ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (m i.1)} = ⊤)
    (hfar : ∀ j : LargePosition D X a, (∀ i ∈ J₁, IsFar X Dstar i.1.1 j.1.1) ∨
      ∀ i ∈ J₂, IsFar X Dstar i.1.1 j.1.1) :
    ((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card ≤
      Nat.card (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) ^
        (2 * Nat.card (Set (Residue D d.lattice 1 × ZMod 2))) := by
  let _ : MulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2) := extendedMulAction d
  set Af := (dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m
  let lift : (LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) →
      LargePosition D X a → (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
    fun l i => dualLift d (m i.1).1 (l i)
  have hinj : Set.InjOn lift ↑Af := fun l _ l' _ e =>
    funext fun i => dualLift_injective d (m i.1).1 (congrFun e i)
  have hA : ∀ l' ∈ lift '' ↑Af, ∀ i j : LargePosition D X a, IsFar X Dstar i.1.1 j.1.1 →
      ∀ σ : Gal(D.L/D.F), l' j (σ • m i.1) = l' i (σ⁻¹ • m j.1) := by
    rintro _ ⟨l, hl, rfl⟩ i j hij σ
    exact (Finset.mem_filter.1 hl).2 i j hij σ
  have h := card_matching_le_two (fun i : LargePosition D X a => m i.1)
    (fun i j => IsFar X Dstar i.1.1 j.1.1) J₁ J₂ h₁ h₂ hfar _ hA
  rw [hinj.ncard_image, Set.ncard_coe_finset] at h
  exact h

open scoped Classical in
theorem card_matching_le_one_interval (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (Dstar : ℝ) (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (J : Set (LargePosition D X a))
    (hJ : AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (m i.1)} = ⊤) (W : ℕ)
    (hW : ∀ i ∈ J, {j : LargePosition D X a | ¬ IsFar X Dstar i.1.1 j.1.1}.ncard ≤ W) :
    ((dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m).card ≤
      Nat.card (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) ^
        (Nat.card (Set (Residue D d.lattice 1 × ZMod 2)) * (W + 1)) := by
  let _ : MulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2) := extendedMulAction d
  set Af := (dualTuples d X a).filter fun l => l ∈ matchingSet d X a Dstar m
  let lift : (LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) →
      LargePosition D X a → (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
    fun l i => dualLift d (m i.1).1 (l i)
  have hinj : Set.InjOn lift ↑Af := fun l _ l' _ e =>
    funext fun i => dualLift_injective d (m i.1).1 (congrFun e i)
  have hA : ∀ l' ∈ lift '' ↑Af, ∀ i j : LargePosition D X a, IsFar X Dstar i.1.1 j.1.1 →
      ∀ σ : Gal(D.L/D.F), l' j (σ • m i.1) = l' i (σ⁻¹ • m j.1) := by
    rintro _ ⟨l, hl, rfl⟩ i j hij σ
    exact (Finset.mem_filter.1 hl).2 i j hij σ
  have h := card_matching_le_one (fun i : LargePosition D X a => m i.1)
    (fun i j => IsFar X Dstar i.1.1 j.1.1) J hJ W hW _ hA
  rw [hinj.ncard_image, Set.ncard_coe_finset] at h
  exact h

theorem closure_eq_top_of_all_labels (d : LowDatum D) {ι : Type}
    (m : ι → Residue D d.lattice 1 × ZMod 2) (J : Set ι)
    (hm : ∀ i ∈ J, (m i).2 = 1) (hall : ∀ v : Residue D d.lattice 1, ∃ i ∈ J, (m i).1 = v) :
    AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i)} = ⊤ := by
  have hmem : ∀ v, ((v, 1) : Residue D d.lattice 1 × ZMod 2) ∈
      AddSubgroup.closure {x | ∃ i ∈ J, ∃ σ : Gal(D.L/D.F), x = extendedAction d σ (m i)} := by
    intro v
    obtain ⟨i, hi, hv⟩ := hall v
    apply AddSubgroup.subset_closure
    refine ⟨i, hi, 1, ?_⟩
    rw [(extendedAction_laws d).1]
    exact Prod.ext hv.symm (hm i hi).symm
  rw [eq_top_iff]
  rintro ⟨x, e⟩ -
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h01 e with rfl | rfl
  · have h := add_mem (hmem x) (hmem 0)
    have e' : ((x, 1) : Residue D d.lattice 1 × ZMod 2) + (0, 1) = (x, 0) :=
      Prod.ext (add_zero x) (show (1 : ZMod 2) + 1 = 0 by decide)
    rwa [e'] at h
  · exact hmem x

end B0198.Moment
