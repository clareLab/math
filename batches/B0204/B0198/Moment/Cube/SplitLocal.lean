module

public import B0198.Moment.Cube.InertiaValues

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem toResidue_eq_of_sub_mem {T : Set (Space D.n)} {m : ℕ} (y z : Lat D T)
    (h : (z : Space D.n) - y ∈ scaled D T m) : toResidue D T m y = toResidue D T m z := by
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-y + z : Lat D T) : Space D.n) = (z : Space D.n) - y := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact h

theorem split_mem_localAllowed (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    (q : PrimeIdeal D.F) (hqS : q ∉ D.S)
    (hk : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D d.lattice,
      D.ρ g y - y ∈ scaled D d.lattice (m + 1))
    (w : Residue D d.lattice m) (x : decomposition D.L (.inl q) → Residue D d.lattice m)
    (hx : ∀ g, x g = if quadraticCharacter D.L a g.1 = 1 then 0 else w) :
    x ∈ localAllowed d m a (.inl q) := by
  have hT := lowLattice_stable d
  obtain ⟨w₀, rfl⟩ := QuotientAddGroup.mk_surjective w
  let χ : Gal(D.L/D.F) → ℚ_[2] := fun g => (((quadraticCharacter D.L a g : ℤˣ) : ℤ) : ℚ_[2])
  have hχ1 : ∀ g, (χ g = 1 ∧ quadraticCharacter D.L a g = 1) ∨
      (χ g = -1 ∧ quadraticCharacter D.L a g ≠ 1) := by
    intro g
    rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h | h
    · left; exact ⟨by simp [χ, h], h⟩
    · right; exact ⟨by simp [χ, h], by rw [h]; decide⟩
  obtain ⟨v, hv⟩ : ∃ v : Space D.n, v = (-(1 / 2 : ℚ_[2])) • (w₀ : Space D.n) := ⟨_, rfl⟩
  have h2v : (2 : ℚ_[2]) • v = -(w₀ : Space D.n) := by
    rw [hv, smul_smul, show (2 : ℚ_[2]) * -(1 / 2) = -1 by norm_num, neg_one_smul]
  let W : decomposition D.L (.inl q) → Space D.n := fun g => χ g.1 • D.ρ g.1 v - v
  have hW_mul : ∀ g h, W (g * h) = W g + χ g.1 • D.ρ g.1 (W h) := by
    intro g h
    have e1 : χ (g * h).1 = χ g.1 * χ h.1 := by simp [χ, map_mul]
    have e2 : D.ρ (g * h).1 v = D.ρ g.1 (D.ρ h.1 v) := by
      rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    simp only [W]
    rw [e1, e2, map_sub, map_smul, smul_sub, smul_smul]
    abel
  have hdiff : ∀ g : decomposition D.L (.inl q), ∃ l ∈ Lat D d.lattice,
      D.ρ g.1 v - v = -((2 ^ m : ℕ) • l) := by
    intro g
    obtain ⟨l, hl, hle⟩ := AddSubgroup.mem_map.mp (hk g.1 g.2 w₀ w₀.2)
    refine ⟨l, hl, ?_⟩
    have hle' : ((2 : ℚ_[2]) ^ (m + 1)) • l = D.ρ g.1 w₀ - w₀ := by
      rw [← hle]
      show ((2 : ℚ_[2]) ^ (m + 1)) • l = (2 ^ (m + 1) : ℕ) • l
      rw [← Nat.cast_smul_eq_nsmul ℚ_[2]]
      norm_num
    have key : (2 : ℚ_[2]) • (D.ρ g.1 v - v) = (2 : ℚ_[2]) • -((2 ^ m : ℕ) • l) := by
      rw [smul_sub, ← map_smul, h2v, map_neg, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ_[2],
        smul_smul]
      have e : (2 : ℚ_[2]) * ((2 ^ m : ℕ) : ℚ_[2]) = 2 ^ (m + 1) := by
        push_cast
        ring
      rw [e, hle']
      abel
    exact smul_right_injective _ (two_ne_zero) key
  have good : ∀ g, ∃ h : W g ∈ Lat D d.lattice, toResidue D d.lattice m ⟨W g, h⟩ = x g := by
    intro g
    obtain ⟨l, hl, hle⟩ := hdiff g
    have hsc : (2 ^ m : ℕ) • l ∈ scaled D d.lattice m := AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩
    rcases hχ1 g.1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · have hWg : W g = -((2 ^ m : ℕ) • l) := by
        simp only [W, h1, one_smul, hle]
      have hmem : W g ∈ Lat D d.lattice := by
        rw [hWg]
        exact neg_mem (AddSubgroup.nsmul_mem _ hl _)
      refine ⟨hmem, ?_⟩
      rw [hx g]
      simp only [h1', ↓reduceIte]
      unfold toResidue
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      show W g ∈ scaled D d.lattice m
      rw [hWg]
      exact neg_mem hsc
    · have hWg : W g = (w₀ : Space D.n) + (2 ^ m : ℕ) • l := by
        have e : W g = -(D.ρ g.1 v - v) - (2 : ℚ_[2]) • v := by
          simp only [W, h1, neg_smul, one_smul, two_smul]
          abel
        rw [e, hle, h2v]
        abel
      have hmem : W g ∈ Lat D d.lattice := by
        rw [hWg]
        exact add_mem w₀.2 (AddSubgroup.nsmul_mem _ hl _)
      refine ⟨hmem, ?_⟩
      rw [hx g]
      simp only [h1', ↓reduceIte]
      refine (toResidue_eq_of_sub_mem _ _ ?_).symm
      show W g - (w₀ : Space D.n) ∈ scaled D d.lattice m
      rw [hWg, add_sub_cancel_left]
      exact hsc
  have hwc : Continuous fun g : Gal(D.L/D.F) => χ g • D.ρ g v - v := by
    have hχc : Continuous χ :=
      ((isLocallyConstant_quadraticCharacter (L := D.L) a).comp
        fun u : ℤˣ => ((u : ℤ) : ℚ_[2])).continuous
    exact (hχc.smul (D.cont.comp (continuous_id.prodMk continuous_const))).sub
      continuous_const
  let u : B0198.Twists.cocycles (localTwist D.L D.ρ (.inl q)
      ((quadraticCharacter D.L a).comp (decomposition D.L (.inl q)).subtype)) :=
    ⟨W, hwc.comp continuous_subtype_val, fun g h => hW_mul g h⟩
  refine ⟨u, fun h => absurd h hqS, fun _ => ?_, fun g => (good g).1,
    fun g => (good g).2.symm⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, fun g => rfl⟩

end B0198.Moment.Cube
