module

public import B0198.Moment.Cube.UnramifiedLocal
public import B0198.Moment.Cube.LiftLabels
public import B0198.Moment.Cube.PrefixExistence
public import B0198.Moment.Local.Conditions

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open B0198.Cohomology hiding Place

variable {D : Datum} {T : Set (Space D.n)}

def cornerBit {k : ℕ} (ε : Local.Corner k) (e : Local.CubeGroup k) : ZMod 2 :=
  (∑ i, if ε.1 i then e.1 i else 0) + (if ε.2.1 then e.2.1 else 0) +
    (if ε.2.2 then e.2.2 else 0)

theorem cornerSign_eq {k : ℕ} (ε : Local.Corner k) (e : Local.CubeGroup k) :
    Local.cornerSign ε e = if cornerBit ε e = 0 then 1 else -1 := rfl

theorem cornerBit_add {k : ℕ} (ε : Local.Corner k) (e w : Local.CubeGroup k) :
    cornerBit ε (e + w) = cornerBit ε e + cornerBit ε w := by
  unfold cornerBit
  have h1 : ∀ i, (if ε.1 i then (e + w).1 i else 0) =
      (if ε.1 i then e.1 i else 0) + (if ε.1 i then w.1 i else 0) := by
    intro i
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
  simp only [Prod.snd_add, Prod.fst_add]
  split_ifs <;> ring

theorem cornerSign_add {k : ℕ} (ε : Local.Corner k) (e w : Local.CubeGroup k) :
    Local.cornerSign ε (e + w) = Local.cornerSign ε e * Local.cornerSign ε w := by
  have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rw [cornerSign_eq, cornerSign_eq, cornerSign_eq, cornerBit_add]
  rcases h01 (cornerBit ε e) with h | h <;> rcases h01 (cornerBit ε w) with h' | h' <;>
    rw [h, h'] <;> decide

theorem cubeGroup_add_self {k : ℕ} (w : Local.CubeGroup k) : w + w = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

theorem twistedAction_sum (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) {ι : Type} (s : Finset ι) (f : ι → Residue D T n) :
    twistedAction D T n a g (∑ i ∈ s, f i) = ∑ i ∈ s, twistedAction D T n a g (f i) := by
  unfold twistedAction
  rw [← residueHom_apply hT, map_sum, Finset.smul_sum]
  rfl

theorem twistedAction_zsmul (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (m : ℤ) (x : Residue D T n) :
    twistedAction D T n a g (m • x) = m • twistedAction D T n a g x := by
  unfold twistedAction
  rw [← residueHom_apply hT, map_zsmul, residueHom_apply, smul_comm]

theorem specialization_groupRingAction (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k n : ℕ}
    (ε : Local.Corner k) (a₀ : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (x : Local.GroupRing D T k n) :
    Local.specialization ε (Local.groupRingAction a₀ w g x) =
      Local.cornerSign ε w • twistedAction D T n a₀ g (Local.specialization ε x) := by
  unfold Local.specialization Local.groupRingAction
  rw [← Equiv.sum_comp (Equiv.addRight w)]
  simp only [Equiv.coe_addRight, add_assoc, cubeGroup_add_self, add_zero, cornerSign_add]
  rw [twistedAction_sum hT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [twistedAction_zsmul hT, smul_smul, mul_comm]

theorem specialization_twisted (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k n : ℕ}
    (ε : Local.Corner k) (a₀ a : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (hchar : ((quadraticCharacter D.L a g : ℤˣ) : ℤ) =
      ((quadraticCharacter D.L a₀ g : ℤˣ) : ℤ) * Local.cornerSign ε w)
    (x : Local.GroupRing D T k n) :
    Local.specialization ε (Local.groupRingAction a₀ w g x) =
      twistedAction D T n a g (Local.specialization ε x) := by
  rw [specialization_groupRingAction hT]
  unfold twistedAction
  rw [hchar, smul_smul, mul_comm]

theorem residueMap_twistedAction (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {m l : ℕ} (h : l ≤ m)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T m) :
    residueMap D T m l (twistedAction D T m a g x) =
      twistedAction D T l a g (residueMap D T m l x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T m l (twistedAction D T m a g (toResidue D T m y)) =
    twistedAction D T l a g (residueMap D T m l (toResidue D T m y))
  rw [twistedAction_mk hT, residueMap_mk h, residueMap_mk h, twistedAction_mk hT]

theorem eight_smul_eq_zero {j : ℕ} (x : Residue D T (j + 3))
    (h : residueMap D T (j + 3) j x = 0) : (8 : ℕ) • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T (j + 3) j (toResidue D T (j + 3) y) = 0 at h
  rw [residueMap_mk (by omega)] at h
  unfold toResidue at h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨w, hw, hyw⟩ := AddSubgroup.mem_map.mp h
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine AddSubgroup.mem_map.mpr ⟨w, hw, ?_⟩
  simp only [nsmulAddMonoidHom_apply] at hyw ⊢
  have e : (2 : ℕ) ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
  rw [AddSubgroup.coe_nsmul, ← hyw, e, mul_smul]

theorem two_pow_smul_eq_embed {j : ℕ} (x : Residue D T (j + 3)) (c : Residue D T 3)
    (h : residueMap D T (j + 3) 3 x = c) : (2 ^ j : ℕ) • x = embed D T j c := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T (j + 3) 3 (toResidue D T (j + 3) y) = c at h
  rw [residueMap_mk (by omega)] at h
  subst h
  obtain ⟨y', hy', e⟩ : ∃ y' : Lat D T, toResidue D T 3 y = toResidue D T 3 y' ∧
      embed D T j (toResidue D T 3 y) = toResidue D T (j + 3) (2 ^ j • y') :=
    Classical.epsilon_spec (p := fun x' => ∃ y' : Lat D T, toResidue D T 3 y = toResidue D T 3 y' ∧
      x' = toResidue D T (j + 3) (2 ^ j • y')) ⟨_, y, rfl, rfl⟩
  rw [e]
  change (2 ^ j : ℕ) • toResidue D T (j + 3) y = _
  unfold toResidue at hy' ⊢
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy'
  obtain ⟨w, hw, hyw⟩ := AddSubgroup.mem_map.mp hy'
  refine AddSubgroup.mem_map.mpr ⟨w, hw, ?_⟩
  simp only [nsmulAddMonoidHom_apply] at hyw ⊢
  have e2 : ((-(2 ^ j • y) + 2 ^ j • y' : Lat D T) : Space D.n) =
      2 ^ j • ((-y + y' : Lat D T) : Space D.n) := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, smul_add,
      smul_neg]
  rw [e2, ← hyw, smul_smul, ← pow_add]

theorem exists_corner_lift (d : LowDatum D) (a : SquareClass D.F) {j : ℕ} (hj : 3 ≤ j)
    (hP : PairingLaws d a j) (hC : ConditionLaws d a j hP)
    (c₃ : Gal(D.L/D.F) → Residue D d.lattice 3) (c : Gal(D.L/D.F) → Residue D d.lattice j)
    (hc : c ∈ representatives d j a) (hc₃ : ∀ g, residueMap D d.lattice j 3 (c g) = c₃ g)
    (u : Gal(D.L/D.F) → Residue D d.lattice (j + 3)) (hu : IsLocallyConstant u)
    (hred : ∀ g, residueMap D d.lattice (j + 3) j (u g) = c g)
    (y : ∀ v : Place D.F, decomposition D.L v → Residue D d.lattice (j + 3))
    (hy : ∀ v, y v ∈ localAllowed d (j + 3) a v)
    (hyred : ∀ v g, residueMap D d.lattice (j + 3) j (y v g) = c g.1) :
    ∃ l : Lift (conditionsL d a j hP hC) j (fun g => embed D d.lattice j (c₃ g)),
      l.u = u ∧ l.y = y := by
  have hT := lowLattice_stable d
  have h₁ : ∀ g : Gal(D.L/D.F), (2 ^ j : ℕ) • u g = embed D d.lattice j (c₃ g) := by
    intro g
    refine two_pow_smul_eq_embed _ _ ?_
    rw [← residueMap_comp (by omega : j ≤ j + 3) hj, hred, hc₃]
  have h₂ : ∀ g h : Gal(D.L/D.F),
      (8 : ℕ) • (u g + twistedAction D d.lattice (j + 3) a g (u h) - u (g * h)) = 0 := by
    intro g h
    refine eight_smul_eq_zero _ ?_
    rw [residueMap_sub (by omega), residueMap_add (by omega), residueMap_twistedAction hT
      (by omega), hred, hred, hred, hc.2.1 g h]
    abel
  have h₃ : ∀ (v : Place D.F) (g : decomposition D.L v), (8 : ℕ) • (u g.1 - y v g) = 0 := by
    intro v g
    refine eight_smul_eq_zero _ ?_
    rw [residueMap_sub (by omega), hred, hyred, sub_self]
  exact ⟨⟨u, hu, h₁, h₂, y, fun v => AddSubgroup.subset_closure (hy v), h₃⟩, rfl, rfl⟩

end B0198.Moment.Cube
