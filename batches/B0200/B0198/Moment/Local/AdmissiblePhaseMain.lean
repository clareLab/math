module

public import B0198.Moment.Local.AdmissiblePhaseProof

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum} {T : Set (Space D.n)}

theorem levelForm_zero_right (d : LowDatum D) (j : ℕ) (x : Residue D d.lattice (j + 3)) :
    levelForm d j x 0 = 0 := by
  have e := levelForm_add_right d j x 0 0
  rw [add_zero] at e
  exact left_eq_add.mp e

theorem levelForm_zero_left (d : LowDatum D) (j : ℕ) (z : Residue D d.lattice (j + 3)) :
    levelForm d j 0 z = 0 := by
  have e := levelForm_add_left d j 0 0 z
  rw [add_zero] at e
  exact left_eq_add.mp e

theorem levelForm_neg_right (d : LowDatum D) (j : ℕ) (x y : Residue D d.lattice (j + 3)) :
    levelForm d j x (-y) = -levelForm d j x y := by
  rw [eq_neg_iff_add_eq_zero, ← levelForm_add_right, neg_add_cancel, levelForm_zero_right]

theorem levelForm_neg_left (d : LowDatum D) (j : ℕ) (x y : Residue D d.lattice (j + 3)) :
    levelForm d j (-x) y = -levelForm d j x y := by
  rw [eq_neg_iff_add_eq_zero, ← levelForm_add_left, neg_add_cancel, levelForm_zero_left]

theorem twisted_neg {k : ℕ} {a : SquareClass D.F} (hl : ActionLaws T k a) (g : Gal(D.L/D.F))
    (y : Residue D T k) :
    twistedAction D T k a g (-y) = -twistedAction D T k a g y := by
  rw [eq_neg_iff_add_eq_zero, ← hl.2.2.2, neg_add_cancel, hl.2.2.1]

theorem cup_generator (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (v : Place D.F)
    {x y : decomposition D.L v → Residue D d.lattice (j + 3)}
    (hx : x ∈ localAllowed d (j + 3) a v) (hy : y ∈ localAllowed d (j + 3) a v) :
    B0198.Cohomology.IsBoundary (G := (localModule D v).G) (M := (localModule D v).A)
      (fun g h => levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))) := by
  by_cases hv : IsOld D.S v
  · exact cup_old d a j v hv hx hy
  · exact cup_new d a j v hv hx hy

theorem isBoundary_congr {v : Place D.F} {c c' : (localModule D v).Two}
    (h : B0198.Cohomology.IsBoundary c) (e : ∀ g k : decomposition D.L v, c' g k = c g k) :
    B0198.Cohomology.IsBoundary c' := by
  have : c' = c := funext fun g => funext fun k => e g k
  rw [this]
  exact h

theorem cup_allowed (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (v : Place D.F)
    {x y : decomposition D.L v → Residue D d.lattice (j + 3)}
    (hx : x ∈ allowedGroup d (j + 3) a v) (hy : y ∈ allowedGroup d (j + 3) a v) :
    B0198.Cohomology.IsBoundary (G := (localModule D v).G) (M := (localModule D v).A)
      (fun g h => levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))) := by
  have hl := actionLaws (lowDatum_stable d).2 (j + 3) a
  have right : ∀ {x}, x ∈ localAllowed d (j + 3) a v →
      B0198.Cohomology.IsBoundary (G := (localModule D v).G) (M := (localModule D v).A)
        (fun g h => levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))) := by
    intro x hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact cup_generator d a j v hx hy
    | zero =>
      refine isBoundary_congr (isBoundary_zero (D := D) v) fun g h => ?_
      show levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 0) = 0
      rw [hl.2.2.1, levelForm_zero_right]
    | add y z _ _ hy hz =>
      refine isBoundary_congr (isBoundary_add hy hz) fun g h => ?_
      show levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h + z h)) =
        levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h)) +
          levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (z h))
      rw [hl.2.2.2, levelForm_add_right]
    | neg y _ hy =>
      refine isBoundary_congr (isBoundary_neg hy) fun g h => ?_
      show levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (-y h)) =
        -levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))
      rw [twisted_neg hl, levelForm_neg_right]
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact right hx
  | zero =>
    exact isBoundary_congr (isBoundary_zero (D := D) v) fun g h => levelForm_zero_left d j _
  | add x z _ _ hx hz =>
    exact isBoundary_congr (isBoundary_add hx hz) fun g h => levelForm_add_left d j _ _ _
  | neg x _ hx =>
    exact isBoundary_congr (isBoundary_neg hx) fun g h => levelForm_neg_left d j _ _

theorem conditionLaws (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j) :
    ConditionLaws d a j h :=
  ⟨fun v _ hu => allowedGroup_crossed d (j + 3) a v h.1 hu,
    fun v _ _ hu hw => cup_allowed d a j v hu hw⟩

theorem scaled_mono {k l : ℕ} (hkl : l ≤ k) {y : Space D.n} (hy : y ∈ scaled D T k) :
    y ∈ scaled D T l := by
  obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨(2 ^ (k - l) : ℕ) • z, nsmul_mem hz _, ?_⟩
  change (2 ^ l : ℕ) • (2 ^ (k - l) : ℕ) • z = (2 ^ k : ℕ) • z
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hkl]

theorem residueMap_mk {k l : ℕ} (hkl : l ≤ k) (y : Lat D T) :
    residueMap D T k l (toResidue D T k y) = toResidue D T l y := by
  let p := fun x' => ∃ y₀ : Lat D T, toResidue D T k y = toResidue D T k y₀ ∧
    x' = toResidue D T l y₀
  obtain ⟨y₀, h1, h2⟩ := Classical.epsilon_spec (p := p) ⟨_, y, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [h2, toResidue_eq_iff]
  rw [toResidue_eq_iff] at h1
  have e := scaled_mono hkl (neg_mem h1)
  rwa [neg_sub] at e

theorem embed_mk (j : ℕ) (y : Lat D T) :
    embed D T j (toResidue D T 3 y) = toResidue D T (j + 3) ((2 ^ j : ℕ) • y) := by
  let p := fun x' => ∃ y₀ : Lat D T, toResidue D T 3 y = toResidue D T 3 y₀ ∧
    x' = toResidue D T (j + 3) ((2 ^ j : ℕ) • y₀)
  obtain ⟨y₀, h1, h2⟩ := Classical.epsilon_spec (p := p) ⟨_, y, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [h2, toResidue_eq_iff]
  rw [toResidue_eq_iff] at h1
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h1
  refine AddSubgroup.mem_map.mpr ⟨-z, neg_mem hz, ?_⟩
  change (2 ^ (j + 3) : ℕ) • -z = (2 ^ j : ℕ) • (y : Space D.n) - (2 ^ j : ℕ) • (y₀ : Space D.n)
  rw [← nsmul_sub, ← neg_sub, ← e]
  change (2 ^ (j + 3) : ℕ) • -z = (2 ^ j : ℕ) • -((2 ^ 3 : ℕ) • z)
  rw [smul_neg, smul_neg, smul_smul, ← pow_add]

theorem exact_level (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j) :
    (pairingL d a j h).IsExactLevel j := by
  intro x
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (2 ^ j : ℕ) • toResidue D d.lattice (j + 3) x₁ = 0 ↔
    ∃ y, toResidue D d.lattice (j + 3) x₁ = (8 : ℕ) • y
  have zero (w : Lat D d.lattice) : toResidue D d.lattice (j + 3) w = 0 ↔
      (w : Space D.n) ∈ scaled D d.lattice (j + 3) := by
    unfold toResidue
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro hx
    have hm : (2 ^ j : ℕ) • toResidue D d.lattice (j + 3) x₁ =
        toResidue D d.lattice (j + 3) ((2 ^ j : ℕ) • x₁) :=
      (map_nsmul (QuotientAddGroup.mk' _) _ _).symm
    rw [hm] at hx
    obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp ((zero _).mp hx)
    refine ⟨toResidue D d.lattice (j + 3) ⟨z, hz⟩, ?_⟩
    unfold toResidue
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    apply Subtype.ext
    change (x₁ : Space D.n) = (8 : ℕ) • z
    have e' : ((2 ^ j : ℕ) : ℚ_[2]) • (x₁ : Space D.n) =
        ((2 ^ j : ℕ) : ℚ_[2]) • ((8 : ℕ) • z) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_smul]
      change _ = (2 ^ j * 8 : ℕ) • z
      rw [show 2 ^ j * 8 = 2 ^ (j + 3) by rw [pow_add]; norm_num]
      exact e.symm
    exact smul_right_injective (Space D.n)
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) e'
  · rintro ⟨y, hy⟩
    rw [hy]
    obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [smul_smul, ← QuotientAddGroup.mk_nsmul]
    refine (zero _).mpr (AddSubgroup.mem_map.mpr ⟨y₁, y₁.2, ?_⟩)
    change (2 ^ (j + 3) : ℕ) • (y₁ : Space D.n) = (2 ^ j * 8 : ℕ) • (y₁ : Space D.n)
    rw [pow_add]
    norm_num

theorem full_lift (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j)
    (h' : ConditionLaws d a j h) (c : Gal(D.L/D.F) → Residue D d.lattice 3)
    (hl : HasLift d 3 (j + 3) a c) :
    B0198.Cohomology.FullLift (conditionsL d a j h h') j
      (fun g => embed D d.lattice j (c g)) := by
  obtain ⟨c', ⟨hcl, hcc, hloc⟩, hred⟩ := hl
  have red (g : Gal(D.L/D.F)) : (2 ^ j : ℕ) • c' g = embed D d.lattice j (c g) := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (c' g)
    rw [← hred g, ← hy]
    change (2 ^ j : ℕ) • toResidue D d.lattice (j + 3) y =
      embed D d.lattice j (residueMap D d.lattice (j + 3) 3 (toResidue D d.lattice (j + 3) y))
    rw [residueMap_mk (by omega), embed_mk]
    exact (QuotientAddGroup.mk_nsmul _ _ _).symm
  have diff : (pairingL d a j h).differential c' = 0 := by
    funext g k
    exact sub_eq_zero.mpr (hcc g k).symm
  have cr : ∀ g k, (8 : ℕ) • (pairingL d a j h).differential c' g k = 0 := fun g k => by
    rw [diff]
    exact smul_zero _
  refine ⟨⟨c', hcl, red, cr, fun v g => c' g.1, fun v => AddSubgroup.subset_closure (hloc v),
    fun v g => ?_⟩, diff, fun v g => rfl⟩
  change (8 : ℕ) • (c' g.1 - c' g.1) = 0
  rw [sub_self, smul_zero]

theorem admissible_phase : AdmissiblePhase := by
  intro D d a j _
  have h := pairingLaws d a j
  exact ⟨h, conditionLaws d a j h, exact_level d a j h,
    fun c _ hl => full_lift d a j h (conditionLaws d a j h) c hl⟩

end B0198.Moment.Local
