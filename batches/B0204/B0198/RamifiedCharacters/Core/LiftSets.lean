module

public import B0198.RamifiedCharacters.Core.LocalColumnLaws
public import B0198.Moment.LiftConditions

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum}

theorem space_dimension_pos (D : Datum) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · refine absurd (LinearMap.ext fun x => LinearMap.ext fun y => ?_) D.ne
    have hx : x = 0 := funext fun i => absurd i.2 (by omega)
    have hy : y = 0 := funext fun i => absurd i.2 (by omega)
    rw [hx, hy]
    simp
  · exact h

theorem toResidue_zero (T : Set (Space D.n)) (k : ℕ) : toResidue D T k 0 = 0 :=
  (toResidue_eq_zero_iff k 0).2 (zero_mem _)

theorem residue_zero_eq (T : Set (Space D.n)) (x y : Residue D T 0) : x = y := by
  obtain ⟨x₁, rfl⟩ := exists_toResidue 0 x
  obtain ⟨y₁, rfl⟩ := exists_toResidue 0 y
  rw [toResidue_eq_iff, mem_scaled_iff]
  exact ⟨(y₁ : Space D.n) - x₁, sub_mem y₁.2 x₁.2, by rw [pow_zero, one_smul]⟩

theorem exists_residue_ne_zero (d : LowDatum D) : ∃ x : Residue D d.lattice 1, x ≠ 0 := by
  have hT := lattice_stable d
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  have i₀ : Fin D.n := ⟨0, space_dimension_pos D⟩
  obtain ⟨e, he⟩ : ∃ e : Space D.n, e = Pi.single i₀ 1 := ⟨_, rfl⟩
  have hint : e ∈ integralPoints D.n := fun i => by
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hy : M e ∈ Lat D d.lattice := (mem_lat_iff hT _).2 (by rw [hM]; exact ⟨e, hint, rfl⟩)
  refine ⟨toResidue D d.lattice 1 ⟨M e, hy⟩, fun h0 => ?_⟩
  rw [toResidue_eq_zero_iff] at h0
  obtain ⟨z, hz, hez⟩ := (mem_scaled_iff 1 _).1 h0
  rw [mem_lat_iff hT, hM] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h2 : e = (2 : ℚ_[2]) ^ 1 • w := M.injective (by rw [map_smul]; exact hez)
  have h3 : (1 : ℚ_[2]) = 2 * w i₀ := by
    have h4 := congrFun h2 i₀
    rw [he, Pi.single_eq_same, Pi.smul_apply, pow_one, smul_eq_mul] at h4
    exact h4
  have hnorm : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have h5 := Padic.norm_p (p := 2)
    norm_num at h5 ⊢
    exact h5
  have h6 : ‖(1 : ℚ_[2])‖ = ‖(2 : ℚ_[2])‖ * ‖w i₀‖ := by rw [h3, norm_mul]
  rw [norm_one, hnorm] at h6
  linarith [hw i₀]

theorem twistedAction_one (d : LowDatum D) (k : ℕ) (a : SquareClass D.F)
    (x : Residue D d.lattice k) : twistedAction D d.lattice k a 1 x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [twistedAction_toResidue (lattice_stable d)]
  congr 1
  exact Subtype.ext (twist_one a y)

theorem residueAction_zero (d : LowDatum D) (k : ℕ) (g : Gal(D.L/D.F)) :
    residueAction D d.lattice k g 0 = 0 := by
  rw [← toResidue_zero d.lattice k, residueAction_toResidue (lattice_stable d)]
  refine (toResidue_eq_zero_iff k _).2 ?_
  change D.ρ g 0 ∈ scaled D d.lattice k
  rw [map_zero]
  exact zero_mem _

theorem residueMap_zero (T : Set (Space D.n)) {k l : ℕ} (h : l ≤ k) :
    residueMap D T k l 0 = 0 := by
  have e := residueMap_toResidue (T := T) h 0
  rwa [toResidue_zero, toResidue_zero] at e

theorem eq_zero_of_hasLift_zero {d : LowDatum D} {a : SquareClass D.F}
    {c : Gal(D.L/D.F) → Residue D d.lattice 3} (hc : c ∈ representatives d 3 a)
    (h : HasLift d 3 0 a c) : ∀ g, c g = 0 := by
  obtain ⟨c', -, hc'⟩ := h
  have hconst : ∀ g, c g = c 1 := fun g => by
    rw [← hc' g, ← hc' 1, residue_zero_eq _ (c' g) (c' 1)]
  have h1 : c 1 = 0 := by
    have e := hc.2.1 1 1
    rw [mul_one, twistedAction_one] at e
    exact add_left_cancel (a := c 1) (by rw [add_zero]; exact e.symm)
  intro g
  rw [hconst g, h1]

theorem inertiaLabel_eq_zero {d : LowDatum D} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    {p : PrimeIdeal D.F} (h : c (selTau D.L p) = 0) : inertiaLabel d 3 c p = 0 := by
  obtain ⟨y, e1, e2⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D d.lattice,
    c (selTau D.L p) = toResidue D d.lattice 3 (2 • y) ∧ s = toResidue D d.lattice 1 y)
    ⟨0, 0, by rw [h, smul_zero, toResidue_zero], (toResidue_zero _ _).symm⟩
  have e3 : inertiaLabel d 3 c p = toResidue D d.lattice 1 y := e2
  rw [e3, toResidue_eq_zero_iff]
  rw [h, eq_comm, toResidue_eq_zero_iff, mem_scaled_iff] at e1
  obtain ⟨z, hz, hyz⟩ := e1
  have hcoe : ((2 • y : Lat D d.lattice) : Space D.n) = (2 : ℚ_[2]) • (y : Space D.n) := by
    rw [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
    norm_num
  rw [hcoe] at hyz
  have key : (2 : ℚ_[2]) • (y : Space D.n) =
      (2 : ℚ_[2]) • ((2 : ℚ_[2]) ^ 1 • ((2 : ℚ_[2]) ^ 1 • z)) := by
    rw [hyz, smul_smul, smul_smul]
    norm_num
  have hy := smul_right_injective (Space D.n) (two_ne_zero : (2 : ℚ_[2]) ≠ 0) key
  exact (mem_scaled_iff 1 _).2 ⟨_, lat_two_pow_smul 1 hz, hy⟩

theorem not_isFull_of_zero {d : LowDatum D} {X : ℕ} {a : SquareClass D.F}
    {c : Gal(D.L/D.F) → Residue D d.lattice 3} (hc : ∀ g, c g = 0)
    (hcol : ∀ g, d.column g = 0) : ¬ IsFull d 3 X a c := by
  intro hfull
  obtain ⟨x, hx⟩ := exists_residue_ne_zero d
  have hle : AddSubgroup.closure {m : Residue D d.lattice 1 × ZMod 2 |
      ∃ p ∈ largePrimes D X a, ∃ g : Gal(D.L/D.F),
        m = (residueAction D d.lattice 1 g (inertiaLabel d 3 c p) + d.column g, 1)} ≤
      (⊥ : AddSubgroup (Residue D d.lattice 1)).prod ⊤ := by
    rw [AddSubgroup.closure_le]
    rintro m ⟨p, -, g, rfl⟩
    refine AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_bot.2 ?_, AddSubgroup.mem_top _⟩
    rw [inertiaLabel_eq_zero (hc _), residueAction_zero, hcol, add_zero]
  have hmem : ((x, 0) : Residue D d.lattice 1 × ZMod 2) ∈
      (⊥ : AddSubgroup (Residue D d.lattice 1)).prod ⊤ := by
    refine hle ?_
    unfold IsFull at hfull
    rw [hfull]
    exact AddSubgroup.mem_top _
  exact hx (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hmem).1)

theorem column_eq_zero {d : LowDatum D} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hc : ∀ g, c g = 0) (hcol : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) :
    ∀ g, d.column g = 0 := fun g => by
  rw [← hcol g, hc g, residueMap_zero _ (by norm_num)]

theorem residueMap_add (T : Set (Space D.n)) {k l : ℕ} (h : l ≤ k) (x y : Residue D T k) :
    residueMap D T k l (x + y) = residueMap D T k l x + residueMap D T k l y := by
  obtain ⟨x₁, rfl⟩ := exists_toResidue k x
  obtain ⟨y₁, rfl⟩ := exists_toResidue k y
  rw [← toResidue_add, residueMap_toResidue h, residueMap_toResidue h, residueMap_toResidue h,
    toResidue_add]

theorem residueMap_twistedAction {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {k l : ℕ} (h : l ≤ k) (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueMap D T k l (twistedAction D T k a g x) =
      twistedAction D T l a g (residueMap D T k l x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [twistedAction_toResidue hT, residueMap_toResidue h, residueMap_toResidue h,
    twistedAction_toResidue hT]

theorem residueMap_residueMap (T : Set (Space D.n)) {k m l : ℕ} (hm : m ≤ k) (hl : l ≤ m)
    (x : Residue D T k) :
    residueMap D T m l (residueMap D T k m x) = residueMap D T k l x := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [residueMap_toResidue hm, residueMap_toResidue hl, residueMap_toResidue (hl.trans hm)]

theorem reduce_mem_representatives (d : LowDatum D) {k l : ℕ} (h : l ≤ k)
    (a : SquareClass D.F) {c : Gal(D.L/D.F) → Residue D d.lattice k}
    (hc : c ∈ representatives d k a) :
    (fun g => residueMap D d.lattice k l (c g)) ∈ representatives d l a := by
  obtain ⟨hloc, hcoc, hall⟩ := hc
  refine ⟨hloc.comp (residueMap D d.lattice k l), fun g g' => ?_, fun v => ?_⟩
  · show residueMap D d.lattice k l (c (g * g')) = residueMap D d.lattice k l (c g) +
      twistedAction D d.lattice l a g (residueMap D d.lattice k l (c g'))
    rw [hcoc, residueMap_add _ h, residueMap_twistedAction (lattice_stable d) h]
  · obtain ⟨u, hold, hnew, hu, hx⟩ := hall v
    refine ⟨u, hold, hnew, hu, fun g => ?_⟩
    show residueMap D d.lattice k l (c g.1) = _
    rw [show c g.1 = _ from hx g, residueMap_toResidue h]

theorem hasLift_of_le {d : LowDatum D} {a : SquareClass D.F}
    {c : Gal(D.L/D.F) → Residue D d.lattice 3} {j j' : ℕ} (hj : 3 ≤ j) (hjj : j ≤ j')
    (h : HasLift d 3 j' a c) : HasLift d 3 j a c := by
  obtain ⟨c', hc', e⟩ := h
  refine ⟨_, reduce_mem_representatives d hjj a hc', fun g => ?_⟩
  show residueMap D d.lattice j 3 (residueMap D d.lattice j' j (c' g)) = c g
  rw [residueMap_residueMap _ hjj hj, e g]

theorem liftSet_subset (d : LowDatum D) (R : ℕ) {j : ℕ} (hj : 3 ≤ j) (X : ℕ) :
    liftSet d R (j + 3) X ⊆ liftSet d R j X := by
  rintro i ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, hasLift_of_le hj (Nat.le_add_right j 3) h7⟩

end B0198.Moment
