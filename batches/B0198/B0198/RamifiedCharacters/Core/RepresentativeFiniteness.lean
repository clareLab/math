module

public import B0198.RamifiedCharacters.Core.LiftSets
public import B0198.RamifiedCharacters.Arithmetic.ReducedCocycleFiniteness
public import B0198.RamifiedCharacters.Arithmetic.QuadraticTwistBound

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem exists_unramified_set (D : Datum) (a : SquareClass D.F) :
    ∃ A : Finset (PrimeIdeal D.F), ∀ p, p ∉ A →
      (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ D.S ∧ Even (ord p (Quotient.out a)) := by
  classical
  refine ⟨D.S ∪ (finite_nonzero_order (Quotient.out a)).toFinset, fun p hp => ?_⟩
  have hS : p ∉ D.S := fun h => hp (Finset.mem_union_left _ h)
  refine ⟨fun h => hS (D.dyadic p h), hS, ?_⟩
  have h0 : ord p (Quotient.out a) = 0 := by
    by_contra h
    exact hp (Finset.mem_union_right _ ((finite_nonzero_order _).mem_toFinset.mpr h))
  rw [h0]
  exact ⟨0, by norm_num⟩

def unramifiedCocycles (T : Set (Space D.n)) (k : ℕ) (a : SquareClass D.F)
    (A : Finset (PrimeIdeal D.F)) : Set (Gal(D.L/D.F) → Residue D T k) :=
  {z | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + twistedAction D T k a g (z h)) ∧
    ∀ p, p ∉ A → ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), z g = 0}

theorem representatives_subset (d : LowDatum D) (k : ℕ) (a : SquareClass D.F)
    {A : Finset (PrimeIdeal D.F)}
    (hA : ∀ p, p ∉ A → (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ D.S ∧ Even (ord p (Quotient.out a))) :
    representatives d k a ⊆ unramifiedCocycles d.lattice k a A := by
  intro θ hθ
  refine ⟨hθ.1, hθ.2.1, fun p hp g hg => ?_⟩
  obtain ⟨odd, hpS, even⟩ := hA p hp
  have hmem := ((allowed_unramified d k a p odd hpS even _).1 (hθ.2.2 (.inl p))).2.2
  exact hmem ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg

section Coordinates

variable {T : Set (Space D.n)} {M : Space D.n ≃ₗ[ℚ_[2]] Space D.n}

theorem integral_of_mem (hT : IsStableLattice D.ρ T) (hM : T = M '' integralPoints D.n)
    {z : Space D.n} (hz : z ∈ Lat D T) : ∀ i, ‖M.symm z i‖ ≤ 1 := by
  rw [mem_lat_iff hT, hM] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [LinearEquiv.symm_apply_apply]
  exact hw

theorem mem_of_integral (hT : IsStableLattice D.ρ T) (hM : T = M '' integralPoints D.n)
    {w : Space D.n} (hw : ∀ i, ‖w i‖ ≤ 1) : M w ∈ Lat D T :=
  (mem_lat_iff hT _).2 (by rw [hM]; exact ⟨w, hw, rfl⟩)

noncomputable def residueCoordinates (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n) (T : Set (Space D.n))
    (x : Residue D T 1) : Fin D.n → ZMod (2 ^ 1) :=
  reduceVector (M.symm ((Classical.choose (exists_toResidue 1 x) : Lat D T) : Space D.n))

theorem residueCoordinates_toResidue (hT : IsStableLattice D.ρ T)
    (hM : T = M '' integralPoints D.n) (y : Lat D T) :
    residueCoordinates M T (toResidue D T 1 y) = reduceVector (M.symm y) := by
  have e := Classical.choose_spec (exists_toResidue 1 (toResidue D T 1 y))
  set y' := Classical.choose (exists_toResidue 1 (toResidue D T 1 y))
  change reduceVector (M.symm (y' : Space D.n)) = _
  rw [toResidue_eq_iff] at e
  obtain ⟨t, ht, et⟩ := (mem_scaled_iff 1 _).1 e
  have ey : (y' : Space D.n) = y + (2 : ℚ_[2]) • t := by
    rw [← pow_one (2 : ℚ_[2]), ← et]
    abel
  rw [ey, map_add, map_smul, reduceVector_add (integral_of_mem hT hM y.2)
    (fun i => by simpa [smul_eq_mul] using norm_two_mul_le (integral_of_mem hT hM ht i)),
    reduceVector_two_smul (integral_of_mem hT hM ht), add_zero]

theorem residueCoordinates_injective (hT : IsStableLattice D.ρ T)
    (hM : T = M '' integralPoints D.n) : Function.Injective (residueCoordinates M T) := by
  intro x x' h
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  obtain ⟨y', rfl⟩ := exists_toResidue 1 x'
  rw [residueCoordinates_toResidue hT hM, residueCoordinates_toResidue hT hM] at h
  obtain ⟨t, ht, et⟩ := reduceVector_eq (integral_of_mem hT hM y'.2)
    (integral_of_mem hT hM y.2) h.symm
  rw [toResidue_eq_iff]
  refine (mem_scaled_iff 1 _).2 ⟨M t, mem_of_integral hT hM ht, ?_⟩
  have e2 := congrArg M et
  rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul] at e2
  rw [pow_one, e2]

theorem residueCoordinates_add (hT : IsStableLattice D.ρ T) (hM : T = M '' integralPoints D.n)
    (x x' : Residue D T 1) : residueCoordinates M T (x + x') =
      residueCoordinates M T x + residueCoordinates M T x' := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  obtain ⟨y', rfl⟩ := exists_toResidue 1 x'
  rw [← toResidue_add, residueCoordinates_toResidue hT hM, residueCoordinates_toResidue hT hM,
    residueCoordinates_toResidue hT hM, AddSubgroup.coe_add, map_add,
    reduceVector_add (integral_of_mem hT hM y.2) (integral_of_mem hT hM y'.2)]

end Coordinates

section Twist

variable (d : LowDatum D) (a : SquareClass D.F) (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n)

noncomputable def coordinateTwist (g : Gal(D.L/D.F)) :
    (Fin D.n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin D.n → ℚ_[2]) :=
  M.symm.toLinearMap ∘ₗ B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g ∘ₗ M.toLinearMap

variable {d a M}

theorem coordinateTwist_integral (hM : d.lattice = M '' integralPoints D.n) (g : Gal(D.L/D.F))
    (x : Fin D.n → ℚ_[2]) (hx : ∀ i, ‖x i‖ ≤ 1) : ∀ i, ‖coordinateTwist a M g x i‖ ≤ 1 :=
  integral_of_mem (lattice_stable d) hM
    (twist_mem_lat (lattice_stable d) a g (mem_of_integral (lattice_stable d) hM hx))

theorem coordinateTwist_mul (g h : Gal(D.L/D.F)) (x : Fin D.n → ℚ_[2]) :
    coordinateTwist a M (g * h) x = coordinateTwist a M g (coordinateTwist a M h x) := by
  simp only [coordinateTwist, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, twist_mul]

theorem coordinateTwist_one (x : Fin D.n → ℚ_[2]) : coordinateTwist a M 1 x = x := by
  simp only [coordinateTwist, LinearMap.comp_apply, LinearEquiv.coe_coe, twist_one,
    LinearEquiv.symm_apply_apply]

theorem residueCoordinates_twistedAction (hM : d.lattice = M '' integralPoints D.n)
    (g : Gal(D.L/D.F)) (x : Residue D d.lattice 1) :
    residueCoordinates M d.lattice (twistedAction D d.lattice 1 a g x) =
      reducedAction (coordinateTwist a M) (coordinateTwist_integral hM) g
        (residueCoordinates M d.lattice x) := by
  have hT := lattice_stable d
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  rw [twistedAction_toResidue hT, residueCoordinates_toResidue hT hM,
    residueCoordinates_toResidue hT hM,
    ← reduceVector_map _ _ g (integral_of_mem hT hM y.2)]
  show reduceVector (M.symm (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y)) =
    reduceVector (M.symm (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (M (M.symm y))))
  rw [LinearEquiv.apply_symm_apply]

end Twist

theorem unramifiedCocycles_one_finite (d : LowDatum D) (a : SquareClass D.F)
    {A : Finset (PrimeIdeal D.F)}
    (hA : ∀ p, p ∉ A → (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ D.S ∧ Even (ord p (Quotient.out a))) :
    (unramifiedCocycles d.lattice 1 a A).Finite := by
  have hT := lattice_stable d
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  have hcont : Continuous M.symm := M.symm.toLinearMap.continuous_of_finiteDimensional
  have fin := finite_reduced_cocycles (coordinateTwist a M) (coordinateTwist_integral hM)
    coordinateTwist_mul coordinateTwist_one
    (fun x => hcont.comp (continuous_twist_apply D.ρ D.cont a (M x))) A (primeAbove D.L)
    (fun p => primeAbove_spec p) (fun p hp g hg x => by
      obtain ⟨odd, hpS, even⟩ := hA p hp
      simp only [coordinateTwist, LinearMap.comp_apply, LinearEquiv.coe_coe,
        twist_inertia a p odd hpS even g hg, LinearEquiv.symm_apply_apply])
  refine Set.Finite.of_finite_image (f := fun z g => residueCoordinates M d.lattice (z g))
    (fin.subset ?_) ?_
  · rintro _ ⟨z, ⟨hloc, hcoc, hz⟩, rfl⟩
    refine ⟨hloc.comp (residueCoordinates M d.lattice), fun g h => ?_, fun p hp g hg => ?_⟩
    · show residueCoordinates M d.lattice (z (g * h)) = residueCoordinates M d.lattice (z g) +
        reducedAction (coordinateTwist a M) (coordinateTwist_integral hM) g
          (residueCoordinates M d.lattice (z h))
      rw [hcoc, residueCoordinates_add hT hM, residueCoordinates_twistedAction hM]
    · show residueCoordinates M d.lattice (z g) = 0
      rw [hz p hp g hg, ← toResidue_zero d.lattice 1, residueCoordinates_toResidue hT hM]
      rw [ZeroMemClass.coe_zero, map_zero]
      exact reduceVector_zero
  · intro z _ z' _ h
    funext g
    exact residueCoordinates_injective hT hM (congrFun h g)

section Scaling

variable {T : Set (Space D.n)}

theorem scaleResidue_injective (k m : ℕ) : Function.Injective (scaleResidue D T k m) := by
  intro x x' h
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  obtain ⟨y', rfl⟩ := exists_toResidue k x'
  rw [scaleResidue_toResidue, scaleResidue_toResidue, toResidue_eq_iff, coe_two_pow_nsmul,
    coe_two_pow_nsmul, ← smul_sub, mem_scaled_iff] at h
  obtain ⟨t, ht, et⟩ := h
  rw [toResidue_eq_iff, mem_scaled_iff]
  refine ⟨t, ht, smul_right_injective (Space D.n) (pow_ne_zero m (two_ne_zero : (2 : ℚ_[2]) ≠ 0))
    ?_⟩
  show (2 : ℚ_[2]) ^ m • ((y' : Space D.n) - y) = (2 : ℚ_[2]) ^ m • ((2 : ℚ_[2]) ^ k • t)
  rw [et, smul_smul, ← pow_add, Nat.add_comm]

theorem scaleResidue_add (k m : ℕ) (x x' : Residue D T k) :
    scaleResidue D T k m (x + x') = scaleResidue D T k m x + scaleResidue D T k m x' := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  obtain ⟨y', rfl⟩ := exists_toResidue k x'
  rw [← toResidue_add, scaleResidue_toResidue, scaleResidue_toResidue, scaleResidue_toResidue,
    smul_add, toResidue_add]

theorem scaleResidue_twistedAction (hT : IsStableLattice D.ρ T) (k m : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x : Residue D T k) :
    scaleResidue D T k m (twistedAction D T k a g x) =
      twistedAction D T (k + m) a g (scaleResidue D T k m x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [twistedAction_toResidue hT, scaleResidue_toResidue, scaleResidue_toResidue,
    twistedAction_toResidue hT]
  congr 1
  apply Subtype.ext
  show (2 ^ m • B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (y : Space D.n)) =
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g ((2 ^ m • y : Lat D T) : Space D.n)
  rw [AddSubgroup.coe_nsmul, map_nsmul]

theorem twistedAction_add (hT : IsStableLattice D.ρ T) (k : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x x' : Residue D T k) :
    twistedAction D T k a g (x + x') = twistedAction D T k a g x + twistedAction D T k a g x' := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  obtain ⟨y', rfl⟩ := exists_toResidue k x'
  rw [← toResidue_add, twistedAction_toResidue hT, twistedAction_toResidue hT,
    twistedAction_toResidue hT, ← toResidue_add]
  congr 1
  apply Subtype.ext
  exact map_add _ _ _

theorem twistedAction_sub (hT : IsStableLattice D.ρ T) (k : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x x' : Residue D T k) :
    twistedAction D T k a g (x - x') = twistedAction D T k a g x - twistedAction D T k a g x' := by
  apply eq_sub_of_add_eq
  rw [← twistedAction_add hT, sub_add_cancel]


theorem scaleResidue_zero (k m : ℕ) : scaleResidue D T k m 0 = 0 := by
  rw [← toResidue_zero T k, scaleResidue_toResidue, smul_zero, toResidue_zero]

theorem mem_range_scaleResidue (k m : ℕ) {x : Residue D T (k + m)}
    (h : residueMap D T (k + m) m x = 0) : x ∈ Set.range (scaleResidue D T k m) := by
  obtain ⟨y, rfl⟩ := exists_toResidue (k + m) x
  rw [residueMap_toResidue (Nat.le_add_left m k), toResidue_eq_zero_iff, mem_scaled_iff] at h
  obtain ⟨t, ht, et⟩ := h
  refine ⟨toResidue D T k ⟨t, ht⟩, ?_⟩
  rw [scaleResidue_toResidue]
  congr 1
  apply Subtype.ext
  exact (coe_two_pow_nsmul m _).trans et.symm

theorem toResidue_sub (k : ℕ) (y z : Lat D T) :
    toResidue D T k (y - z) = toResidue D T k y - toResidue D T k z := by
  rw [eq_sub_iff_add_eq, ← toResidue_add, sub_add_cancel]

theorem residueMap_sub {k l : ℕ} (h : l ≤ k) (x x' : Residue D T k) :
    residueMap D T k l (x - x') = residueMap D T k l x - residueMap D T k l x' := by
  apply eq_sub_of_add_eq
  rw [← residueMap_add T h, sub_add_cancel]

end Scaling

theorem unramifiedCocycles_succ_finite (d : LowDatum D) (a : SquareClass D.F)
    {A : Finset (PrimeIdeal D.F)}
    (hA : ∀ p, p ∉ A → (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ D.S ∧ Even (ord p (Quotient.out a)))
    (k : ℕ) (hk : (unramifiedCocycles d.lattice k a A).Finite) :
    (unramifiedCocycles d.lattice (k + 1) a A).Finite := by
  classical
  have hT := lattice_stable d
  have hle : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have himg : ((fun z g => residueMap D d.lattice (k + 1) 1 (z g)) ''
      unramifiedCocycles d.lattice (k + 1) a A).Finite := by
    refine (unramifiedCocycles_one_finite d a hA).subset ?_
    rintro _ ⟨z, ⟨hloc, hcoc, hz⟩, rfl⟩
    refine ⟨hloc.comp (residueMap D d.lattice (k + 1) 1), fun g h => ?_, fun p hp g hg => ?_⟩
    · show residueMap D d.lattice (k + 1) 1 (z (g * h)) =
        residueMap D d.lattice (k + 1) 1 (z g) +
          twistedAction D d.lattice 1 a g (residueMap D d.lattice (k + 1) 1 (z h))
      rw [hcoc, residueMap_add _ hle, residueMap_twistedAction hT hle]
    · show residueMap D d.lattice (k + 1) 1 (z g) = 0
      rw [hz p hp g hg, residueMap_zero _ hle]
  have fibre : ∀ z₀ ∈ unramifiedCocycles d.lattice (k + 1) a A,
      {z | z ∈ unramifiedCocycles d.lattice (k + 1) a A ∧
        ∀ g, residueMap D d.lattice (k + 1) 1 (z g) =
          residueMap D d.lattice (k + 1) 1 (z₀ g)}.Finite := by
    intro z₀ hz₀
    obtain ⟨hloc₀, hcoc₀, hzero₀⟩ := hz₀
    have hs : ∀ z : Gal(D.L/D.F) → Residue D d.lattice (k + 1),
        (∀ g, residueMap D d.lattice (k + 1) 1 (z g) =
          residueMap D d.lattice (k + 1) 1 (z₀ g)) → ∀ g,
        scaleResidue D d.lattice k 1
          (Function.invFun (scaleResidue D d.lattice k 1) (z g - z₀ g)) = z g - z₀ g := by
      intro z hred g
      apply Function.invFun_eq
      refine mem_range_scaleResidue k 1 ?_
      rw [residueMap_sub hle]
      exact sub_eq_zero.2 (hred g)
    refine Set.Finite.of_finite_image
      (f := fun z g => Function.invFun (scaleResidue D d.lattice k 1) (z g - z₀ g))
      (hk.subset ?_) ?_
    · rintro _ ⟨z, ⟨⟨hloc, hcoc, hz⟩, hred⟩, rfl⟩
      refine ⟨(hloc.comp₂ hloc₀ fun x y => x - y).comp
          (Function.invFun (scaleResidue D d.lattice k 1)),
        fun g h => scaleResidue_injective k 1 ?_, fun p hp g hg => scaleResidue_injective k 1 ?_⟩
      · rw [hs z hred, scaleResidue_add, scaleResidue_twistedAction hT, hs z hred, hs z hred,
          hcoc, hcoc₀, twistedAction_sub hT]
        abel
      · rw [hs z hred, hz p hp g hg, hzero₀ p hp g hg, sub_self, scaleResidue_zero]
    · rintro z ⟨-, hred⟩ z' ⟨-, hred'⟩ h
      funext g
      have e1 := hs z hred g
      have e2 := hs z' hred' g
      rw [show Function.invFun (scaleResidue D d.lattice k 1) (z g - z₀ g) =
        Function.invFun (scaleResidue D d.lattice k 1) (z' g - z₀ g) from congrFun h g,
        e2] at e1
      exact (sub_left_injective e1).symm
  refine (himg.biUnion (t := fun r => {z | z ∈ unramifiedCocycles d.lattice (k + 1) a A ∧
      (fun g => residueMap D d.lattice (k + 1) 1 (z g)) = r}) fun r hr => ?_).subset ?_
  · obtain ⟨z₀, hz₀, rfl⟩ := hr
    refine (fibre z₀ hz₀).subset ?_
    rintro z ⟨hz, hred⟩
    exact ⟨hz, fun g => congrFun hred g⟩
  · intro z hz
    exact Set.mem_biUnion (Set.mem_image_of_mem _ hz) ⟨hz, rfl⟩

theorem unramifiedCocycles_finite (d : LowDatum D) (a : SquareClass D.F)
    {A : Finset (PrimeIdeal D.F)}
    (hA : ∀ p, p ∉ A → (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ D.S ∧ Even (ord p (Quotient.out a)))
    (k : ℕ) : (unramifiedCocycles d.lattice k a A).Finite := by
  induction k with
  | zero =>
    refine Set.Subsingleton.finite fun z _ z' _ => funext fun g => ?_
    exact residue_zero_eq _ _ _
  | succ k ih => exact unramifiedCocycles_succ_finite d a hA k ih

theorem representatives_finite (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) :
    (representatives d k a).Finite := by
  obtain ⟨A, hA⟩ := exists_unramified_set D a
  exact (unramifiedCocycles_finite d a hA k).subset (representatives_subset d k a hA)

end B0198.Moment
