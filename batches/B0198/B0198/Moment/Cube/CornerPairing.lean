module

public import B0198.Moment.Cube.TopCoefficient

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem pow_mod_of_pow_eq_one {M : Type} [Monoid M] {x : M} {N : ℕ} (h : x ^ N = 1) (m : ℕ) :
    x ^ (m % N) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_val_add_of_pow_eq_one {M : Type} [Monoid M] {x : M} {N : ℕ} [NeZero N]
    (h : x ^ N = 1) (a b : ZMod N) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_of_pow_eq_one h, pow_add]

theorem rootSystem_pow_eq_one (m : ℕ) : rootSystem D.L m ^ (2 ^ m) = 1 :=
  (rootSystem_spec' D.L (F := D.F) m).1.pow_eq_one

theorem latticeValue_add_left (hT : IsStableLattice D.ρ T) (x x' y : Lat D T) :
    latticeValue hT (x + x') y = latticeValue hT x y + latticeValue hT x' y := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticeValue_coe, AddSubgroup.coe_add, map_add,
    LinearMap.add_apply, mul_add]

theorem latticeValue_add_right (hT : IsStableLattice D.ρ T) (x y y' : Lat D T) :
    latticeValue hT x (y + y') = latticeValue hT x y + latticeValue hT x y' := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticeValue_coe, AddSubgroup.coe_add, map_add, mul_add]

theorem levelBeta_add_left (hT : IsStableLattice D.ρ T) (m : ℕ) (x y z : Residue D T m) :
    levelBeta T m (x + y) z = levelBeta T m x z + levelBeta T m y z := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add]
  change levelBeta T m (toResidue D T m (x' + y')) (toResidue D T m z') =
    levelBeta T m (toResidue D T m x') (toResidue D T m z') +
      levelBeta T m (toResidue D T m y') (toResidue D T m z')
  rw [levelBeta_mk hT, levelBeta_mk hT, levelBeta_mk hT, latticeValue_add_left, map_add]

theorem levelBeta_add_right (hT : IsStableLattice D.ρ T) (m : ℕ) (x y z : Residue D T m) :
    levelBeta T m x (y + z) = levelBeta T m x y + levelBeta T m x z := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add]
  change levelBeta T m (toResidue D T m x') (toResidue D T m (y' + z')) =
    levelBeta T m (toResidue D T m x') (toResidue D T m y') +
      levelBeta T m (toResidue D T m x') (toResidue D T m z')
  rw [levelBeta_mk hT, levelBeta_mk hT, levelBeta_mk hT, latticeValue_add_right, map_add]

theorem levelForm_add_left (d : LowDatum D) (hT : IsStableLattice D.ρ d.lattice) (j : ℕ)
    (x y z : Residue D d.lattice (j + 3)) :
    levelForm d j (x + y) z = levelForm d j x z + levelForm d j y z := by
  have : NeZero (2 ^ (j + 3) : ℕ) := ⟨by positivity⟩
  unfold levelForm
  rw [levelBeta_add_left hT, pow_val_add_of_pow_eq_one (rootSystem_pow_eq_one (j + 3)), ofMul_mul]

theorem levelForm_add_right (d : LowDatum D) (hT : IsStableLattice D.ρ d.lattice) (j : ℕ)
    (x y z : Residue D d.lattice (j + 3)) :
    levelForm d j x (y + z) = levelForm d j x y + levelForm d j x z := by
  have : NeZero (2 ^ (j + 3) : ℕ) := ⟨by positivity⟩
  unfold levelForm
  rw [levelBeta_add_right hT, pow_val_add_of_pow_eq_one (rootSystem_pow_eq_one (j + 3)), ofMul_mul]

def levelFormHom (d : LowDatum D) (hT : IsStableLattice D.ρ d.lattice) (j : ℕ) :
    Residue D d.lattice (j + 3) →+ Residue D d.lattice (j + 3) →+ Additive D.Lˣ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (levelForm d j x) (levelForm_add_right d hT j x))
    fun x y => AddMonoidHom.ext fun z => levelForm_add_left d hT j x y z

def quarterRoot (D : Datum) : R →+ Additive D.Lˣ where
  toFun a := Additive.ofMul (rootSystem D.L 2 ^ a.val)
  map_zero' := by simp
  map_add' a b := by
    rw [pow_val_add_of_pow_eq_one (N := 4) (rootSystem_pow_eq_one (D := D) 2), ofMul_mul]

theorem sum_levelForm_specialization (d : LowDatum D) (hT : IsStableLattice D.ρ d.lattice)
    (q : Refinement (Local.LevelModule D d.lattice k))
    (hq : ∀ s t, q.B s t = Local.levelPairing D d.lattice s t)
    (U U' : Local.GroupRing D d.lattice k (k + 1 + 3)) :
    ∑ ε : Local.Corner k, cornerSign ε • levelForm d (k + 1) (Local.specialization ε U)
        (Local.specialization ε U') =
      Additive.ofMul (rootSystem D.L 2 ^
        (top q (Local.components U) (Local.components U')).val) := by
  refine (sum_sign_pairing (levelFormHom d hT (k + 1)) U U').trans ?_
  rw [← sum_betaFour_eq_top (by omega) q hq U U']
  change _ = quarterRoot D _
  have hs : ∀ (f : Local.CubeGroup k → Additive D.Lˣ),
      (2 ^ (k + 2) : ℕ) • ∑ e, f e = ∑ e, (2 ^ (k + 2) : ℕ) • f e :=
    fun f => map_sum (nsmulAddMonoidHom (2 ^ (k + 2))) f Finset.univ
  rw [map_sum, hs]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (U e)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (U' (e + topVector k))
  change (2 ^ (k + 2) : ℕ) • levelForm d (k + 1) (U e) (U' (e + topVector k)) = _
  rw [← hx, ← hy]
  change (2 ^ (k + 2) : ℕ) • levelForm d (k + 1) (toResidue D d.lattice (k + 1 + 3) x)
    (toResidue D d.lattice (k + 1 + 3) y) = quarterRoot D (Local.betaFour D d.lattice
      (residueMap D d.lattice (k + 1 + 3) 2 (toResidue D d.lattice (k + 1 + 3) x))
      (residueMap D d.lattice (k + 1 + 3) 2 (toResidue D d.lattice (k + 1 + 3) y)))
  rw [residueMap_mk (by omega), residueMap_mk (by omega), two_pow_smul_levelForm d hT k x y]
  rfl

end B0198.Moment.Cube
