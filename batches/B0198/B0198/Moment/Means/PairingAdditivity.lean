module

public import B0198.Moment.Means.Residues
public import B0198.Moment.Cube.Defs
public import B0198.RamifiedCharacters.Arithmetic.NormalizedIsotropy

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem normalScale_bound (hT : IsStableLattice D.ρ T) :
    ∀ x ∈ T, ∀ y ∈ T, ‖normalScale D T * D.β x y‖ ≤ 1 :=
  (Classical.epsilon_spec (B0198.RamifiedCharacters.normalized_isotropy D.F D.L D.n D.ρ D.S
    D.C D.β D.ne D.iso T hT)).2.1

theorem normalScale_integral (hT : IsStableLattice D.ρ T) {x y : Space D.n} (hx : x ∈ Lat D T)
    (hy : y ∈ Lat D T) : ‖normalScale D T * D.β x y‖ ≤ 1 := by
  have base := normalScale_bound hT
  unfold Lat at hx hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact base x hx y hy
    | zero => simp
    | add y z _ _ h1 h2 =>
      rw [map_add, mul_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    | neg y _ h =>
      rw [map_neg, mul_neg, norm_neg]
      exact h
  | zero => simp
  | add x z _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply, mul_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  | neg x _ h =>
    rw [map_neg, LinearMap.neg_apply, mul_neg, norm_neg]
    exact h

def latticePairing (hT : IsStableLattice D.ρ T) (x y : Lat D T) : ℤ_[2] :=
  ⟨normalScale D T * D.β x y, normalScale_integral hT x.2 y.2⟩

theorem latticePairing_coe (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    (latticePairing hT x y : ℚ_[2]) = normalScale D T * D.β x y := rfl

theorem latticePairing_add_left (hT : IsStableLattice D.ρ T) (x x' y : Lat D T) :
    latticePairing hT (x + x') y = latticePairing hT x y + latticePairing hT x' y := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticePairing_coe, AddSubgroup.coe_add, map_add,
    LinearMap.add_apply, mul_add]

theorem toResidue_one_eq_iff (x x' : Lat D T) :
    toResidue D T 1 x = toResidue D T 1 x' ↔ (x' : Space D.n) - x ∈ scaled D T 1 := by
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem toZMod_latticePairing_left (hT : IsStableLattice D.ρ T) (x x' y : Lat D T)
    (h : (x' : Space D.n) - x ∈ scaled D T 1) :
    PadicInt.toZMod (latticePairing hT x' y) = PadicInt.toZMod (latticePairing hT x y) := by
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  have key : latticePairing hT x' y = latticePairing hT x y + 2 * latticePairing hT ⟨z, hz⟩ y := by
    apply PadicInt.ext
    push_cast [latticePairing_coe]
    have e' : (x' : Space D.n) = x + (2 ^ 1 : ℕ) • z := by
      rw [← sub_eq_iff_eq_add']
      exact e.symm
    rw [e', map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    have c2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := 2) 2
    rw [c2]
    push_cast
    ring
  rw [key, map_add, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, add_zero]

theorem toZMod_latticePairing_right (hT : IsStableLattice D.ρ T) (x y y' : Lat D T)
    (h : (y' : Space D.n) - y ∈ scaled D T 1) :
    PadicInt.toZMod (latticePairing hT x y') = PadicInt.toZMod (latticePairing hT x y) := by
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  have key : latticePairing hT x y' = latticePairing hT x y + 2 * latticePairing hT x ⟨z, hz⟩ := by
    apply PadicInt.ext
    push_cast [latticePairing_coe]
    have e' : (y' : Space D.n) = y + (2 ^ 1 : ℕ) • z := by
      rw [← sub_eq_iff_eq_add']
      exact e.symm
    rw [e', map_add, map_nsmul, nsmul_eq_mul]
    have c2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := 2) 2
    rw [c2]
    push_cast
    ring
  rw [key, map_add, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, add_zero]

theorem betaResidue_mk (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y) =
      PadicInt.toZMod (latticePairing hT x y) := by
  let p := fun b : ZMod 2 => ∃ x₁ y₁ : Lat D T, toResidue D T 1 x = toResidue D T 1 x₁ ∧
    toResidue D T 1 y = toResidue D T 1 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧ b = PadicInt.toZMod t
  obtain ⟨x₁, y₁, hx, hy, t, ht, hb⟩ :=
    Classical.epsilon_spec (p := p) ⟨_, x, y, rfl, rfl, latticePairing hT x y, rfl, rfl⟩
  change Classical.epsilon p = _
  have htl : t = latticePairing hT x₁ y₁ := PadicInt.ext ht
  rw [hb, htl]
  rw [toResidue_one_eq_iff] at hx hy
  rw [toZMod_latticePairing_left hT x x₁ y₁ hx, toZMod_latticePairing_right hT x y y₁ hy]

theorem betaResidue_add_left (hT : IsStableLattice D.ρ T) (s s' t : Residue D T 1) :
    betaResidue D T (s + s') t = betaResidue D T s t + betaResidue D T s' t := by
  induction s using QuotientAddGroup.induction_on with
  | H x =>
  induction s' using QuotientAddGroup.induction_on with
  | H x' =>
  induction t using QuotientAddGroup.induction_on with
  | H y =>
  rw [← QuotientAddGroup.mk_add]
  change betaResidue D T (toResidue D T 1 (x + x')) (toResidue D T 1 y) =
    betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y) +
      betaResidue D T (toResidue D T 1 x') (toResidue D T 1 y)
  rw [betaResidue_mk hT, betaResidue_mk hT, betaResidue_mk hT, latticePairing_add_left, map_add]

theorem prefixPairing_add_left (hT : IsStableLattice D.ρ T) {k : ℕ} (s s' t : PrefixRing D T k) :
    prefixPairing D T (s + s') t = prefixPairing D T s t + prefixPairing D T s' t := by
  unfold prefixPairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => betaResidue_add_left hT _ _ _

theorem endpointPairing_add (fr : CubeFrame D)
    (z z' : B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) :
    fr.endpointPairing (z + z') q = fr.endpointPairing z q + fr.endpointPairing z' q := by
  unfold CubeFrame.endpointPairing
  rw [Prod.fst_add, Prod.snd_add, Prod.fst_add,
    prefixPairing_add_left (lowLattice_isStable fr.d)]
  ring

theorem endpointPairing_sub (fr : CubeFrame D)
    (z z' : B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) :
    fr.endpointPairing (z - z') q = fr.endpointPairing z q - fr.endpointPairing z' q := by
  rw [eq_sub_iff_add_eq, ← endpointPairing_add, sub_add_cancel]

end B0198.Moment.Means
