module

public import B0198.Moment.Means.PairingAdditivity
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset NumberField
open scoped BigOperators

theorem cocycle_add_of_trivial {G E : Type*} [Group G] [AddCommGroup E] (act : G → E → E)
    (Y : G → E) (hY : ∀ g h, Y (g * h) = Y g + act g (Y h)) {H : Subgroup G}
    (htriv : ∀ g ∈ H, ∀ x, act g x = x) {g : G} (hg : g ∈ H) (h : G) :
    Y (g * h) = Y g + Y h := by
  rw [hY, htriv g hg]

theorem units_neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℤˣ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  fin_cases x <;> fin_cases y <;> rfl

theorem units_neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤˣ) ^ (∑ ν ∈ s, f ν).val = ∏ ν ∈ s, (-1 : ℤˣ) ^ (f ν).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, units_neg_one_pow_val_add, ih]

theorem cocycle_one {G E : Type*} [Group G] [AddCommGroup E] (act : G → E → E) (Y : G → E)
    (hY : ∀ g h, Y (g * h) = Y g + act g (Y h)) (hone : ∀ x, act 1 x = x) : Y 1 = 0 := by
  have h := hY 1 1
  rw [one_mul, hone] at h
  simpa using h

theorem cocycle_conj_eq_zero {G E : Type*} [Group G] [AddCommGroup E] (act : G → E → E)
    (Y : G → E) (hY : ∀ g h, Y (g * h) = Y g + act g (Y h)) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hzero : ∀ g, act g 0 = 0) {τ : G}
    (hτ : Y τ = 0) (htriv : ∀ x, act τ x = x) (k : G) : Y (k * τ * k⁻¹) = 0 :=
  calc Y (k * τ * k⁻¹) = Y (k * τ) + act (k * τ) (Y k⁻¹) := hY _ _
    _ = Y k + act k (Y τ) + act k (act τ (Y k⁻¹)) := by rw [hY, hmul]
    _ = Y k + act k (Y k⁻¹) := by rw [hτ, hzero, add_zero, htriv]
    _ = Y (k * k⁻¹) := (hY _ _).symm
    _ = 0 := by rw [mul_inv_cancel, cocycle_one act Y hY hone]

variable {D : Datum}

def rowSign (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) (g : Gal(D.L/D.F)) : ℤˣ :=
  (-1) ^ (∑ ν, fr.endpointPairing (Y ν g) q).val

theorem rowSign_eq_prod (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) (g : Gal(D.L/D.F)) :
    rowSign fr Y q g = ∏ ν, (-1 : ℤˣ) ^ (fr.endpointPairing (Y ν g) q).val :=
  units_neg_one_pow_val_sum _ _

theorem endpointPairing_zero (fr : CubeFrame D) (q : Residue D fr.d.lattice 1) :
    fr.endpointPairing 0 q = 0 := by
  have h := endpointPairing_add fr 0 0 q
  rw [add_zero] at h
  simpa using h

theorem rowSign_eq_one (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) {g : Gal(D.L/D.F)} (hg : ∀ ν, Y ν g = 0) :
    rowSign fr Y q g = 1 := by
  unfold rowSign
  simp only [hg, endpointPairing_zero, sum_const_zero]
  rfl

theorem rowSign_mul (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (act : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + act ν g (Y ν h)) {H : Subgroup Gal(D.L/D.F)}
    (htriv : ∀ ν, ∀ g ∈ H, ∀ x, act ν g x = x) (q : Residue D fr.d.lattice 1)
    {g : Gal(D.L/D.F)} (hg : g ∈ H) (h : Gal(D.L/D.F)) :
    rowSign fr Y q (g * h) = rowSign fr Y q g * rowSign fr Y q h := by
  unfold rowSign
  rw [← units_neg_one_pow_val_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun ν _ => ?_
  rw [cocycle_add_of_trivial (act ν) (Y ν) (hY ν) (htriv ν) hg, endpointPairing_add]

theorem isLocallyConstant_rowSign (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν, IsLocallyConstant (Y ν)) (q : Residue D fr.d.lattice 1) :
    IsLocallyConstant (rowSign fr Y q) := by
  have hs : IsLocallyConstant fun g => ∑ ν, fr.endpointPairing (Y ν g) q := by
    have := sum_induction (fun ν g => fr.endpointPairing (Y ν g) q) IsLocallyConstant
      (fun a b ha hb => ha.add hb) (IsLocallyConstant.const 0)
      (fun ν _ => (hY ν).comp fun z => fr.endpointPairing z q) (s := univ)
    convert this using 1
    ext g
    exact (Finset.sum_apply g (univ : Finset ι) fun ν g => fr.endpointPairing (Y ν g) q).symm
  exact hs.comp fun t => (-1 : ℤˣ) ^ t.val

def rowCharacter (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (act : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + act ν g (Y ν h)) (K : IntermediateField D.F D.L)
    (htriv : ∀ ν, ∀ g ∈ K.fixingSubgroup, ∀ x, act ν g x = x) (q : Residue D fr.d.lattice 1) :
    Gal(D.L/K) →* ℤˣ :=
  MonoidHom.mk' (fun σ => rowSign fr Y q (K.fixingSubgroupEquiv.symm σ).1) fun σ τ => by
    rw [map_mul, Subgroup.coe_mul]
    exact rowSign_mul fr Y act hY htriv q (K.fixingSubgroupEquiv.symm σ).2 _

theorem rowCharacter_apply (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (act : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + act ν g (Y ν h)) (K : IntermediateField D.F D.L)
    (htriv : ∀ ν, ∀ g ∈ K.fixingSubgroup, ∀ x, act ν g x = x) (q : Residue D fr.d.lattice 1)
    (g : Gal(D.L/D.F)) (hg : g ∈ K.fixingSubgroup) :
    rowCharacter fr Y act hY K htriv q (K.fixingSubgroupEquiv ⟨g, hg⟩) = rowSign fr Y q g := by
  change rowSign fr Y q (K.fixingSubgroupEquiv.symm (K.fixingSubgroupEquiv ⟨g, hg⟩)).1 = _
  rw [MulEquiv.symm_apply_apply]

theorem restriction_mem_inertia (K : IntermediateField D.F D.L) (Q : Ideal (𝓞 D.L))
    {g : Gal(D.L/K)} (hg : g ∈ Q.inertia Gal(D.L/K)) :
    (K.fixingSubgroupEquiv.symm g).1 ∈ Q.inertia Gal(D.L/D.F) := by
  rw [Ideal.mem_inertia] at hg ⊢
  intro x
  have e : (K.fixingSubgroupEquiv.symm g).1 • x = g • x := RingOfIntegers.ext rfl
  rw [e]
  exact hg x

theorem rowCharacter_inertia (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (act : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + act ν g (Y ν h)) (K : IntermediateField D.F D.L)
    (htriv : ∀ ν, ∀ g ∈ K.fixingSubgroup, ∀ x, act ν g x = x) (q : Residue D fr.d.lattice 1)
    (Q : Ideal (𝓞 D.L)) (hQ : ∀ g ∈ Q.inertia Gal(D.L/D.F), ∀ ν, Y ν g = 0)
    {g : Gal(D.L/K)} (hg : g ∈ Q.inertia Gal(D.L/K)) :
    rowCharacter fr Y act hY K htriv q g = 1 :=
  rowSign_eq_one fr Y q (hQ _ (restriction_mem_inertia K Q hg))

theorem continuous_rowCharacter (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (Y : ι → Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (act : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + act ν g (Y ν h)) (hloc : ∀ ν, IsLocallyConstant (Y ν))
    (K : IntermediateField D.F D.L) [FiniteDimensional D.F K]
    (htriv : ∀ ν, ∀ g ∈ K.fixingSubgroup, ∀ x, act ν g x = x) (q : Residue D fr.d.lattice 1) :
    Continuous (rowCharacter fr Y act hY K htriv q) :=
  ((isLocallyConstant_rowSign fr Y hloc q).continuous).comp
    (continuous_subtype_val.comp (B0198.RamifiedCharacters.continuous_restriction K))

end B0198.Moment.Means
