module

public import B0199.Moment.Local.InertiaGenerator
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.GroupWithZero.Action.End

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField Multiplicative

def multiplicativeAction (Q M : Type) [Group Q] [AddCommGroup M] [DistribMulAction Q M] :
    Q →* MulAut (Multiplicative M) where
  toFun g :=
    { toFun := fun x => ofAdd (g • x.toAdd)
      invFun := fun x => ofAdd (g⁻¹ • x.toAdd)
      left_inv := fun x => congrArg ofAdd (inv_smul_smul g x.toAdd)
      right_inv := fun x => congrArg ofAdd (smul_inv_smul g x.toAdd)
      map_mul' := fun x y => congrArg ofAdd (smul_add g x.toAdd y.toAdd) }
  map_one' := MulEquiv.ext fun x => congrArg ofAdd (one_smul Q x.toAdd)
  map_mul' g h := MulEquiv.ext fun x => congrArg ofAdd (mul_smul g h x.toAdd)

section Inertia

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : ℕ} [Fact p.Prime] (q : PrimeIdeal F) (P : Ideal (𝓞 L)) (hq : (p : 𝓞 F) ∉ q.asIdeal)
  (prime : P.IsPrime) (lies : P.LiesOver q.asIdeal) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (π : Fˣ)
  (yπ : L) (hyπ : yπ ^ p = algebraMap F L π.val)

include hq prime lies hζ hyπ in
theorem inertia_cocycles_eq (τ : P.inertia Gal(L/F)) (hτ : τ.val yπ = ζ * yπ)
    (Q M : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [AddCommGroup M] [Finite M] [DistribMulAction Q M] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : P.inertia Gal(L/F) →* Q) (cρ : Continuous ρ) (hQ : IsPGroup p Q)
    (hM : IsAddPGroup p M) (c d : P.inertia Gal(L/F) → M) (cc : Continuous c)
    (cd : Continuous d) (mc : ∀ g h, c (g * h) = c g + ρ g • c h)
    (md : ∀ g h, d (g * h) = d g + ρ g • d h) (eq : c τ = d τ) : c = d := by
  let A := Multiplicative M ⋊[multiplicativeAction Q M] Q
  let e : A ≃ Multiplicative M × Q := SemidirectProduct.equivProd
  have : Finite A := Finite.of_injective e e.injective
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have ha : IsPGroup p A := by
    obtain ⟨m, em⟩ := IsAddPGroup.iff_card.mp hM
    obtain ⟨k, ek⟩ := IsPGroup.iff_card.mp hQ
    apply IsPGroup.of_card (n := m + k)
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr (toAdd : Multiplicative M ≃ M),
      em, ek, pow_add]
  let z (g : P.inertia Gal(L/F)) := c g - d g
  have mz (g h : P.inertia Gal(L/F)) : z (g * h) = z g + ρ g • z h := by
    simp only [z, mc, md, smul_sub]
    exact add_sub_add_comm ..
  have z1 : z 1 = 0 := by simpa using (mz 1 1).symm
  let f : P.inertia Gal(L/F) →* A :=
    { toFun := fun g => ⟨ofAdd (z g), ρ g⟩
      map_one' := SemidirectProduct.ext (congrArg ofAdd z1) (map_one ρ)
      map_mul' := fun g h => SemidirectProduct.ext (congrArg ofAdd (mz g h)) (map_mul ρ g h) }
  have cf : Continuous f :=
    (continuous_of_discreteTopology (f := fun x : M × Q => (⟨ofAdd x.1, x.2⟩ : A))).comp
      ((cc.sub cd).prodMk cρ)
  let r : Q →* A := SemidirectProduct.inr
  have hr : f τ ∈ r.range := by
    refine ⟨ρ τ, SemidirectProduct.ext ?_ rfl⟩
    change ofAdd (0 : M) = ofAdd (c τ - d τ)
    rw [eq, sub_self]
  funext g
  have hg := inertia_image_cyclic q P hq prime lies ζ hζ π yπ hyπ τ hτ A f cf ha g
  obtain ⟨u, hu⟩ := Subgroup.zpowers_le_of_mem hr hg
  have hx := congrArg (fun x : A => x.left.toAdd) hu
  exact sub_eq_zero.mp hx.symm

theorem continuous_smul_of_isOpen_stabilizer {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M] [TopologicalSpace M] [DiscreteTopology M] (x : M)
    (stab : IsOpen (MulAction.stabilizer G x : Set G)) : Continuous fun g : G => g • x := by
  apply continuous_discrete_rng.mpr
  intro y
  by_cases h : ∃ g₀ : G, g₀ • x = y
  · obtain ⟨g₀, rfl⟩ := h
    have e : (fun g : G => g • x) ⁻¹' {g₀ • x} =
        (fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer G x : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff, mul_smul]
      constructor
      · intro hg
        rw [hg, inv_smul_smul]
      · intro hg
        exact (eq_inv_smul_iff.mp hg.symm).symm
    rw [e]
    exact stab.preimage (continuous_const.mul continuous_id)
  · have e : (fun g : G => g • x) ⁻¹' {y} = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hg => h ⟨g, hg⟩
    rw [e]
    exact isOpen_empty

include hq prime lies hζ hyπ in
theorem inertia_cocycle_vanishing (τ : Gal(L/F)) (hτI : τ ∈ P.inertia Gal(L/F))
    (hτ : τ yπ = ζ * yπ) (M : Type) [AddCommGroup M] [Finite M]
    [DistribMulAction Gal(L/F) M] (hM : IsAddPGroup p M)
    (stab : ∀ x : M, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F)))
    (pw : ∀ g ∈ P.inertia Gal(L/F), ∃ k : ℕ, ∀ x : M, g ^ (p ^ k) • x = x)
    (z : Gal(L/F) → M) (zc : IsLocallyConstant z) (zcr : ∀ g h, z (g * h) = z g + g • z h)
    (zτ : z τ = 0) :
    (∀ g ∈ P.inertia Gal(L/F), z g = 0) ∧
      ((∀ g ∈ P.inertia Gal(L/F), ∀ x : M, g • x = x) →
        ∀ k g, g ∈ P.inertia Gal(L/F) → z (k * g * k⁻¹) = 0) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have cont : ∀ x : M, Continuous fun g : Gal(L/F) => g • x :=
    fun x => continuous_smul_of_isOpen_stabilizer x (stab x)
  let I := P.inertia Gal(L/F)
  let ρ : I →* (AddMonoid.End M)ˣ :=
    ((DistribMulAction.toAddMonoidEnd Gal(L/F) M).toHomUnits).comp I.subtype
  let ρ' : I →* ρ.range := ρ.rangeRestrict
  have : Finite (AddMonoid.End M) :=
    Finite.of_injective (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  have : Finite (AddMonoid.End M)ˣ :=
    Finite.of_injective (fun u : (AddMonoid.End M)ˣ => (u : AddMonoid.End M))
      fun _ _ h => Units.ext h
  let _ : TopologicalSpace ρ.range := ⊥
  have : DiscreteTopology ρ.range := ⟨rfl⟩
  have hρ' : Continuous ρ' := by
    apply continuous_discrete_rng.mpr
    intro u
    have e : ρ' ⁻¹' {u} =
        ⋂ x : M, (fun g : I => g.1 • x) ⁻¹' {((u : (AddMonoid.End M)ˣ) : AddMonoid.End M) x} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · rintro rfl x
        rfl
      · intro h
        apply Subtype.ext
        apply Units.ext
        apply AddMonoidHom.ext
        intro x
        exact h x
    rw [e]
    exact isOpen_iInter_of_finite fun x =>
      (isOpen_discrete _).preimage ((cont x).comp continuous_subtype_val)
  have hQ : IsPGroup p ρ.range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := pw g.1 g.2
    refine ⟨k, Subtype.ext (Units.ext (AddMonoidHom.ext fun x => ?_))⟩
    change (((ρ g ^ p ^ k : (AddMonoid.End M)ˣ) : AddMonoid.End M)) x = x
    rw [← map_pow]
    exact hk x
  have key := inertia_cocycles_eq q P hq prime lies ζ hζ π yπ hyπ ⟨τ, hτI⟩ hτ ρ.range M ρ' hρ'
    hQ hM (fun g => z g.1) (fun _ => 0) (zc.continuous.comp continuous_subtype_val)
    continuous_const (fun g h => zcr g.1 h.1) (fun g h => by simp) zτ
  have van : ∀ g ∈ I, z g = 0 := fun g hg => congrFun key ⟨g, hg⟩
  refine ⟨van, fun triv k g hg => ?_⟩
  have z1 : z 1 = 0 := by
    have h := zcr 1 1
    rwa [mul_one, one_smul, left_eq_add] at h
  rw [mul_assoc, zcr k (g * k⁻¹), zcr g k⁻¹, van g hg, zero_add, triv g hg, ← zcr k k⁻¹,
    mul_inv_cancel, z1]

end Inertia

theorem zetaL_spec (D : Datum) : IsPrimitiveRoot (zetaL D) D.p := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic D.p D.L) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne')
  have hprim : IsPrimitiveRoot μ D.p := (Polynomial.isRoot_cyclotomic_iff).mp hμ
  have hu := hprim.isUnit hp.ne_zero
  unfold zetaL
  exact Classical.epsilon_spec (p := fun ζ : D.Lˣ => IsPrimitiveRoot ζ D.p)
    ⟨hu.unit, IsPrimitiveRoot.coe_units_iff.mp (by rw [hu.unit_spec]; exact hprim)⟩

theorem selTau_spec (D : Datum) (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) :
    IsNormalisedTame D.p D.F D.L (zetaL D) q (selTau D q) := by
  obtain ⟨τ, φ, hτ, -, -⟩ := tameGeneratorsExist D.p D.F D.L (zetaL D) (zetaL_spec D) q hq
  unfold selTau
  exact Classical.epsilon_spec (p := fun τ : Gal(D.L/D.F) =>
    IsNormalisedTame D.p D.F D.L (zetaL D) q τ) ⟨τ, hτ⟩

theorem selPhi_spec (D : Datum) (q : PrimeIdeal D.F) :
    IsFrobenius D.L q (primeAbove D.L q) (selPhi D q) ∧
      selPhi D q ∈ decomposition D.L (.inl q) := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius D.F D.L q (primeAbove D.L q)
    over.1 over.2
  unfold selPhi
  exact Classical.epsilon_spec (p := fun φ : Gal(D.L/D.F) =>
    IsFrobenius D.L q (primeAbove D.L q) φ ∧ φ ∈ decomposition D.L (.inl q))
    ⟨φ, hφ, B0198.RamifiedCharacters.frobenius_mem_stabilizer q _ over.1 over.2 φ hφ⟩

theorem exists_uniformiser_root {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (q : PrimeIdeal K) {p : ℕ} (hp : 0 < p) :
    ∃ (π : Kˣ) (y : L), ord q π = 1 ∧ y ^ p = algebraMap K L π.val := by
  obtain ⟨u, hu⟩ := q.valuation_exists_uniformizer K
  have nu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  let π := Units.mk0 u nu
  have hπ : ord q π = 1 := by
    have e := ord_valuation q π
    change q.valuation K u = _ at e
    rwa [hu, WithZero.exp_inj, neg_inj, eq_comm] at e
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L π.val) hp
  exact ⟨π, y, hπ, hy⟩

theorem tameGeneratorP : TameGeneratorP := by
  intro D q hq
  have hp : D.p.Prime := Fact.out
  have hτ := selTau_spec D q hq
  refine ⟨hτ, (selPhi_spec D q).2, (selPhi_spec D q).1, ?_⟩
  intro M _ _ _ hM stab pw z zc zcr zτ
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hζ : IsPrimitiveRoot ((zetaL D : D.Lˣ) : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  exact inertia_cocycle_vanishing q (primeAbove D.L q) hq over.1 over.2 _ hζ π y hy
    (selTau D q) hτ.1 (hτ.2 π y hπ hy) M hM stab pw z zc zcr zτ

end B0199.Moment.Local
