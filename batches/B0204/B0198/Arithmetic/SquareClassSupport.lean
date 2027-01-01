module

public import B0198.Arithmetic.PowerClasses
public import B0198.Arithmetic.SquareClassApproximation

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem localClass_mul (k : Type*) [Field k] [Algebra K k] (x y : SquareClass K) :
    localClass k (x * y) = localClass k x * localClass k y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, localClass_mk, localClass_mk, localClass_mk,
    map_mul, QuotientGroup.mk_mul]

omit [NumberField K] in
theorem localClass_one (k : Type*) [Field k] [Algebra K k] :
    localClass k (1 : SquareClass K) = 1 := by
  change localClass k (QuotientGroup.mk (1 : Kˣ)) = _
  rw [localClass_mk, map_one, QuotientGroup.mk_one]

noncomputable def localizationHom (S : Finset (PrimeIdeal K)) :
    SquareClass K →* LocalClasses S where
  toFun := localize S
  map_mul' _ _ :=
    Prod.ext (funext fun _ => localClass_mul _ _ _) (funext fun _ => localClass_mul _ _ _)
  map_one' := Prod.ext (funext fun _ => localClass_one _) (funext fun _ => localClass_one _)

noncomputable def valuationParity (p : PrimeIdeal K) :
    SquareClass K →* Multiplicative (ZMod 2) :=
  let f : Kˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (ord p x : ZMod 2)
      map_one' := by simp [ord]
      map_mul' := by
        intro a b
        apply Multiplicative.toAdd.injective
        simp [ord, add_comm] }
  QuotientGroup.lift _ f (by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    change Multiplicative.ofAdd (ord p (x ^ 2) : ZMod 2) = 1
    rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd, ← zpow_natCast, ord_zpow]
    exact dvd_mul_right _ _)

theorem valuationParity_mk (p : PrimeIdeal K) (x : Kˣ) :
    valuationParity p (QuotientGroup.mk x) =
      Multiplicative.ofAdd (ord p x : ZMod 2) := rfl

noncomputable def outsideParity (S : Finset (PrimeIdeal K)) :
    SquareClass K →* ({p : PrimeIdeal K // p ∉ S} → Multiplicative (ZMod 2)) :=
  MonoidHom.pi fun p => valuationParity p.val

theorem mem_outsideParity_ker (S : Finset (PrimeIdeal K)) (x : Kˣ) :
    (QuotientGroup.mk x : SquareClass K) ∈ (outsideParity S).ker ↔
      ∀ p : PrimeIdeal K, p ∉ S → (↑(2 : ℕ) : ℤ) ∣ ord p x := by
  rw [MonoidHom.mem_ker, funext_iff, Subtype.forall]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  change Multiplicative.ofAdd (ord p x : ZMod 2) = 1 ↔ _
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem finite_outsideParity_ker (S : Finset (PrimeIdeal K)) :
    Finite (outsideParity S).ker := by
  change Finite ↥(↑(outsideParity S).ker : Set (SquareClass K))
  apply Set.finite_coe_iff.mpr
  refine (finitePowerClasses K 2 (by decide) S).subset ?_
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨x, rfl, (mem_outsideParity_ker S x).mp ha⟩

theorem outsideParity_ker_eq {S : Finset (PrimeIdeal K)} (hS : outsidePrincipal S)
    (a : SquareClass K) :
    a ∈ (outsideParity S).ker ↔ ∃ u : sUnits S, QuotientGroup.mk u.val = a := by
  constructor
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact fun h => hS.exists_sUnit 2 x ((mem_outsideParity_ker S x).mp h)
  · rintro ⟨u, rfl⟩
    apply (mem_outsideParity_ker S u.val).mpr
    intro p hp
    rw [(mem_sUnits S u.val).mp u.property p hp]
    exact dvd_zero _

end B0198.Arithmetic
