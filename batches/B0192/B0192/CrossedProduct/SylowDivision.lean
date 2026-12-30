module

public import B0192.CrossedProduct.QuotientDivision
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

theorem exists_unit_basis :
    let _ : Module K X.R := Module.compHom X.R X.coeff
    Nonempty (Module.Basis G K X.R) := by
  let _ : Module K X.R := Module.compHom X.R X.coeff
  let f := Finsupp.linearCombination K (fun g => (X.unit g : X.R))
  have hf : Function.Bijective f := X.bijective
  exact ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective f hf).symm⟩

theorem card_dvd_finrank [Finite G] (V : Type u) [AddCommGroup V] [Module X.R V]
    (H : Subgroup G) (hh : NoZeroDivisors (X.sub H)) :
    let _ : Module K V := Module.compHom V X.coeff
    Nat.card H ∣ Module.finrank K V := by
  let Y := X.restrict H
  let _ := Y.nontrivial
  let _ : NoZeroDivisors Y.R := hh
  let _ : DivisionRing Y.R := DivisionRing.ofIsUnitOrEqZero Y.isUnit_or_eq_zero_of_finite
  let _ : Module K Y.R := Module.compHom Y.R Y.coeff
  let _ : Module K V := Module.compHom V X.coeff
  let _ : Module Y.R V := Module.compHom V (X.sub H).subtype
  let _ : IsScalarTower K Y.R V :=
    ⟨fun a b x => mul_smul (X.coeff a) (show X.sub H from b).val x⟩
  obtain ⟨e⟩ := Y.exists_unit_basis
  have he : Module.finrank K Y.R = Nat.card H := Module.finrank_eq_nat_card_basis e
  exact he ▸ Module.finrank_dvd_finrank_right K Y.R V

theorem noZeroDivisors_of_sylow [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ∃ P : Sylow p G, NoZeroDivisors (X.sub (P : Subgroup G))) :
    NoZeroDivisors X.R := by
  let _ : Module K X.R := Module.compHom X.R X.coeff
  obtain ⟨e⟩ := X.exists_unit_basis
  let _ : Module.Finite K X.R := Module.Finite.of_basis e
  have he : Module.finrank K X.R = Nat.card G := Module.finrank_eq_nat_card_basis e
  constructor
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  let f : X.R →ₗ[X.R] X.R :=
    { toFun := fun x => x * b
      map_add' := fun x y => add_mul x y b
      map_smul' := fun c x => mul_assoc c x b }
  let V := f.ker
  let _ : Module K V := Module.compHom V X.coeff
  let j : V →ₗ[K] X.R :=
    { toFun := fun x => x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective j := Subtype.val_injective
  let _ := Module.Finite.of_injective j hi
  have hp : 0 < Module.finrank K V := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨a, hab⟩, fun h => ha (congrArg Subtype.val h)⟩
  have hd : Nat.card G ∣ Module.finrank K V := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p k hprime hk
    by_cases hz : k = 0
    · simp [hz]
    let _ : Fact p.Prime := ⟨hprime⟩
    obtain ⟨P, hP⟩ := h p hprime (dvd_trans (dvd_pow_self p hz) hk)
    exact (P.pow_dvd_card_of_pow_dvd_card hk).trans (X.card_dvd_finrank V P hP)
  have ht : j.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hi, he]
    exact le_antisymm (he ▸ LinearMap.finrank_le_finrank_of_injective hi)
      (Nat.le_of_dvd hp hd)
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp ht 1
  have hxb : x.val * b = 0 := x.2
  rwa [show x.val = 1 from hx, one_mul] at hxb

theorem hasUniqueLinnell_of_quotient_sylow {N : Subgroup G} [N.Normal] [N.FiniteIndex]
    {B : DivRep (X.sub N)} (hb : X.IsHughesFree N B)
    {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)
    {Y : CrossedProduct B.D (G ⧸ N)} (q : X.R →+* Y.R)
    (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ N) →
      ∃ P : Sylow p (G ⧸ N), NoZeroDivisors (Y.sub (P : Subgroup (G ⧸ N)))) :
    X.HasUniqueLinnell :=
  X.hasUniqueLinnell_of_quotient_domain hb hs q hq hu (Y.noZeroDivisors_of_sylow h)


end B0192.CrossedProduct
