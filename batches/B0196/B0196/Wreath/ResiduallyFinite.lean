module

public import B0196.Wreath.Congr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0196

open Statements

noncomputable section

theorem residuallyFinite_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) [Group.ResiduallyFinite H] : Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f g)
    (fun h => hg (hf (h.trans f.map_one.symm)))
  exact ⟨K.comap f, fun h => hK h⟩

theorem residuallyFinite_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.ResiduallyFinite G ↔ Group.ResiduallyFinite H :=
  ⟨fun _ => residuallyFinite_of_injective e.symm.toMonoidHom e.symm.injective,
    fun _ => residuallyFinite_of_injective e.toMonoidHom e.injective⟩

theorem RegularWreathProduct.commute_of_right_eq_one {D Q : Type*} [Group D] [Group Q]
    (hD : ∀ a b : D, a * b = b * a) {x y : D ≀ᵣ Q} (hx : x.right = 1) (hy : y.right = 1) :
    Commute x y := by
  show x * y = y * x
  refine RegularWreathProduct.ext ?_ ?_
  · funext k
    simp only [RegularWreathProduct.mul_left, hx, hy, inv_one, one_mul, Pi.mul_apply]
    exact hD _ _
  · simp [RegularWreathProduct.mul_right, hx, hy]

namespace restrictedWreath

variable {A : Type*} [Group A]

def zmodHom (N : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod N) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod N))

theorem zmodHom_apply (N : ℕ) (k : Multiplicative ℤ) :
    zmodHom N k = Multiplicative.ofAdd ((Multiplicative.toAdd k : ℤ) : ZMod N) := rfl

def separatingBase (U : Subgroup A) [U.Normal] (N : ℕ) :
    A →* (A ⧸ U) ≀ᵣ Multiplicative (ZMod N) where
  toFun a := ⟨Pi.mulSingle 1 (a : A ⧸ U), 1⟩
  map_one' := by
    refine RegularWreathProduct.ext ?_ rfl
    simp [RegularWreathProduct.one_left]
  map_mul' a b := by
    refine RegularWreathProduct.ext ?_ (by simp [RegularWreathProduct.mul_right])
    funext x
    simp [RegularWreathProduct.mul_left, Pi.mulSingle_mul]

theorem separatingBase_left (U : Subgroup A) [U.Normal] (N : ℕ) (a : A) :
    (separatingBase U N a).left = Pi.mulSingle 1 (a : A ⧸ U) := rfl

def separatingShift (N : ℕ) (U : Subgroup A) [U.Normal] : (A ⧸ U) ≀ᵣ Multiplicative (ZMod N) :=
  RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod N))

theorem quotient_comm (hA : ∀ a b : A, a * b = b * a) (U : Subgroup A) [U.Normal]
    (x y : A ⧸ U) : x * y = y * x := by
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  rw [← QuotientGroup.mk_mul, hA, QuotientGroup.mk_mul]

theorem separatingShift_zpow (N : ℕ) (U : Subgroup A) [U.Normal] (m : ℤ) :
    separatingShift N U ^ m = RegularWreathProduct.inl (Multiplicative.ofAdd (m : ZMod N)) := by
  rw [separatingShift, ← map_zpow, ← ofAdd_zsmul, zsmul_one]

theorem separating_commute (hA : ∀ a b : A, a * b = b * a) (U : Subgroup A) [U.Normal]
    (N : ℕ) (a b : A) (m : ℤ) (_ : m ≠ 0) :
    Commute (separatingBase U N a)
      (separatingShift N U ^ m * separatingBase U N b * (separatingShift N U ^ m)⁻¹) := by
  refine RegularWreathProduct.commute_of_right_eq_one (quotient_comm hA U) rfl ?_
  change RegularWreathProduct.rightHom
    (separatingShift N U ^ m * separatingBase U N b * (separatingShift N U ^ m)⁻¹) = 1
  have hb : RegularWreathProduct.rightHom (separatingBase U N b) = 1 := rfl
  rw [map_mul, map_mul, map_inv, hb, mul_one, mul_inv_cancel]

variable (hA : ∀ a b : A, a * b = b * a) (U : Subgroup A) [U.Normal] (N : ℕ)

def separatingHom : restrictedWreath A →* (A ⧸ U) ≀ᵣ Multiplicative (ZMod N) :=
  lift (φ := separatingBase U N) (τ := separatingShift N U) (separating_commute hA U N)

theorem separatingHom_right (g : restrictedWreath A) :
    (separatingHom hA U N g).right = zmodHom N (g : A ≀ᵣ Multiplicative ℤ).right := by
  have h : (RegularWreathProduct.rightHom).comp (separatingHom hA U N) =
      (zmodHom N).comp (RegularWreathProduct.rightHom.comp (restrictedWreath A).subtype) := by
    refine hom_ext (fun a => ?_) ?_
    · simp only [MonoidHom.comp_apply, separatingHom, lift_single_one]
      exact (map_one (zmodHom N)).symm
    · simp only [MonoidHom.comp_apply, separatingHom, lift_shift]
      show Multiplicative.ofAdd (1 : ZMod N) = zmodHom N (Multiplicative.ofAdd 1)
      rw [zmodHom_apply]
      simp
  exact congrArg (fun f => f g) h

theorem separatingHom_single (k : Multiplicative ℤ) (a : A) :
    (separatingHom hA U N (single k a)).left = Pi.mulSingle (zmodHom N k) (a : A ⧸ U) ∧
      (separatingHom hA U N (single k a)).right = 1 := by
  refine ⟨?_, by rw [separatingHom_right]; simp⟩
  rw [separatingHom, lift_single, conjugates_apply, separatingShift_zpow]
  funext j
  simp only [RegularWreathProduct.mul_left,
    RegularWreathProduct.inv_left, RegularWreathProduct.left_inl, RegularWreathProduct.right_inl,
    Pi.one_apply, one_mul, Pi.mul_apply, inv_one, mul_one]
  by_cases hj : j = zmodHom N k
  · subst hj
    simp [zmodHom_apply, separatingBase_left]
  · rw [Pi.mulSingle_eq_of_ne hj, separatingBase_left, Pi.mulSingle_eq_of_ne]
    intro h
    apply hj
    rw [zmodHom_apply, ← mul_one (Multiplicative.ofAdd _), ← h, mul_inv_cancel_left]

theorem separatingHom_baseProduct (i : Multiplicative ℤ) (S : Finset (Multiplicative ℤ))
    (f : Multiplicative ℤ → A) (hS : ∀ k ∈ S, k ≠ i → zmodHom N k ≠ zmodHom N i) :
    (separatingHom hA U N (baseProduct S f)).left (zmodHom N i) =
      if i ∈ S then (f i : A ⧸ U) else 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [baseProduct]
  | insert k S hk ih =>
    have hp : baseProduct (insert k S) f = single k (f k) * baseProduct S f :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hk
    obtain ⟨h1, h2⟩ := separatingHom_single hA U N k (f k)
    rw [hp, map_mul, RegularWreathProduct.mul_left]
    simp only [Pi.mul_apply, h1, h2, inv_one, one_mul,
      ih (fun l hl => hS l (Finset.mem_insert_of_mem hl)), Finset.mem_insert]
    by_cases hki : k = i
    · subst hki
      simp [hk]
    · rw [Pi.mulSingle_eq_of_ne (hS k (Finset.mem_insert_self k S) hki).symm, one_mul]
      simp [Ne.symm hki]

end restrictedWreath

open restrictedWreath in
theorem restrictedWreath_residuallyFinite_iff (A : Type*) [Group A] :
    Group.ResiduallyFinite (restrictedWreath A) ↔
      Group.ResiduallyFinite A ∧ ∀ a b : A, a * b = b * a := by
  constructor
  · intro h
    refine ⟨residuallyFinite_of_injective (single 1) (single_injective 1), fun a b => ?_⟩
    by_contra hab
    have hne : single 1 (a * b) ≠ single 1 (b * a) := fun e => hab (single_injective 1 e)
    obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ hne
    apply hN
    let π := QuotientGroup.mk' N.toSubgroup
    change π (single 1 (a * b)) = π (single 1 (b * a))
    have : Finite (restrictedWreath A ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have hfin : IsOfFinOrder (π shift) := isOfFinOrder_of_finite _
    have hm : 0 < orderOf (π shift) := hfin.orderOf_pos
    set m := orderOf (π shift)
    have hs : π (shiftHom (Multiplicative.ofAdd (m : ℤ))) = 1 := by
      rw [← shift_zpow, map_zpow, zpow_natCast, pow_orderOf_eq_one]
    have hne1 : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd (m : ℤ) := by
      intro e
      have e' := congrArg Multiplicative.toAdd e
      simp only [toAdd_one, toAdd_ofAdd] at e'
      omega
    have hc := (commute_single hne1 a b).map π
    have hb : π (single (Multiplicative.ofAdd (m : ℤ)) b) = π (single 1 b) := by
      rw [← mul_one (Multiplicative.ofAdd (m : ℤ)), ← shiftHom_conj, map_mul, map_mul, map_inv,
        hs, one_mul, inv_one, mul_one]
    rw [map_mul, map_mul, map_mul, map_mul, ← hb]
    exact hc.eq
  · rintro ⟨hA, hcomm⟩
    refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg => ?_
    by_cases hr : (g : A ≀ᵣ Multiplicative ℤ).right = 1
    · have hl : ∃ i, (g : A ≀ᵣ Multiplicative ℤ).left i ≠ 1 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hg (restrictedWreath.ext (funext hcon) hr)
      obtain ⟨i, hi⟩ := hl
      obtain ⟨U, hU⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hi
      set S := support g
      set N := S.sum (fun k => (Multiplicative.toAdd k - Multiplicative.toAdd i).natAbs) + 1
      have : Finite (A ⧸ U.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (Multiplicative (ZMod N)) := inferInstanceAs (Finite (ZMod N))
      refine ⟨_, inferInstance, inferInstance, separatingHom hcomm U.toSubgroup N, fun h => ?_⟩
      have hsep : ∀ k ∈ S, k ≠ i → zmodHom N k ≠ zmodHom N i := by
        intro k hk hki e
        rw [zmodHom_apply, zmodHom_apply] at e
        have e' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (Multiplicative.ofAdd.injective e)
        have hd : Multiplicative.toAdd i - Multiplicative.toAdd k ≠ 0 := by
          intro h0
          exact hki (Multiplicative.toAdd.injective (by omega))
        have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
          (by simpa using Int.natAbs_dvd_natAbs.mpr e')
        have h2 : (Multiplicative.toAdd k - Multiplicative.toAdd i).natAbs ≤
            S.sum (fun k => (Multiplicative.toAdd k - Multiplicative.toAdd i).natAbs) :=
          Finset.single_le_sum (f := fun k => (Multiplicative.toAdd k -
            Multiplicative.toAdd i).natAbs) (fun _ _ => Nat.zero_le _) hk
        have h3 : (Multiplicative.toAdd i - Multiplicative.toAdd k).natAbs =
            (Multiplicative.toAdd k - Multiplicative.toAdd i).natAbs := by
          rw [← Int.natAbs_neg, neg_sub]
        omega
      have hg' := eq_baseProduct_mul g S le_rfl
      rw [hr, map_one, mul_one] at hg'
      have hv := separatingHom_baseProduct hcomm U.toSubgroup N i S
        (g : A ≀ᵣ Multiplicative ℤ).left hsep
      rw [← hg', h] at hv
      simp only [show i ∈ S from (mem_support g i).mpr hi, ↓reduceIte] at hv
      apply hU
      rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff, ← QuotientGroup.eq_one_iff]
      exact hv.symm
    · set q := Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right
      have hq : q ≠ 0 := fun h => hr (Multiplicative.toAdd.injective h)
      set N := q.natAbs + 1
      have : Finite (Multiplicative (ZMod N)) := inferInstanceAs (Finite (ZMod N))
      have : Finite (A ⧸ (⊤ : Subgroup A)) := Subgroup.finite_quotient_of_finiteIndex
      refine ⟨_, inferInstance, inferInstance, separatingHom hcomm ⊤ N, fun h => ?_⟩
      have hv := separatingHom_right hcomm ⊤ N g
      rw [h, RegularWreathProduct.one_right, zmodHom_apply] at hv
      have hz : ((q : ℤ) : ZMod N) = 0 := by
        have := congrArg Multiplicative.toAdd hv
        simpa using this.symm
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using Int.natAbs_dvd_natAbs.mpr hz)
      omega

end

end B0196
