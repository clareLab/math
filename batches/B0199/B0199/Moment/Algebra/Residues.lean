module

public import B0199.Moment.Algebra.LevelPairing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Module

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)}

set_option linter.deprecated false in
theorem toResidue_of_mem {x : SpaceP p n} (hx : x ∈ T) :
    toResidue Z T x = QuotientAddGroup.mk ⟨x, hx⟩ := by
  rw [toResidue, dif_pos hx]

theorem toResidue_add {x y : SpaceP p n} (hx : x ∈ T) (hy : y ∈ T) :
    toResidue Z T (x + y) = toResidue Z T x + toResidue Z T y := by
  rw [toResidue_of_mem hx, toResidue_of_mem hy, toResidue_of_mem (T.add_mem hx hy)]
  rfl

theorem toResidue_zsmul {x : SpaceP p n} (hx : x ∈ T) (k : ℤ) :
    toResidue Z T (k • x) = k • toResidue Z T x := by
  rw [toResidue_of_mem hx, toResidue_of_mem (T.zsmul_mem hx k)]
  rfl

theorem toResidue_sum {ι : Type} (s : Finset ι) (f : ι → SpaceP p n) (hf : ∀ i ∈ s, f i ∈ T) :
    toResidue Z T (∑ i ∈ s, f i) = ∑ i ∈ s, toResidue Z T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, toResidue_of_mem T.zero_mem]
    rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, toResidue_add (hf a (mem_insert_self a s))
      (T.sum_mem fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem toResidue_eq_iff (_hT : IsZStableLattice Z T) {x y : SpaceP p n} (hx : x ∈ T)
    (hy : y ∈ T) : toResidue Z T x = toResidue Z T y ↔ x - y ∈ lamPowSet Z T 1 := by
  rw [toResidue_of_mem hx, toResidue_of_mem hy, QuotientAddGroup.eq, lamPow,
    AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    have : -(x - y) ∈ lamPowSet Z T 1 := by simpa [sub_eq_neg_add] using h
    simpa using (lamPowSet Z T 1).neg_mem this
  · intro h
    have : -(x - y) ∈ lamPowSet Z T 1 := (lamPowSet Z T 1).neg_mem h
    simpa [sub_eq_neg_add] using this

theorem toResidue_eq_zero (hT : IsZStableLattice Z T) {x : SpaceP p n}
    (hx : x ∈ lamPowSet Z T 1) : toResidue Z T x = 0 := by
  have hxT := lamPowSet_le hT 1 hx
  have := (toResidue_eq_iff hT hxT T.zero_mem).mpr (by simpa using hx)
  rw [this, toResidue_of_mem T.zero_mem]
  rfl

theorem out_mem (v : ResidueSpace Z T) : ((Quotient.out v : T) : SpaceP p n) ∈ T :=
  (Quotient.out v : T).2

theorem toResidue_out (v : ResidueSpace Z T) :
    toResidue Z T ((Quotient.out v : T) : SpaceP p n) = v := by
  rw [toResidue_of_mem (out_mem v)]
  exact Quotient.out_eq v

theorem out_toResidue_sub_mem (hT : IsZStableLattice Z T) {x : SpaceP p n} (hx : x ∈ T) :
    ((Quotient.out (toResidue Z T x) : T) : SpaceP p n) - x ∈ lamPowSet Z T 1 :=
  (toResidue_eq_iff hT (out_mem _) hx).mp (toResidue_out _)

set_option linter.deprecated false in
theorem aeval_sub_eval_mem (_hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    (f : ℤ[X]) {x : SpaceP p n} (hx : x ∈ T) :
    (aeval Z f) x - (f.eval 1) • x ∈ lamPowSet Z T 1 := by
  have hd : X - C 1 ∣ f - C (f.eval 1) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  obtain ⟨g, hg⟩ := hd
  generalize hc : f.eval 1 = c at hg ⊢
  have e : f = C c + (X - C 1) * g := by rw [← hg]; ring
  have e2 : aeval Z f = (c : Module.End ℚ_[p] (SpaceP p n)) + (Z - 1) * aeval Z g := by
    rw [e]
    simp [map_add, map_mul]
  have : (aeval Z f) x - c • x = (Z - 1) ((aeval Z g) x) := by
    rw [e2, LinearMap.add_apply, Module.End.mul_apply, Module.End.intCast_apply]
    abel
  rw [this]
  exact ⟨_, aeval_int_mem hT g hx, rfl⟩

theorem toResidue_aeval (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    (f : ℤ[X]) {x : SpaceP p n} (hx : x ∈ T) :
    toResidue Z T ((aeval Z f) x) = (f.eval 1) • toResidue Z T x := by
  rw [← toResidue_zsmul hx]
  exact (toResidue_eq_iff hT (aeval_int_mem hT f hx) (T.zsmul_mem hx _)).mpr
    (aeval_sub_eval_mem hZ hT f hx)

theorem residueOp_toResidue (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {A : Module.End ℚ_[p] (SpaceP p n)} (hA : ∀ x ∈ T, A x ∈ T) (hc : Commute A Z)
    {x : SpaceP p n} (hx : x ∈ T) : residueOp Z T A (toResidue Z T x) = toResidue Z T (A x) := by
  rw [residueOp]
  refine (toResidue_eq_iff hT (hA _ (out_mem _)) (hA _ hx)).mpr ?_
  rw [← map_sub]
  exact commute_mem_lamPowSet hZ hA hc 1 (out_toResidue_sub_mem hT hx)

theorem levelPairing_sum_left (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) {ι : Type} (s : Finset ι) (f : ι → SpaceP p n)
    (y : SpaceP p n) :
    levelPairing β Z j (∑ i ∈ s, f i) y = ∑ i ∈ s, levelPairing β Z j (f i) y := by
  simp only [levelPairing, map_sum, LinearMap.sum_apply, QuotientAddGroup.mk_sum]

theorem levelPairing_sum_right (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) {ι : Type} (s : Finset ι) (x : SpaceP p n)
    (f : ι → SpaceP p n) :
    levelPairing β Z j x (∑ i ∈ s, f i) = ∑ i ∈ s, levelPairing β Z j x (f i) := by
  simp only [levelPairing, map_sum, QuotientAddGroup.mk_sum]

theorem levelPairing_zsmul_left (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) (k : ℤ) (x y : SpaceP p n) :
    levelPairing β Z j (k • x) y = k • levelPairing β Z j x y := by
  simp only [levelPairing, map_zsmul, LinearMap.smul_apply, QuotientAddGroup.mk_zsmul]

set_option linter.deprecated false in
theorem lamInv_pow_lam_pow (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) {a j : ℕ} (h : a ≤ j)
    (x : SpaceP p n) : (lamInv Z ^ j) (((Z - 1) ^ a) x) = (lamInv Z ^ (j - a)) x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, add_comm, pow_add, Module.End.mul_apply, lamInv_pow_apply hZ]

set_option linter.deprecated false in
theorem lam_pow_lamInv_pow (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) {a j : ℕ} (h : j ≤ a)
    (x : SpaceP p n) : ((Z - 1) ^ a) ((lamInv Z ^ j) x) = ((Z - 1) ^ (a - j)) x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, add_comm, pow_add, Module.End.mul_apply, lam_pow_apply hZ]

set_option linter.deprecated false in
theorem lam_pow_lamInv_pow_le (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) {a j : ℕ} (h : a ≤ j)
    (x : SpaceP p n) : ((Z - 1) ^ a) ((lamInv Z ^ j) x) = (lamInv Z ^ (j - a)) x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, Module.End.mul_apply, lam_pow_apply hZ]

set_option linter.deprecated false in
theorem pairing_vanish (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y)
    (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) {a c j : ℕ} (h : j ≤ a + c) {x y : SpaceP p n}
    (hx : x ∈ lamPowSet Z T a) (hy : y ∈ lamPowSet Z T c) : levelPairing β Z j x y = 0 := by
  by_cases ha : j ≤ a
  · exact levelPairing_eq_zero hZ hβT (lamPowSet_mono hT ha hx) (lamPowSet_le hT c hy)
  · push Not at ha
    obtain ⟨x', hx', hxx⟩ := hx
    obtain ⟨y', hy', hyy⟩ := hy
    simp only [LinearMap.toAddMonoidHom_coe] at hxx hyy
    subst hxx hyy
    show (QuotientAddGroup.mk (β ((lamInv Z ^ j) (((Z - 1) ^ a) x')) (((Z - 1) ^ c) y')) :
      QpModZp p) = 0
    apply mk_eq_zero_of_norm_le
    rw [lamInv_pow_lam_pow hZ ha.le, adj_right_pow hZ hβ, norm_neg_one_pow_mul,
      Module.End.mul_apply, lam_pow_lamInv_pow hZ (by omega), ← pow_mul]
    exact hβT _ (pow_mem_of_mem hT _ (lam_pow_mem hT _ hx')) _ hy'

theorem levelPairing_congr (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y)
    (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) {j : ℕ} {x y x' y' : SpaceP p n} (hx : x ∈ T)
    (hy : y ∈ T) (hx' : x' - x ∈ lamPowSet Z T j) (hy' : y' - y ∈ lamPowSet Z T j) :
    levelPairing β Z j x' y' = levelPairing β Z j x y := by
  have h := (levelPairingLaws p n Z T β hZ hT hβ hβT).2.1 j x y (x' - x) (y' - y) hx hy hx' hy'
  rwa [add_sub_cancel, add_sub_cancel] at h

theorem residuePairing_toResidue (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (hT : IsZStableLattice Z T) {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hβ : ∀ x y, β (Z x) (Z y) = β x y) (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1)
    {x y : SpaceP p n} (hx : x ∈ T) (hy : y ∈ T) :
    residuePairing β Z T (toResidue Z T x) (toResidue Z T y) = levelPairing β Z 1 x y :=
  levelPairing_congr hZ hT hβ hβT hx hy (out_toResidue_sub_mem hT hx)
    (out_toResidue_sub_mem hT hy)

theorem residuePairing_zero_left (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (hT : IsZStableLattice Z T) {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) (v : ResidueSpace Z T) :
    residuePairing β Z T 0 v = 0 := by
  have h0 : ((Quotient.out (0 : ResidueSpace Z T) : T) : SpaceP p n) ∈ lamPowSet Z T 1 := by
    have := out_toResidue_sub_mem hT (x := 0) T.zero_mem
    rw [toResidue_of_mem T.zero_mem, sub_zero] at this
    exact this
  exact levelPairing_eq_zero hZ hβT h0 (out_mem v)

theorem pow_pred_pow_sub_mem (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    (c : ℕ) {x : SpaceP p n} (hx : x ∈ T) : ((Z ^ (p - 1)) ^ c) x - x ∈ lamPowSet Z T 1 := by
  have := aeval_sub_eval_mem hZ hT ((X : ℤ[X]) ^ ((p - 1) * c)) hx
  simpa [pow_mul] using this

set_option linter.deprecated false in
theorem levelPairing_split (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)} (hβ : ∀ x y, β (Z x) (Z y) = β x y)
    (hβT : ∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) (a c : ℕ) {x y : SpaceP p n} (hx : x ∈ T)
    (hy : y ∈ T) :
    levelPairing β Z (a + c + 1) (((Z - 1) ^ a) x) (((Z - 1) ^ c) y) =
      ((-1 : ℤ) ^ c) • levelPairing β Z 1 x y := by
  have e1 : levelPairing β Z (a + c + 1) (((Z - 1) ^ a) x) (((Z - 1) ^ c) y) =
      QuotientAddGroup.mk (((-1 : ℚ_[p]) ^ c) *
        β (lamInv Z (((Z ^ (p - 1)) ^ c) x)) y) := by
    simp only [levelPairing]
    rw [lamInv_pow_lam_pow hZ (by omega), adj_right_pow hZ hβ, Module.End.mul_apply,
      lam_pow_lamInv_pow_le hZ (by omega), show a + c + 1 - a - c = 1 by omega, pow_one,
      ← Module.End.mul_apply ((Z ^ (p - 1)) ^ c),
      (commute_lamInv hZ (((Commute.refl Z).pow_left (p - 1)).pow_left c)).eq,
      Module.End.mul_apply]
  have e2 : (QuotientAddGroup.mk (β (lamInv Z (((Z ^ (p - 1)) ^ c) x)) y) : QpModZp p) =
      levelPairing β Z 1 x y := by
    have := levelPairing_congr hZ hT hβ hβT (j := 1) hx hy (pow_pred_pow_sub_mem hZ hT c hx)
      (by rw [sub_self]; exact (lamPowSet Z T 1).zero_mem)
    simpa [levelPairing] using this
  rw [e1, ← e2, ← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

end B0199.Moment.Algebra
