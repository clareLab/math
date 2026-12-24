module

public import B0055.Difference
public import B0055.Forms
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace B0055

open Finset Function Statements

noncomputable def circleDiv (p k : ℕ) : ℤ →+ UnitAddCircle :=
  zmultiplesHom UnitAddCircle (((1 : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle)

theorem circleDiv_apply (p k : ℕ) (n : ℤ) :
    circleDiv p k n = (((n : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
  rw [circleDiv, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]

theorem circleDiv_eq_zero_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    circleDiv p k n = 0 ↔ (p : ℤ) ^ k ∣ n := by
  have hpk : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [circleDiv_apply, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hpk] at hm
    refine ⟨m, ?_⟩
    exact_mod_cast (by rw [← hm]; ring : (n : ℝ) = (p : ℝ) ^ k * m)
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    field_simp

theorem circleDiv_eq_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (m n : ℤ) :
    circleDiv p k m = circleDiv p k n ↔ (p : ℤ) ^ k ∣ m - n := by
  rw [← sub_eq_zero, ← map_sub, circleDiv_eq_zero_iff hp]

theorem circleDiv_pow_mul {p : ℕ} (hp : 0 < p) (k j : ℕ) (n : ℤ) :
    circleDiv p (k + j) ((p : ℤ) ^ j * n) = circleDiv p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [circleDiv_apply, circleDiv_apply]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem nsmul_circleDiv {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    p • circleDiv p (k + 1) n = circleDiv p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [circleDiv_apply, circleDiv_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  rw [pow_succ]
  field_simp

theorem toCircle_eq_circleDiv (p : ℕ) (a : ZMod p) : toCircle p a = circleDiv p 1 a.val := by
  rw [circleDiv_apply, pow_one, Int.cast_natCast]
  rfl

variable {p : ℕ}

theorem circleDiv_one_eq [NeZero p] (n : ℤ) : circleDiv p 1 n = toCircle p (n : ZMod p) := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_iff (NeZero.pos p), pow_one]
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 ?_
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem toCircle_add [NeZero p] (a b : ZMod p) :
    toCircle p (a + b) = toCircle p a + toCircle p b := by
  rw [toCircle_eq_circleDiv p a, toCircle_eq_circleDiv p b, ← map_add, circleDiv_one_eq]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem toCircle_zero : toCircle p 0 = 0 := by
  simp [toCircle]

noncomputable def toCircleHom (p : ℕ) [NeZero p] : ZMod p →+ UnitAddCircle where
  toFun := toCircle p
  map_zero' := toCircle_zero
  map_add' := toCircle_add

theorem toCircleHom_apply [NeZero p] (a : ZMod p) : toCircleHom p a = toCircle p a := rfl

theorem toCircle_eq_zero_iff [NeZero p] (a : ZMod p) : toCircle p a = 0 ↔ a = 0 := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_zero_iff (NeZero.pos p), pow_one,
    Int.natCast_dvd_natCast]
  constructor
  · intro h
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a))
  · rintro rfl
    simp

theorem toCircle_injective [NeZero p] : Injective (toCircle p) :=
  (injective_iff_map_eq_zero (toCircleHom p)).2 fun a ha => (toCircle_eq_zero_iff a).1 ha

theorem toCircle_mul [NeZero p] (c a : ZMod p) : toCircle p (c * a) = c.val • toCircle p a := by
  rw [← toCircleHom_apply, ← toCircleHom_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem toCircle_sum [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    toCircle p (∑ a ∈ s, f a) = ∑ a ∈ s, toCircle p (f a) :=
  map_sum (toCircleHom p) f s

theorem toCircle_neg [NeZero p] (a : ZMod p) : toCircle p (-a) = -toCircle p a :=
  map_neg (toCircleHom p) a

theorem toCircle_sub [NeZero p] (a b : ZMod p) :
    toCircle p (a - b) = toCircle p a - toCircle p b :=
  map_sub (toCircleHom p) a b

theorem toCircle_intCast_mul [NeZero p] (z : ℤ) (a : ZMod p) :
    toCircle p ((z : ZMod p) * a) = z • toCircle p a := by
  rw [← toCircleHom_apply, ← toCircleHom_apply, ← map_zsmul, zsmul_eq_mul]

theorem exists_toCircle [NeZero p] {u : UnitAddCircle} (hu : p • u = 0) :
    ∃ a : ZMod p, toCircle p a = u := by
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos p)).1 hu
  refine ⟨m, ?_⟩
  rw [toCircle, ZMod.val_cast_of_lt hm, mul_one]

variable {V : Type} [AddCommGroup V]

noncomputable def topForm (p : ℕ) (P : V → UnitAddCircle) (k : ℕ) (h : Fin k → V) : ZMod p :=
  Function.invFun (toCircle p) (cubeDiff P h 0)

theorem nsmul_prime_eq_zero [Module (ZMod p) V] (v : V) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem toCircle_topForm [NeZero p] [Module (ZMod p) V] {P : V → UnitAddCircle} {k : ℕ}
    (hP : IsNonclassicalPoly k P) (hk : 1 ≤ k) (h : Fin k → V) (x : V) :
    toCircle p (topForm p P k h) = cubeDiff P h x := by
  have hx : cubeDiff P h x = cubeDiff P h 0 := by simpa using hP.cubeDiff_add h 0 x
  let i : Fin k := ⟨0, hk⟩
  let F : V →+ UnitAddCircle := AddMonoidHom.mk' (fun v => cubeDiff P (update h i v) 0)
    fun a b => by
      rw [cubeDiff_update_add, hP.cubeDiff_add]
  have htor : p • cubeDiff P h 0 = 0 := by
    have h1 : F (h i) = cubeDiff P h 0 := by
      show cubeDiff P (update h i (h i)) 0 = _
      rw [update_eq_self]
    rw [← h1, ← map_nsmul, nsmul_prime_eq_zero, map_zero]
  rw [hx, topForm]
  exact Function.invFun_eq (exists_toCircle htor)

variable [Fact p.Prime] [Module (ZMod p) V]

omit [Module (ZMod p) V] in
theorem toCircle_additive {P : V → UnitAddCircle} {k : ℕ} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = toCircle p (T h)) (h : Fin k → V) (i : Fin k) (a b : V) :
    T (update h i (a + b)) = T (update h i a) + T (update h i b) := by
  have e1 := hT (update h i (a + b)) 0
  rw [cubeDiff_update_add, zero_add, hT _ b, hT _ 0, ← toCircle_add] at e1
  exact (toCircle_injective e1).symm

theorem isMultilinearOn_of_toCircle {P : V → UnitAddCircle} {k : ℕ} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = toCircle p (T h)) : IsMultilinearOn univ T where
  eq_of_eqOn h h' hh := by rw [show h = h' from funext fun i => hh i (mem_univ i)]
  map_add h i _ a b := toCircle_additive hT h i a b
  map_smul h i _ c a := by
    let F : V →+ ZMod p := AddMonoidHom.mk' (fun v => T (update h i v))
      (toCircle_additive hT h i)
    have hF : ∀ v, F v = T (update h i v) := fun v => rfl
    rw [← hF, ← hF, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]

omit [Module (ZMod p) V] in
theorem isSymmetricOn_of_toCircle {P : V → UnitAddCircle} {k : ℕ}
    {T : (Fin k → V) → ZMod p} (hT : ∀ h x, cubeDiff P h x = toCircle p (T h)) :
    IsSymmetricOn univ T := fun σ _ h =>
  toCircle_injective (by rw [← hT _ 0, ← hT _ 0, cubeDiff_comp_equiv])

theorem topForm_eq {P : V → UnitAddCircle} {k : ℕ} (hP : IsNonclassicalPoly k P) (hk : 1 ≤ k)
    {T : (Fin k → V) → ZMod p} (hT : ∀ h x, cubeDiff P h x = toCircle p (T h))
    (h : Fin k → V) : topForm p P k h = T h :=
  toCircle_injective (by rw [toCircle_topForm hP hk h 0, hT h 0])

theorem isMultilinearOn_topForm {P : V → UnitAddCircle} {k : ℕ} (hP : IsNonclassicalPoly k P)
    (hk : 1 ≤ k) : IsMultilinearOn univ (topForm p P k) :=
  isMultilinearOn_of_toCircle fun h x => (toCircle_topForm hP hk h x).symm

end B0055
