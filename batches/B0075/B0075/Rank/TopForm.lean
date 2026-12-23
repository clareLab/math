module

public import B0075.Rank.Difference
public import B0075.Rank.Forms
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace B0075

open Finset Function

noncomputable def divPrimePowCircle (p k : ℕ) : ℤ →+ UnitAddCircle :=
  zmultiplesHom UnitAddCircle (((1 : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle)

theorem divPrimePowCircle_apply (p k : ℕ) (n : ℤ) :
    divPrimePowCircle p k n = (((n : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
  rw [divPrimePowCircle, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]

theorem divPrimePowCircle_eq_zero_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    divPrimePowCircle p k n = 0 ↔ (p : ℤ) ^ k ∣ n := by
  have hpk : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [divPrimePowCircle_apply, AddCircle.coe_eq_zero_iff]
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

theorem divPrimePowCircle_eq_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (m n : ℤ) :
    divPrimePowCircle p k m = divPrimePowCircle p k n ↔ (p : ℤ) ^ k ∣ m - n := by
  rw [← sub_eq_zero, ← map_sub, divPrimePowCircle_eq_zero_iff hp]

theorem divPrimePowCircle_pow_mul {p : ℕ} (hp : 0 < p) (k j : ℕ) (n : ℤ) :
    divPrimePowCircle p (k + j) ((p : ℤ) ^ j * n) = divPrimePowCircle p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [divPrimePowCircle_apply, divPrimePowCircle_apply]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem nsmul_divPrimePowCircle {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    p • divPrimePowCircle p (k + 1) n = divPrimePowCircle p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [divPrimePowCircle_apply, divPrimePowCircle_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  rw [pow_succ]
  field_simp

variable {p : ℕ}

theorem divPrimePowCircle_one_eq [NeZero p] (n : ℤ) :
    divPrimePowCircle p 1 n = ZMod.toAddCircle (n : ZMod p) := by
  rw [ZMod.toAddCircle_intCast, divPrimePowCircle_apply, pow_one]

theorem toAddCircle_mul [NeZero p] (c a : ZMod p) :
    ZMod.toAddCircle (c * a) = c.val • ZMod.toAddCircle a := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem toAddCircle_intCast_mul [NeZero p] (z : ℤ) (a : ZMod p) :
    ZMod.toAddCircle ((z : ZMod p) * a) = z • ZMod.toAddCircle a := by
  rw [← map_zsmul, zsmul_eq_mul]

theorem exists_toAddCircle [NeZero p] {u : UnitAddCircle} (hu : p • u = 0) :
    ∃ a : ZMod p, ZMod.toAddCircle a = u := by
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos p)).1 hu
  refine ⟨m, ?_⟩
  rw [ZMod.toAddCircle_natCast, mul_one]

variable {V : Type} [AddCommGroup V]

noncomputable def topForm (p : ℕ) [NeZero p] (P : V → UnitAddCircle) (k : ℕ) (h : Fin k → V) :
    ZMod p :=
  Function.invFun (ZMod.toAddCircle (N := p)) (cubeDiff P h 0)

theorem nsmul_prime_eq_zero [Module (ZMod p) V] (v : V) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem toAddCircle_topForm [NeZero p] [Module (ZMod p) V] {P : V → UnitAddCircle} {k : ℕ}
    (hP : IsNonclassicalPoly k P) (hk : 1 ≤ k) (h : Fin k → V) (x : V) :
    ZMod.toAddCircle (topForm p P k h) = cubeDiff P h x := by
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
  exact Function.invFun_eq (exists_toAddCircle htor)

variable [Fact p.Prime] [Module (ZMod p) V]

omit [Module (ZMod p) V] in
theorem toAddCircle_additive {P : V → UnitAddCircle} {k : ℕ} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) (h : Fin k → V) (i : Fin k) (a b : V) :
    T (update h i (a + b)) = T (update h i a) + T (update h i b) := by
  have e1 := hT (update h i (a + b)) 0
  rw [cubeDiff_update_add, zero_add, hT _ b, hT _ 0, ← map_add (ZMod.toAddCircle (N := p))] at e1
  exact (ZMod.toAddCircle_injective _ e1).symm

theorem isMultilinearOn_of_toAddCircle {P : V → UnitAddCircle} {k : ℕ} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) : IsMultilinearOn univ T := by
  refine .mk (fun h h' hh => by rw [show h = h' from funext fun i => hh i (mem_univ i)])
    (fun h i _ a b => toAddCircle_additive hT h i a b) (fun h i _ c a => ?_)
  let F : V →+ ZMod p := AddMonoidHom.mk' (fun v => T (update h i v))
    (toAddCircle_additive hT h i)
  have hF : ∀ v, F v = T (update h i v) := fun v => rfl
  rw [← hF, ← hF, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]

omit [Module (ZMod p) V] in
theorem isSymmetricOn_of_toAddCircle {P : V → UnitAddCircle} {k : ℕ}
    {T : (Fin k → V) → ZMod p} (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) :
    IsSymmetricOn univ T := fun σ _ h =>
  ZMod.toAddCircle_injective _ (by rw [← hT _ 0, ← hT _ 0, cubeDiff_comp_equiv])

theorem topForm_eq {P : V → UnitAddCircle} {k : ℕ} (hP : IsNonclassicalPoly k P) (hk : 1 ≤ k)
    {T : (Fin k → V) → ZMod p} (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h))
    (h : Fin k → V) : topForm p P k h = T h :=
  ZMod.toAddCircle_injective _ (by rw [toAddCircle_topForm hP hk h 0, hT h 0])

theorem isMultilinearOn_topForm {P : V → UnitAddCircle} {k : ℕ} (hP : IsNonclassicalPoly k P)
    (hk : 1 ≤ k) : IsMultilinearOn univ (topForm p P k) :=
  isMultilinearOn_of_toAddCircle fun h x => (toAddCircle_topForm hP hk h x).symm

end B0075
