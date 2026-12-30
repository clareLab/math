module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0192

namespace IntegralMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reduction (m : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

def content (A : Matrix ι ι ℤ) : ℕ :=
  Finset.univ.gcd fun i : ι × ι => (A i.1 i.2).natAbs

theorem reduction_eq_zero_iff (m : ℕ) (A : Matrix ι ι ℤ) :
    reduction m A = 0 ↔ m ∣ content A := by
  rw [content, Finset.dvd_gcd_iff]
  constructor
  · intro h p _
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact congrArg (fun M => M p.1 p.2) h
  · intro h
    ext i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr (h (i, j) (Finset.mem_univ _)))

omit [DecidableEq ι] in
theorem content_pos {A : Matrix ι ι ℤ} (h : A ≠ 0) : 0 < content A := by
  apply Nat.pos_of_ne_zero
  intro he
  apply h
  ext i j
  exact Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp he (i, j) (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem content_nsmul (k : ℕ) (A : Matrix ι ι ℤ) :
    content (k • A) = k * content A := by
  unfold content
  simp only [Matrix.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [Finset.gcd_mul_left, normalize_eq]

theorem reduction_mul_eq_zero {m d : ℕ} {A B : Matrix ι ι ℤ}
    (ha : m ∣ content A) (hb : d ∣ content B) :
    reduction (m * d) (A * B) = 0 := by
  rw [content, Finset.dvd_gcd_iff] at ha hb
  ext i j
  change (((A * B) i j : ℤ) : ZMod (m * d)) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro t _
  rw [Int.natCast_dvd, Int.natAbs_mul]
  exact Nat.mul_dvd_mul (ha (i, t) (Finset.mem_univ _)) (hb (t, j) (Finset.mem_univ _))

theorem pow_one_add_of_square_zero {R : Type*} [Ring R] {x : R} (hx : x * x = 0)
    (k : ℕ) : (1 + x) ^ k = 1 + k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hx, smul_zero,
      add_zero, add_assoc, add_comm x, succ_nsmul]

theorem reduction_pow_eq_one_iff {n : ℕ} {A : Matrix ι ι ℤ}
    (ha : A ≠ 1) (hn : reduction n A = 1) (k : ℕ) :
    reduction (n * content (A - 1)) A ^ k = 1 ↔ n ∣ k := by
  let d := content (A - 1)
  have hd : 0 < d := content_pos (sub_ne_zero.mpr ha)
  have h : n ∣ content (A - 1) := by
    rw [← reduction_eq_zero_iff, map_sub, hn, map_one, sub_self]
  have hs := reduction_mul_eq_zero h (dvd_refl (content (A - 1)))
  rw [map_mul] at hs
  have he : reduction (n * d) A = 1 + reduction (n * d) (A - 1) := by
    rw [map_sub, map_one, add_comm, sub_add_cancel]
  change reduction (n * d) A ^ k = 1 ↔ n ∣ k
  rw [he, pow_one_add_of_square_zero hs, add_eq_left, ← map_nsmul,
    reduction_eq_zero_iff, content_nsmul]
  exact mul_dvd_mul_iff_right hd.ne'

def reduceUnit (m : ℕ) : (Matrix ι ι ℤ)ˣ →* (Matrix ι ι (ZMod m))ˣ :=
  Units.map (reduction m).toMonoidHom

theorem exists_orderOf_reduceUnit {n : ℕ} (hn : 0 < n) {A : (Matrix ι ι ℤ)ˣ}
    (ha : A ≠ 1) (hc : reduceUnit n A = 1) :
    ∃ m : ℕ, 0 < m ∧ orderOf (reduceUnit m A) = n := by
  let m := n * content (A.val - 1)
  have h : A.val ≠ 1 := fun e => ha (Units.ext e)
  have he (k : ℕ) : reduceUnit m A ^ k = 1 ↔ n ∣ k := by
    rw [← reduction_pow_eq_one_iff h (show reduction n A.val = 1 from
      congrArg Units.val hc) k]
    exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩
  refine ⟨m, Nat.mul_pos hn (content_pos (sub_ne_zero.mpr h)), (orderOf_eq_iff hn).mpr ?_⟩
  exact ⟨(he n).mpr dvd_rfl, fun k hk hp e => hk.not_ge (Nat.le_of_dvd hp ((he k).mp e))⟩

end IntegralMatrix

end B0192
