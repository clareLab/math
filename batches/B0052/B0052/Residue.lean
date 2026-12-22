module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace B0052

variable {p : ℕ} [Fact p.Prime]

def reduce : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

def lift (c : ZMod p) : ZMod (p ^ 2) := (c.val : ZMod (p ^ 2))

omit [Fact p.Prime] in
theorem reduce_natCast (n : ℕ) : reduce (n : ZMod (p ^ 2)) = (n : ZMod p) := map_natCast _ n

theorem reduce_lift (c : ZMod p) : reduce (lift c) = c := by
  rw [lift, reduce_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
theorem reduce_prime : reduce (p : ZMod (p ^ 2)) = 0 := by
  rw [reduce_natCast, ZMod.natCast_self]

omit [Fact p.Prime] in
theorem lift_zero : lift (0 : ZMod p) = 0 := by
  rw [lift, ZMod.val_zero, Nat.cast_zero]

omit [Fact p.Prime] in
theorem prime_mul_prime : (p : ZMod (p ^ 2)) * p = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

theorem eq_prime_mul_lift {a : ZMod (p ^ 2)} (h : reduce a = 0) : ∃ c : ZMod p, a = p * lift c := by
  have hp := (Fact.out : p.Prime).pos
  have ha : a = (a.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val a).symm
  rw [ha, reduce_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hlt : a.val < p ^ 2 := ZMod.val_lt a
  have hkp : k < p := by
    rw [hk, pow_two] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨(k : ZMod p), ?_⟩
  rw [ha, hk, lift, ZMod.val_natCast, Nat.mod_eq_of_lt hkp, Nat.cast_mul]

theorem prime_mul_eq (a : ZMod (p ^ 2)) : (p : ZMod (p ^ 2)) * a = p * lift (reduce a) := by
  obtain ⟨c, hc⟩ := eq_prime_mul_lift (a := a - lift (reduce a)) (by
    rw [map_sub, reduce_lift, sub_self])
  rw [← sub_eq_zero, ← mul_sub, hc, ← mul_assoc, prime_mul_prime, zero_mul]

theorem prime_mul_lift_eq_zero {c : ZMod p} : (p : ZMod (p ^ 2)) * lift c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have hp := (Fact.out : p.Prime).pos
    rw [lift, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_two] at h
    have hdvd : p ∣ c.val := Nat.dvd_of_mul_dvd_mul_left hp h
    have hval : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt c)
    exact (ZMod.val_eq_zero c).mp hval
  · rintro rfl
    rw [lift_zero, mul_zero]

theorem prime_mul_lift_add (a b : ZMod p) :
    (p : ZMod (p ^ 2)) * lift (a + b) = p * (lift a + lift b) := by
  rw [prime_mul_eq (lift a + lift b), map_add, reduce_lift, reduce_lift]

theorem prime_mul_lift_neg (a : ZMod p) : (p : ZMod (p ^ 2)) * lift (-a) = -(p * lift a) := by
  rw [← add_eq_zero_iff_eq_neg, ← mul_add, ← prime_mul_lift_add, neg_add_cancel, lift_zero,
    mul_zero]

theorem exists_correction {a : ZMod (p ^ 2)} (h : reduce a = 0) :
    ∃ c : ZMod p, ∀ b : ZMod (p ^ 2), reduce b = -c → a + p * b = 0 := by
  obtain ⟨c, rfl⟩ := eq_prime_mul_lift h
  refine ⟨c, fun b hb => ?_⟩
  rw [prime_mul_eq b, hb, prime_mul_lift_neg, add_neg_cancel]

def reduceVec : (Fin 3 → ZMod (p ^ 2)) →+ (Fin 3 → ZMod p) where
  toFun y i := reduce (y i)
  map_zero' := by
    funext i
    exact map_zero reduce
  map_add' x y := by
    funext i
    exact map_add reduce (x i) (y i)

def liftVec (z : Fin 3 → ZMod p) : Fin 3 → ZMod (p ^ 2) := fun i => lift (z i)

theorem reduceVec_liftVec (z : Fin 3 → ZMod p) : reduceVec (liftVec z) = z := by
  funext i
  exact reduce_lift (z i)

omit [Fact p.Prime] in
theorem liftVec_zero : liftVec (0 : Fin 3 → ZMod p) = 0 := by
  funext i
  exact lift_zero

omit [Fact p.Prime] in
theorem reduceVec_smul (c : ZMod (p ^ 2)) (y : Fin 3 → ZMod (p ^ 2)) :
    reduceVec (c • y) = reduce c • reduceVec y := by
  funext i
  exact map_mul reduce c (y i)

omit [Fact p.Prime] in
theorem reduceVec_prime_smul (y : Fin 3 → ZMod (p ^ 2)) :
    reduceVec ((p : ZMod (p ^ 2)) • y) = 0 := by
  rw [reduceVec_smul, reduce_prime, zero_smul]

omit [Fact p.Prime] in
theorem reduceVec_add_prime_smul (x y : Fin 3 → ZMod (p ^ 2)) :
    reduceVec (x + (p : ZMod (p ^ 2)) • y) = reduceVec x := by
  rw [map_add, reduceVec_prime_smul, add_zero]

omit [Fact p.Prime] in
theorem reduce_dotProduct (x y : Fin 3 → ZMod (p ^ 2)) :
    reduce (x ⬝ᵥ y) = reduceVec x ⬝ᵥ reduceVec y :=
  RingHom.map_dotProduct reduce x y

theorem eq_prime_smul_liftVec {y : Fin 3 → ZMod (p ^ 2)} (h : reduceVec y = 0) :
    ∃ z : Fin 3 → ZMod p, y = (p : ZMod (p ^ 2)) • liftVec z := by
  have hc : ∀ i, ∃ c : ZMod p, y i = p * lift c := fun i =>
    eq_prime_mul_lift (congrFun h i)
  choose c hc using hc
  exact ⟨c, funext fun i => hc i⟩

theorem prime_smul_eq (y : Fin 3 → ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) • y = (p : ZMod (p ^ 2)) • liftVec (reduceVec y) := by
  funext i
  exact prime_mul_eq (y i)

theorem prime_smul_liftVec_eq_zero {z : Fin 3 → ZMod p} :
    (p : ZMod (p ^ 2)) • liftVec z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext i
    exact prime_mul_lift_eq_zero.mp (congrFun h i)
  · rintro rfl
    rw [liftVec_zero, smul_zero]

theorem prime_smul_liftVec_add (a b : Fin 3 → ZMod p) :
    (p : ZMod (p ^ 2)) • liftVec (a + b) = (p : ZMod (p ^ 2)) • (liftVec a + liftVec b) := by
  funext i
  exact prime_mul_lift_add (a i) (b i)

theorem prime_smul_liftVec_neg (a : Fin 3 → ZMod p) :
    (p : ZMod (p ^ 2)) • liftVec (-a) = -((p : ZMod (p ^ 2)) • liftVec a) := by
  funext i
  exact prime_mul_lift_neg (a i)

end B0052
