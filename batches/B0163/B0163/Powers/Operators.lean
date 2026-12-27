module

public import B0163.Powers.Shift
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {d : ℕ}

def powerExtension (f : ℕ → GL (Fin d) k) (m n : ℕ) : GL (Fin d) k :=
  f (n % m) * f m ^ (n / m)

theorem powerExtension_add_self (f : ℕ → GL (Fin d) k) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    powerExtension f m (n + m) = powerExtension f m n * f m := by
  unfold powerExtension
  rw [Nat.add_mod_right, Nat.add_div_right n hm, pow_succ, mul_assoc]

theorem powerExtension_of_lt (f : ℕ → GL (Fin d) k) {m n : ℕ} (hn : n < m) :
    powerExtension f m n = f n := by
  unfold powerExtension
  rw [Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, pow_zero, mul_one]

theorem powerExtension_of_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {m n : ℕ} (hm : 0 < m)
    (hn : n ≤ m) : powerExtension f m n = f n := by
  rcases lt_or_eq_of_le hn with h | h
  · exact powerExtension_of_lt f h
  · subst h
    unfold powerExtension
    rw [Nat.mod_self, Nat.div_self hm, pow_one, hf0, one_mul]

theorem powerExtension_step (f : ℕ → GL (Fin d) k) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    powerExtension f m (n + 1) * (powerExtension f m n)⁻¹ =
      powerExtension f m (n % m + 1) * (powerExtension f m (n % m))⁻¹ := by
  have key : ∀ q t, powerExtension f m (t + m * q + 1) * (powerExtension f m (t + m * q))⁻¹ =
      powerExtension f m (t + 1) * (powerExtension f m t)⁻¹ := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show t + m * (q + 1) + 1 = (t + m * q + 1) + m by ring,
        show t + m * (q + 1) = (t + m * q) + m by ring, powerExtension_add_self f hm,
        powerExtension_add_self f hm, ← ih]
      group
  have := key (n / m) (n % m)
  rw [Nat.mod_add_div n m] at this
  exact this

variable {m : ℕ} [NeZero m]

def shiftCoefficient (f : ℕ → GL (Fin d) k) (b : ℕ) (z : ZMod m) : GL (Fin d) k :=
  powerExtension f m (z.val + b) * (powerExtension f m z.val)⁻¹

def perturbedShift (f : ℕ → GL (Fin d) k) : GL (Fin d × ZMod m) k :=
  blockShiftUnit (1 : ZMod m) (shiftCoefficient f 1)

def cyclicShift : GL (Fin d × ZMod m) k :=
  blockShiftUnit (1 : ZMod m) (fun _ => (1 : GL (Fin d) k))

theorem cyclicShift_val :
    ((cyclicShift : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) =
      blockShift (1 : ZMod m) (fun _ => (1 : Matrix (Fin d) (Fin d) k)) := by
  rw [cyclicShift, blockShiftUnit_val]
  simp only [Units.val_one]

theorem cyclicShift_pow_val (a : ℕ) :
    (((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) =
      blockShift (a : ZMod m) (fun _ => (1 : Matrix (Fin d) (Fin d) k)) := by
  rw [Units.val_pow_eq_pow_val, cyclicShift_val, blockShift_pow, mul_one]

theorem cyclicShift_pow_self :
    (cyclicShift : GL (Fin d × ZMod m) k) ^ m = 1 := by
  apply Units.ext
  rw [cyclicShift_pow_val, ZMod.natCast_self, Units.val_one]
  exact blockShift_zero_one

theorem perturbedShift_pow_val (f : ℕ → GL (Fin d) k) (b : ℕ) :
    (((perturbedShift f : GL (Fin d × ZMod m) k) ^ b : GL (Fin d × ZMod m) k) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) =
      blockShift (b : ZMod m) (fun z => (shiftCoefficient f b z : Matrix (Fin d) (Fin d) k)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  induction b with
  | zero =>
    rw [pow_zero, Units.val_one, Nat.cast_zero]
    have e : (fun z : ZMod m => (shiftCoefficient f 0 z : Matrix (Fin d) (Fin d) k)) =
        fun _ => 1 := by
      funext z
      rw [shiftCoefficient, add_zero, mul_inv_cancel, Units.val_one]
    rw [e, blockShift_zero_one]
  | succ b ih =>
    rw [pow_succ', Units.val_mul, ih, perturbedShift, blockShiftUnit_val, blockShift_mul]
    congr 1
    · push_cast
      ring
    · funext z
      rw [← Units.val_mul]
      congr 1
      have hval : (z + (b : ZMod m)).val = (z.val + b) % m := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      simp only [shiftCoefficient]
      rw [hval, ← powerExtension_step f hm, ← add_assoc]
      group

theorem rank_powerExtension_sub_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {h : ℕ}
    (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    {b t : ℕ} (hb : b ≤ m) (ht : t < m) :
    ((powerExtension f m (t + b) : Matrix (Fin d) (Fin d) k) -
      f b * powerExtension f m t).rank ≤ 2 * h := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [powerExtension_of_lt f ht]
  by_cases htb : t + b ≤ m
  · rw [powerExtension_of_le f hf0 hm htb, add_comm t b]
    exact (hdef b t (by omega)).trans (by omega)
  · set c := t + b - m with hc
    have hc' : t + b = c + m := by omega
    have hcm : c < m := by omega
    rw [hc', powerExtension_add_self f hm, powerExtension_of_lt f hcm, Units.val_mul]
    have e : (f c : Matrix (Fin d) (Fin d) k) * f m - f b * f t =
        (f c : Matrix (Fin d) (Fin d) k) * (f m - f (m - t) * f t) +
          ((f c : Matrix (Fin d) (Fin d) k) * f (m - t) - f b) * f t := by
      noncomm_ring
    rw [e]
    refine (rank_add_le _ _).trans ?_
    rw [rank_units_mul (f c), rank_mul_units _ (f t), two_mul]
    refine add_le_add ?_ ?_
    · have h1 := hdef (m - t) t (by omega)
      rwa [Nat.sub_add_cancel ht.le] at h1
    · have h2 := hdef c (m - t) (by omega)
      rw [show c + (m - t) = b by omega] at h2
      rwa [rank_sub_comm]

theorem rank_shiftCoefficient_sub_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {h : ℕ}
    (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    {b : ℕ} (hb : b ≤ m) (z : ZMod m) :
    ((shiftCoefficient f b z : Matrix (Fin d) (Fin d) k) - f b).rank ≤ 2 * h := by
  have e : (shiftCoefficient f b z : Matrix (Fin d) (Fin d) k) - f b =
      ((powerExtension f m (z.val + b) : Matrix (Fin d) (Fin d) k) -
        f b * powerExtension f m z.val) *
        ((powerExtension f m z.val)⁻¹ : GL (Fin d) k) := by
    rw [shiftCoefficient, Units.val_mul, Matrix.sub_mul,
      Matrix.mul_assoc ((f b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k),
      Units.mul_inv, Matrix.mul_one]
  rw [e, rank_mul_units]
  exact rank_powerExtension_sub_le f hf0 hdef hb (ZMod.val_lt z)

theorem rank_perturbedShift_pow_sub_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {h : ℕ}
    (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    {b : ℕ} (hb : b ≤ m) :
    ((((perturbedShift f : GL (Fin d × ZMod m) k) ^ b : GL (Fin d × ZMod m) k) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) -
        blockShift (b : ZMod m) (fun _ => (f b : Matrix (Fin d) (Fin d) k))).rank ≤
      2 * (m * h) := by
  rw [perturbedShift_pow_val, blockShift_sub]
  refine (rank_blockShift_le_mul _ _ _ fun z =>
    rank_shiftCoefficient_sub_le f hf0 hdef hb z).trans ?_
  exact le_of_eq (by ring)

theorem rank_perturbedShift_sub_cyclicShift_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1) {h : ℕ}
    (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    (h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) :
    (((perturbedShift f : GL (Fin d × ZMod m) k) : Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) -
      (cyclicShift : GL (Fin d × ZMod m) k)).rank ≤ 2 * (m * h) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [perturbedShift, blockShiftUnit_val, cyclicShift_val, blockShift_sub]
  refine (rank_blockShift_le_mul _ _ (2 * h) fun z => ?_).trans (le_of_eq (by ring))
  show ((shiftCoefficient f 1 z : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 2 * h
  have ht := ZMod.val_lt z
  have e : (shiftCoefficient f 1 z : Matrix (Fin d) (Fin d) k) - 1 =
      (((f (1 + z.val) : Matrix (Fin d) (Fin d) k) - f 1 * f z.val) +
        ((f 1 : Matrix (Fin d) (Fin d) k) - 1) * f z.val) *
        ((powerExtension f m z.val)⁻¹ : GL (Fin d) k) := by
    rw [shiftCoefficient, powerExtension_of_le f hf0 hm (show z.val + 1 ≤ m by omega),
      powerExtension_of_lt f ht, add_comm z.val 1, Units.val_mul]
    have hu : (f z.val : Matrix (Fin d) (Fin d) k) * ((f z.val)⁻¹ : GL (Fin d) k) = 1 :=
      Units.mul_inv _
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_one]
    abel
  rw [e, rank_mul_units, two_mul]
  refine (rank_add_le _ _).trans (add_le_add (hdef 1 z.val (by omega)) ?_)
  exact (Matrix.rank_mul_le_left _ _).trans h1

theorem cyclicShift_pow_mul_comm (a b : ℕ) (X : Matrix (Fin d) (Fin d) k) :
    (((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) * blockShift (b : ZMod m) (fun _ => X) =
      blockShift (b : ZMod m) (fun _ => X) *
        (((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
          Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) := by
  rw [cyclicShift_pow_val]
  exact blockShift_mul_comm_const _ _ _ _ (by rw [Matrix.one_mul, Matrix.mul_one])

theorem rank_commutator_cyclicShift_perturbedShift_le (f : ℕ → GL (Fin d) k) (hf0 : f 0 = 1)
    {h : ℕ} (hdef : ∀ a b, a + b ≤ m →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h)
    (a : ℕ) {b : ℕ} (hb : b ≤ m) :
    ((((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
      Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) *
        (((perturbedShift f : GL (Fin d × ZMod m) k) ^ b : GL (Fin d × ZMod m) k) :
          Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) -
      (((perturbedShift f : GL (Fin d × ZMod m) k) ^ b : GL (Fin d × ZMod m) k) :
          Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) *
        (((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
          Matrix (Fin d × ZMod m) (Fin d × ZMod m) k)).rank ≤ 4 * (m * h) := by
  set P := (((cyclicShift : GL (Fin d × ZMod m) k) ^ a : GL (Fin d × ZMod m) k) :
    Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) with hP
  set Q := (((perturbedShift f : GL (Fin d × ZMod m) k) ^ b : GL (Fin d × ZMod m) k) :
    Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) with hQ
  set C := blockShift (b : ZMod m) (fun _ => (f b : Matrix (Fin d) (Fin d) k)) with hC
  have hPC : P * C = C * P := cyclicShift_pow_mul_comm a b _
  have e : P * Q - Q * P = P * (Q - C) - (Q - C) * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPC]
    abel
  have hQC := rank_perturbedShift_pow_sub_le f hf0 hdef hb
  rw [e]
  refine (rank_sub_le _ _).trans ?_
  have h1 := (Matrix.rank_mul_le_right P (Q - C)).trans hQC
  have h2 := (Matrix.rank_mul_le_left (Q - C) P).trans hQC
  omega

theorem mul_rank_le_rank_blockShift_const (b : ZMod m) (X : Matrix (Fin d) (Fin d) k) :
    m * X.rank ≤ (blockShift b (fun _ => X)).rank := by
  have e : blockShift b (fun _ => X) =
      (blockShiftUnit b (fun _ => (1 : GL (Fin d) k)) :
        Matrix (Fin d × ZMod m) (Fin d × ZMod m) k) * blockShift 0 (fun _ => X) := by
    rw [blockShiftUnit_val, blockShift_mul]
    simp only [add_zero, Units.val_one, Matrix.one_mul]
  rw [e, rank_units_mul]
  exact mul_rank_le_rank_blockShift X

end B0163
