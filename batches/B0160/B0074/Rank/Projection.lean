module

public import B0074.Shift
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0074

variable {m : ℕ} [NeZero m]

theorem sum_zmod_val {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ j : ZMod m, g j.val = ∑ t ∈ Finset.range m, g t :=
  Finset.sum_nbij (fun j => j.val) (fun j _ => Finset.mem_range.2 (ZMod.val_lt j))
    (fun a _ b _ h => ZMod.val_injective m h)
    (fun t ht => ⟨(t : ZMod m), by simp, ZMod.val_cast_of_lt (by simpa using ht)⟩)
    (fun _ _ => rfl)

variable {K : Type*} [Field K] {ζ : K}

theorem sum_pow_val_mul (hζ : IsPrimitiveRoot ζ m) (a : ZMod m) :
    ∑ i : ZMod m, ζ ^ (i * a).val = if a = 0 then (m : K) else 0 := by
  simp_rw [pow_val_mul hζ.pow_eq_one]
  rw [sum_zmod_val (fun t => (ζ ^ a.val) ^ t)]
  split_ifs with ha
  · simp [ha]
  · have h1 : ζ ^ a.val ≠ 1 := by
      rw [Ne, hζ.pow_eq_one_iff_dvd]
      intro h
      exact ha ((ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a)))
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

variable {A : Type*} [Ring A] [Algebra K A]

def eigenprojection (ζ : K) (X : A) (j : ZMod m) : A :=
  (m : K)⁻¹ • ∑ i : ZMod m, ζ ^ (-(i * j)).val • X ^ i.val

variable {X : A}

theorem pow_mul_eigenprojection (hζ : IsPrimitiveRoot ζ m) (hX : X ^ m = 1) (t j : ZMod m) :
    X ^ t.val * eigenprojection ζ X j = ζ ^ (t * j).val • eigenprojection ζ X j := by
  have hz := hζ.pow_eq_one
  unfold eigenprojection
  rw [mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  simp_rw [mul_smul_comm, ← pow_val_add hX, smul_smul]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun i => ?_
  simp only [Equiv.coe_addLeft]
  congr 1
  rw [← pow_val_add hz]
  congr 2
  ring

theorem sum_eigenprojection (hζ : IsPrimitiveRoot ζ m) :
    ∑ j : ZMod m, eigenprojection ζ X j = 1 := by
  have hm : (m : K) ≠ 0 := (hζ.neZero').out
  unfold eigenprojection
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ i : ZMod m, ∑ j : ZMod m, ζ ^ (-(i * j)).val = if i = 0 then (m : K) else 0 := by
    intro i
    have h2 := sum_pow_val_mul hζ (-i)
    simp only [neg_eq_zero] at h2
    rw [← h2]
    congr 1
    funext j
    congr 2
    ring
  simp_rw [h, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod m), ite_eq_left (Finset.mem_univ _), ZMod.val_zero,
    pow_zero, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem eigenprojection_mul (hζ : IsPrimitiveRoot ζ m) (hX : X ^ m = 1) (j j' : ZMod m) :
    eigenprojection ζ X j * eigenprojection ζ X j' =
      if j = j' then eigenprojection ζ X j else 0 := by
  have hz := hζ.pow_eq_one
  have hm : (m : K) ≠ 0 := (hζ.neZero').out
  conv_lhs => rw [eigenprojection]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_eigenprojection hζ hX, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have h : ∑ i : ZMod m, ζ ^ (-(i * j)).val * ζ ^ (i * j').val =
      if j' - j = 0 then (m : K) else 0 := by
    rw [← sum_pow_val_mul hζ]
    congr 1
    funext i
    rw [← pow_val_add hz]
    congr 2
    ring
  rw [h]
  by_cases hjj : j = j'
  · subst hjj
    rw [ite_eq_left (sub_self j), ite_eq_left rfl, inv_mul_cancel₀ hm, one_smul]
  · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm hjj)), ite_eq_right hjj, mul_zero, zero_smul]

theorem pow_eq_sum_eigenprojection (hζ : IsPrimitiveRoot ζ m) (hX : X ^ m = 1) (t : ZMod m) :
    X ^ t.val = ∑ j, ζ ^ (t * j).val • eigenprojection ζ X j := by
  rw [← mul_one (X ^ t.val), ← sum_eigenprojection hζ (X := X), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pow_mul_eigenprojection hζ hX t j

theorem commute_eigenprojection {Y : A} (hXY : Commute X Y) (j j' : ZMod m) :
    Commute (eigenprojection ζ X j) (eigenprojection ζ Y j') := by
  unfold eigenprojection
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun i' _ => ?_
  exact ((hXY.pow_pow _ _).smul_left _).smul_right _

theorem eigenprojection_mul_eq (hζ : IsPrimitiveRoot ζ m) {Y : A} (hXY : Commute X Y)
    (hX : X ^ m = 1) (hY : Y ^ m = 1) (s : ZMod m) :
    eigenprojection ζ (X * Y) s = ∑ p : ZMod m × ZMod m,
      if p.1 + p.2 = s then eigenprojection ζ X p.1 * eigenprojection ζ Y p.2 else 0 := by
  have hz := hζ.pow_eq_one
  have hm : (m : K) ≠ 0 := (hζ.neZero').out
  have h1 : ∀ i : ZMod m, (X * Y) ^ i.val = ∑ p : ZMod m × ZMod m,
      (ζ ^ (i * p.1).val * ζ ^ (i * p.2).val) •
        (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) := by
    intro i
    rw [hXY.mul_pow, pow_eq_sum_eigenprojection hζ hX i, pow_eq_sum_eigenprojection hζ hY i,
      Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [smul_mul_smul_comm]
  conv_lhs => rw [eigenprojection]
  simp_rw [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have h : ∑ i : ZMod m, ζ ^ (-(i * s)).val * (ζ ^ (i * p.1).val * ζ ^ (i * p.2).val) =
      if p.1 + p.2 - s = 0 then (m : K) else 0 := by
    rw [← sum_pow_val_mul hζ]
    congr 1
    funext i
    rw [← pow_val_add hz, ← pow_val_add hz]
    congr 2
    ring
  rw [h]
  by_cases hp : p.1 + p.2 = s
  · rw [ite_eq_left (sub_eq_zero.2 hp), ite_eq_left hp, inv_mul_cancel₀ hm, one_smul]
  · rw [ite_eq_right (fun h => hp (sub_eq_zero.1 h)), ite_eq_right hp, mul_zero, zero_smul]

theorem eigenprojection_smul_one (hζ : IsPrimitiveRoot ζ m) (c j : ZMod m) :
    eigenprojection ζ (ζ ^ c.val • (1 : A)) j = if j = c then 1 else 0 := by
  have hz := hζ.pow_eq_one
  have hm : (m : K) ≠ 0 := (hζ.neZero').out
  unfold eigenprojection
  simp_rw [smul_pow, one_pow, ← pow_val_mul hz, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have h : ∑ i : ZMod m, ζ ^ (-(i * j)).val * ζ ^ (i * c).val =
      if c - j = 0 then (m : K) else 0 := by
    rw [← sum_pow_val_mul hζ]
    congr 1
    funext i
    rw [← pow_val_add hz]
    congr 2
    ring
  rw [h]
  by_cases hjc : j = c
  · rw [ite_eq_left (sub_eq_zero.2 hjc.symm), ite_eq_left hjc, inv_mul_cancel₀ hm, one_smul]
  · rw [ite_eq_right (fun h => hjc (sub_eq_zero.1 h).symm), ite_eq_right hjc, mul_zero, zero_smul]

end B0074
