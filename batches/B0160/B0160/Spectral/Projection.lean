module

public import B0074.Rank.Projection

@[expose] public section

namespace B0160

def IsPrincipalRootOfUnity {K : Type*} [CommRing K] (ζ : K) (m : ℕ) : Prop :=
  ζ ^ m = 1 ∧ ∀ k, 0 < k → k < m → ∑ j ∈ Finset.range m, (ζ ^ k) ^ j = 0

variable {m : ℕ} [NeZero m] {K : Type*} [CommRing K] {ζ w : K}

theorem IsPrincipalRootOfUnity.sum_pow_val_mul (hζ : IsPrincipalRootOfUnity ζ m) (a : ZMod m) :
    ∑ i : ZMod m, ζ ^ (i * a).val = if a = 0 then (m : K) else 0 := by
  simp_rw [B0074.pow_val_mul hζ.1]
  rw [B0074.sum_zmod_val (fun t => (ζ ^ a.val) ^ t)]
  split_ifs with ha
  · simp [ha]
  · exact hζ.2 a.val (ZMod.val_pos.2 ha) (ZMod.val_lt a)

variable {A : Type*} [Ring A] [Algebra K A]

def eigenprojection (w ζ : K) (X : A) (j : ZMod m) : A :=
  w • ∑ i : ZMod m, ζ ^ (-(i * j)).val • X ^ i.val

variable {X : A}

theorem pow_mul_eigenprojection (hζ : ζ ^ m = 1) (hX : X ^ m = 1) (t j : ZMod m) :
    X ^ t.val * eigenprojection w ζ X j = ζ ^ (t * j).val • eigenprojection w ζ X j := by
  unfold eigenprojection
  rw [mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  simp_rw [mul_smul_comm, ← B0074.pow_val_add hX, smul_smul]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun i => ?_
  simp only [Equiv.coe_addLeft]
  congr 1
  rw [← B0074.pow_val_add hζ]
  congr 2
  ring

theorem sum_eigenprojection (hζ : IsPrincipalRootOfUnity ζ m) (hw : w * m = 1) :
    ∑ j : ZMod m, eigenprojection w ζ X j = 1 := by
  unfold eigenprojection
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ i : ZMod m, ∑ j : ZMod m, ζ ^ (-(i * j)).val = if i = 0 then (m : K) else 0 := by
    intro i
    have h2 := hζ.sum_pow_val_mul (-i)
    simp only [neg_eq_zero] at h2
    rw [← h2]
    congr 1
    funext j
    congr 2
    ring
  simp_rw [h, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod m), ite_eq_left (Finset.mem_univ _), ZMod.val_zero,
    pow_zero, smul_smul, hw, one_smul]

theorem eigenprojection_mul (hζ : IsPrincipalRootOfUnity ζ m) (hw : w * m = 1)
    (hX : X ^ m = 1) (j j' : ZMod m) :
    eigenprojection w ζ X j * eigenprojection w ζ X j' =
      if j = j' then eigenprojection w ζ X j else 0 := by
  conv_lhs => rw [eigenprojection]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_eigenprojection hζ.1 hX, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have h : ∑ i : ZMod m, ζ ^ (-(i * j)).val * ζ ^ (i * j').val =
      if j' - j = 0 then (m : K) else 0 := by
    rw [← hζ.sum_pow_val_mul]
    congr 1
    funext i
    rw [← B0074.pow_val_add hζ.1]
    congr 2
    ring
  rw [h]
  by_cases hjj : j = j'
  · subst hjj
    rw [ite_eq_left (sub_self j), ite_eq_left rfl, hw, one_smul]
  · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm hjj)), ite_eq_right hjj, mul_zero, zero_smul]

theorem pow_eq_sum_eigenprojection (hζ : IsPrincipalRootOfUnity ζ m) (hw : w * m = 1)
    (hX : X ^ m = 1) (t : ZMod m) :
    X ^ t.val = ∑ j, ζ ^ (t * j).val • eigenprojection w ζ X j := by
  rw [← mul_one (X ^ t.val), ← sum_eigenprojection hζ hw (X := X), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pow_mul_eigenprojection hζ.1 hX t j

theorem commute_eigenprojection {Y : A} (hXY : Commute X Y) (j j' : ZMod m) :
    Commute (eigenprojection w ζ X j) (eigenprojection w ζ Y j') := by
  unfold eigenprojection
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun i' _ => ?_
  exact ((hXY.pow_pow _ _).smul_left _).smul_right _

theorem eigenprojection_mul_eq (hζ : IsPrincipalRootOfUnity ζ m) (hw : w * m = 1) {Y : A}
    (hXY : Commute X Y) (hX : X ^ m = 1) (hY : Y ^ m = 1) (s : ZMod m) :
    eigenprojection w ζ (X * Y) s = ∑ p : ZMod m × ZMod m,
      if p.1 + p.2 = s then eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2 else 0 := by
  have h1 : ∀ i : ZMod m, (X * Y) ^ i.val = ∑ p : ZMod m × ZMod m,
      (ζ ^ (i * p.1).val * ζ ^ (i * p.2).val) •
        (eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2) := by
    intro i
    rw [hXY.mul_pow, pow_eq_sum_eigenprojection hζ hw hX i, pow_eq_sum_eigenprojection hζ hw hY i,
      Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [smul_mul_smul_comm]
  conv_lhs => rw [eigenprojection]
  simp_rw [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have h : ∑ i : ZMod m, ζ ^ (-(i * s)).val * (ζ ^ (i * p.1).val * ζ ^ (i * p.2).val) =
      if p.1 + p.2 - s = 0 then (m : K) else 0 := by
    rw [← hζ.sum_pow_val_mul]
    congr 1
    funext i
    rw [← B0074.pow_val_add hζ.1, ← B0074.pow_val_add hζ.1]
    congr 2
    ring
  rw [h]
  by_cases hp : p.1 + p.2 = s
  · rw [ite_eq_left (sub_eq_zero.2 hp), ite_eq_left hp, hw, one_smul]
  · rw [ite_eq_right (fun h => hp (sub_eq_zero.1 h)), ite_eq_right hp, mul_zero, zero_smul]

theorem eigenprojection_smul_one (hζ : IsPrincipalRootOfUnity ζ m) (hw : w * m = 1)
    (c j : ZMod m) :
    eigenprojection w ζ (ζ ^ c.val • (1 : A)) j = if j = c then 1 else 0 := by
  unfold eigenprojection
  simp_rw [smul_pow, one_pow, ← B0074.pow_val_mul hζ.1, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have h : ∑ i : ZMod m, ζ ^ (-(i * j)).val * ζ ^ (i * c).val =
      if c - j = 0 then (m : K) else 0 := by
    rw [← hζ.sum_pow_val_mul]
    congr 1
    funext i
    rw [← B0074.pow_val_add hζ.1]
    congr 2
    ring
  rw [h]
  by_cases hjc : j = c
  · rw [ite_eq_left (sub_eq_zero.2 hjc.symm), ite_eq_left hjc, hw, one_smul]
  · rw [ite_eq_right (fun h => hjc (sub_eq_zero.1 h).symm), ite_eq_right hjc, mul_zero, zero_smul]

end B0160
