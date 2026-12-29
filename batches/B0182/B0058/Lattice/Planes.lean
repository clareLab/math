module

public import B0058.Lattice.Interpolation
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

def initHom : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
  AddMonoidHom.mk' Fin.init (fun _ _ => rfl)

theorem initHom_apply (y : Fin (n + 1) → ℤ) : initHom y = Fin.init y :=
  rfl

theorem mul_mul_choose_sub_two (t : ℤ) (m : ℕ) :
    t * ((t - 1) * Ring.choose (t - 2) m) =
      ((2 * (m + 2).choose 2 : ℕ) : ℤ) * Ring.choose t (m + 2) := by
  have h1 : (2 : ℤ) * Ring.choose t 2 = t * (t - 1) := by
    have := Ring.choose_smul_choose t (n := 2) (k := 1) (by norm_num)
    simpa [Ring.choose_one_right, nsmul_eq_mul] using this
  have h2 : (((m + 2).choose 2 : ℕ) : ℤ) * Ring.choose t (m + 2) =
      Ring.choose t 2 * Ring.choose (t - 2) m := by
    have := Ring.choose_smul_choose t (n := m + 2) (k := 2) (by omega)
    simpa [nsmul_eq_mul] using this
  push_cast
  linear_combination (-Ring.choose (t - 2) m) * h1 - 2 * h2

theorem exists_mul_smul_eq {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {c : ℕ}
    (hc : ¬ p ∣ c) : ∃ w : ℤ, ∀ z : A, (w * c) • z = z := by
  have hcop : Nat.Coprime p c := (Nat.Prime.coprime_iff_not_dvd hp).2 hc
  refine ⟨Nat.gcdB p c, fun z => ?_⟩
  have h := Nat.gcd_eq_gcd_ab p c
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  have h' : (Nat.gcdB p c * c : ℤ) = 1 - p * Nat.gcdA p c := by
    push_cast at h
    linarith
  rw [h', sub_smul, one_smul, mul_comm, mul_smul, natCast_zsmul, hA, smul_zero, sub_zero]

theorem not_dvd_two_mul_choose {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m + 2 < p) :
    ¬ p ∣ 2 * (m + 2).choose 2 := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h2 | h2
  · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  · have h3 := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ m + 2 by omega)
    have h4 : p ∣ (m + 2).factorial :=
      h3 ▸ (h2.mul_right (Nat.factorial 2)).mul_right (Nat.factorial (m + 2 - 2))
    exact absurd ((Nat.Prime.dvd_factorial hp).1 h4) (by omega)

theorem add_prime_smul_unitVector_apply_smul {p : ℕ} (hA : ∀ z : A, p • z = 0)
    (y : Fin n → ℤ) (j k : Fin n) (z : A) : (y + (p : ℤ) • unitVector j) k • z = y k • z := by
  by_cases hk : k = j
  · rw [hk, Pi.add_apply, Pi.smul_apply, unitVector_apply_self, smul_eq_mul, mul_one,
      smul_add_prime_smul hA]
  · rw [Pi.add_apply, Pi.smul_apply, unitVector_apply_of_ne hk, smul_zero, add_zero]

theorem choose_add_prime_smul_unitVector_apply_smul {p : ℕ} (hp : p.Prime)
    (hA : ∀ z : A, p • z = 0) (y : Fin n → ℤ) (j k : Fin n) (c : ℤ) {m : ℕ} (hm : m < p)
    (z : A) :
    Ring.choose ((y + (p : ℤ) • unitVector j) k - c) m • z = Ring.choose (y k - c) m • z := by
  by_cases hk : k = j
  · rw [hk, Pi.add_apply, Pi.smul_apply, unitVector_apply_self, smul_eq_mul, mul_one,
      show y j + p - c = (y j - c) + p by ring]
    exact choose_add_prime_smul hp (by rw [natCast_zsmul]; exact hA z) _ hm
  · rw [Pi.add_apply, Pi.smul_apply, unitVector_apply_of_ne hk, smul_zero, add_zero]

theorem IsPolynomialLT.comp_add_const {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (c : Fin n → ℤ) : IsPolynomialLT r (fun x => F (x + c)) := by
  simpa using hF.comp_affine (AddMonoidHom.id _) c

theorem IsPolynomialLT.comp_init {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F) :
    IsPolynomialLT r (fun y : Fin (n + 1) → ℤ => F (Fin.init y)) := by
  simpa [initHom_apply] using hF.comp_affine initHom 0

theorem IsPeriodic.comp_add_const {p : ℕ} {α : Type*} {f : (Fin n → ℤ) → α}
    (hf : IsPeriodic p f) (c : Fin n → ℤ) : IsPeriodic p (fun x => f (x + c)) := by
  simpa using hf.comp_affine (AddMonoidHom.id _) c

theorem IsPeriodic.comp_init {p : ℕ} {α : Type*} {f : (Fin n → ℤ) → α} (hf : IsPeriodic p f) :
    IsPeriodic p (fun y : Fin (n + 1) → ℤ => f (Fin.init y)) := by
  simpa [initHom_apply] using hf.comp_affine initHom 0

theorem IsPeriodic.fwdDiff_iterate {p : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPeriodic p F)
    (u : Fin n → ℤ) (j : ℕ) : IsPeriodic p ((fwdDiff u)^[j] F) := by
  intro x i
  have h : (fun y => F (y + (p : ℤ) • unitVector i)) = F := funext fun y => hF y i
  rw [← fwdDiff_iter_comp_add, h]

theorem isPolynomialLT_choose_sub (i : Fin n) (c : ℤ) (m : ℕ) :
    IsPolynomialLT (m + 1) (fun x : Fin n → ℤ => Ring.choose (x i - c) m) := by
  have h : (fun x : Fin n → ℤ => Ring.choose (x i - c) m) =
      fun x => Ring.choose ((x + -(c • unitVector i)) i) m := by
    funext x
    congr 1
    simp [unitVector, sub_eq_add_neg]
  rw [h]
  exact (isPolynomialLT_choose i m).comp_add_const _

theorem update_sub_one_eq (x : Fin n → ℤ) (i : Fin n) (t : ℤ) :
    Function.update x i t + -unitVector i = Function.update x i (t - 1) := by
  rw [show Function.update x i t = Function.update x i (t - 1) + unitVector i by
    rw [update_add_unitVector, sub_add_cancel], add_neg_cancel_right]

theorem exists_eq_on_planes {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {r : ℕ}
    (i : Fin n) {P Q S : (Fin n → ℤ) → A} (hP : IsPolynomialLT r P) (hQ : IsPolynomialLT r Q)
    (hS : IsPolynomialLT r S) (hPp : IsPeriodic p P) (hQp : IsPeriodic p Q)
    (hSp : IsPeriodic p S) (h1 : ∀ x, P (Function.update x i 0) = Q (Function.update x i 0))
    (h2 : ∀ x, S (Function.update x i 1) = P (Function.update x i 1))
    (h3 : ∀ x, S (Function.update x i 0) = Q (Function.update x i (-1))) :
    ∃ E : (Fin (n + 1) → ℤ) → A, IsPolynomialLT r E ∧ IsPeriodic p E ∧
      (∀ x, E (Fin.snoc x 0) = P x) ∧
      (∀ x, E (Fin.snoc (Function.update x i 0) (x i)) = Q x) ∧
      ∀ x, E (Fin.snoc x (x i - 1)) = S x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hx1 : ∀ x : Fin n → ℤ, Function.update x i (x i - 1) = x + -unitVector i := by
    intro x
    rw [← update_sub_one_eq, Function.update_eq_self]
  obtain ⟨D, hD⟩ : ∃ D : (Fin n → ℤ) → A, ∀ x, D x =
      S x - (P x + Q (x + -unitVector i) - P (Function.update x i 0)) := ⟨_, fun _ => rfl⟩
  have hDf : D = fun x => S x - (P x + Q (x + -unitVector i) - P (Function.update x i 0)) :=
    funext hD
  have hDpol : IsPolynomialLT r D := by
    rw [hDf]
    exact hS.sub ((hP.add (hQ.comp_add_const _)).sub (hP.comp_update i 0))
  have hDp : IsPeriodic (q + 2) D := by
    intro x j
    have eQ : Q (x + ((q + 2 : ℕ) : ℤ) • unitVector j + -unitVector i) = Q (x + -unitVector i) :=
      (hQp.comp_add_const _) x j
    have eP : P (Function.update (x + ((q + 2 : ℕ) : ℤ) • unitVector j) i 0) =
        P (Function.update x i 0) := (hPp.comp_update i 0) x j
    rw [hD, hD, hSp, hPp, eQ, eP]
  have hD0 : ∀ x, D (Function.update x i 0) = 0 := by
    intro x
    rw [hD, update_sub_one_eq, Function.update_idem, zero_sub, h3]
    abel
  have hD1 : ∀ x, D (Function.update x i 1) = 0 := by
    intro x
    rw [hD, update_sub_one_eq, Function.update_idem, sub_self, h2, h1]
    abel
  have hzero : (fwdDiff (unitVector i))^[q + 2] D = 0 := by
    rw [← fwdDiff_prime_smul hp hA]
    funext y
    show D (y + ((q + 2 : ℕ) : ℤ) • unitVector i) - D y = 0
    rw [hDp y i, sub_self]
  have hDsum : ∀ x, D x = ∑ m ∈ range q, Ring.choose (x i) (m + 2) •
      (fwdDiff (unitVector i))^[m + 2] D (Function.update x i 0) := by
    intro x
    have hf0 : (fwdDiff (unitVector i))^[0] D (Function.update x i 0) = 0 := hD0 x
    have hf1 : (fwdDiff (unitVector i))^[0 + 1] D (Function.update x i 0) = 0 := by
      show D (Function.update x i 0 + unitVector i) - D (Function.update x i 0) = 0
      rw [update_add_unitVector, zero_add, hD1, hD0, sub_self]
    have := eq_sum_choose_coord i hzero x
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hf0, hf1, smul_zero, smul_zero, add_zero,
      add_zero] at this
    exact this
  have hDm : ∀ m, IsPolynomialLT (r - m)
      (fun y : Fin (n + 1) → ℤ =>
        (fwdDiff (unitVector i))^[m] D (Function.update (Fin.init y) i 0)) :=
    fun m => ((hDpol.fwdDiff_iterate (unitVector i) m).comp_update i 0).comp_init
  have hDmp : ∀ m, IsPeriodic (q + 2)
      (fun y : Fin (n + 1) → ℤ =>
        (fwdDiff (unitVector i))^[m] D (Function.update (Fin.init y) i 0)) :=
    fun m => ((hDp.fwdDiff_iterate (unitVector i) m).comp_update i 0).comp_init
  have hw : ∀ m, m < q → ∃ w : ℤ, ∀ z : A, (w * ((2 * (m + 2).choose 2 : ℕ) : ℤ)) • z = z :=
    fun m hm => exists_mul_smul_eq hp hA (not_dvd_two_mul_choose hp (by omega))
  choose! w hw using hw
  let M : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) := AddMonoidHom.mk'
    (fun y => Function.update (Fin.init y) i (y (Fin.last n))) (fun y y' => by
      funext l
      by_cases hl : l = i
      · subst hl
        simp
      · simp [Function.update_of_ne hl, Fin.init])
  have hM : ∀ y, M y = Function.update (Fin.init y) i (y (Fin.last n)) := fun _ => rfl
  refine ⟨fun y => P (Fin.init y) + Q (M y) - P (Function.update (Fin.init y) i 0) +
    ∑ m ∈ range q, w m • (y (Fin.castSucc i) • (y (Fin.last n) •
      (Ring.choose (y (Fin.castSucc i) - 2) m •
        (fwdDiff (unitVector i))^[m + 2] D (Function.update (Fin.init y) i 0)))),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hP.comp_init.add ?_).sub (hP.comp_update i 0).comp_init).add
      (IsPolynomialLT.sum _ fun m _ => ?_)
    · simpa using hQ.comp_affine M 0
    · have t1 := IsPolynomialLT.smul_of_le (c := r - 2) (isPolynomialLT_choose_sub
        (Fin.castSucc i) 2 m) (hDm (m + 2)) (fun _ => by omega)
      have t2 := IsPolynomialLT.smul_of_le (c := r - 1) (IsPolynomialLT.coord (Fin.last n)) t1
        (fun _ => by omega)
      have t3 := IsPolynomialLT.smul_of_le (c := r) (IsPolynomialLT.coord (Fin.castSucc i)) t2
        (fun _ => by omega)
      exact t3.zsmul (w m)
  · intro y j
    simp only
    have e1 : ∀ x w : Fin n → ℤ, P (Function.update (x + ((q + 2 : ℕ) : ℤ) • w) i 0) =
        P (Function.update x i 0) := fun x w => (hPp.comp_update i 0).add_smul x w
    have hinit : Fin.init (y + ((q + 2 : ℕ) : ℤ) • unitVector j) =
        Fin.init y + ((q + 2 : ℕ) : ℤ) • Fin.init (unitVector j) := by
      rw [← initHom_apply, ← initHom_apply, ← initHom_apply, map_add, map_zsmul]
    have hMy : M (y + ((q + 2 : ℕ) : ℤ) • unitVector j) =
        M y + ((q + 2 : ℕ) : ℤ) • M (unitVector j) := by
      rw [map_add, map_zsmul]
    congr 1
    · rw [hinit, e1, hPp.add_smul, hMy, hQp.add_smul]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      have hG : (fwdDiff (unitVector i))^[m + 2] D
          (Function.update (Fin.init (y + ((q + 2 : ℕ) : ℤ) • unitVector j)) i 0) =
          (fwdDiff (unitVector i))^[m + 2] D (Function.update (Fin.init y) i 0) :=
        (hDmp (m + 2)) y j
      rw [hG, choose_add_prime_smul_unitVector_apply_smul hp hA y j _ 2 (by omega),
        add_prime_smul_unitVector_apply_smul hA, add_prime_smul_unitVector_apply_smul hA]
  · intro x
    simp only [Fin.init_snoc, Fin.snoc_last, hM, zero_smul, smul_zero, Finset.sum_const_zero,
      add_zero]
    rw [← h1]
    abel
  · intro x
    simp only [Fin.init_snoc, Fin.snoc_castSucc, hM, Fin.snoc_last, Function.update_self,
      zero_smul, smul_zero, Finset.sum_const_zero, add_zero, Function.update_idem,
      Function.update_eq_self]
    abel
  · intro x
    simp only [Fin.init_snoc, Fin.snoc_castSucc, hM, Fin.snoc_last]
    have hsum : ∑ m ∈ range q, w m • (x i • ((x i - 1) • (Ring.choose (x i - 2) m •
        (fwdDiff (unitVector i))^[m + 2] D (Function.update x i 0)))) = D x := by
      rw [hDsum x]
      refine Finset.sum_congr rfl fun m hm => ?_
      have key : w m * x i * (x i - 1) * Ring.choose (x i - 2) m =
          Ring.choose (x i) (m + 2) * (w m * ((2 * (m + 2).choose 2 : ℕ) : ℤ)) := by
        rw [mul_assoc, mul_assoc, mul_mul_choose_sub_two]
        ring
      rw [smul_smul, smul_smul, smul_smul, key, mul_smul, hw m (Finset.mem_range.1 hm)]
    rw [hsum, hD, hx1]
    abel

end B0058
