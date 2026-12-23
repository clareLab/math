module

public import B0058.Lattice.Polynomial

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

theorem fwdDiff_add_fun (a : Fin n → ℤ) (F G : (Fin n → ℤ) → A) :
    fwdDiff a (fun x => F x + G x) = fun x => fwdDiff a F x + fwdDiff a G x := by
  funext x
  simp only [fwdDiff]
  abel

theorem fwdDiff_sub_fun (a : Fin n → ℤ) (F G : (Fin n → ℤ) → A) :
    fwdDiff a (fun x => F x - G x) = fun x => fwdDiff a F x - fwdDiff a G x := by
  funext x
  simp only [fwdDiff]
  abel

theorem fwdDiff_comm (a b : Fin n → ℤ) (F : (Fin n → ℤ) → A) :
    fwdDiff a (fwdDiff b F) = fwdDiff b (fwdDiff a F) := by
  funext x
  simp only [fwdDiff]
  rw [add_right_comm x a b]
  abel

theorem fwdDiff_prime_smul {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) (u : Fin n → ℤ)
    (F : (Fin n → ℤ) → A) : fwdDiff ((p : ℤ) • u) F = (fwdDiff u)^[p] F := by
  funext x
  show F (x + (p : ℤ) • u) - F x = _
  rw [natCast_zsmul, shift_eq_sum_fwdDiff_iter u F p x, Finset.sum_range_succ, Nat.choose_self,
    one_smul]
  have h2 : ∑ j ∈ range p, p.choose j • (fwdDiff u)^[j] F x = F x := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      obtain ⟨c, hc⟩ := hp.dvd_choose_self hj0 (Finset.mem_range.1 hj)
      rw [hc, mul_comm, ← smul_smul, hA, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hp.pos) h
  rw [h2]
  abel

theorem IsPolynomialLT.eq_zero {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT 0 F) (x : Fin n → ℤ) :
    F x = 0 := by
  have := isPolynomialLT_iff.1 hF Fin.elim0 x
  rwa [iteratedDiff_zero] at this

theorem IsPolynomialLT.fwdDiff_sub_one {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (a : Fin n → ℤ) : IsPolynomialLT (r - 1) (_root_.fwdDiff a F) := by
  rcases r with _ | r
  · exact (hF.mono (Nat.zero_le 1)).fwdDiff a
  · exact hF.fwdDiff a

theorem IsPolynomialLT.fwdDiff_iterate {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (a : Fin n → ℤ) : ∀ j, IsPolynomialLT (r - j) ((_root_.fwdDiff a)^[j] F)
  | 0 => hF
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := (IsPolynomialLT.fwdDiff_iterate hF a j).fwdDiff_sub_one a
    rwa [Nat.sub_sub] at this

theorem IsPolynomialLT.fwdDiff_prime_smul {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0)
    {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F) (u : Fin n → ℤ) :
    IsPolynomialLT (r - p) (_root_.fwdDiff ((p : ℤ) • u) F) := by
  rw [B0058.fwdDiff_prime_smul hp hA]
  exact hF.fwdDiff_iterate u p

theorem IsPolynomialLT.smul_of_le {a b c : ℕ} {f : (Fin n → ℤ) → ℤ} {G : (Fin n → ℤ) → A}
    (hf : IsPolynomialLT (a + 1) f) (hG : IsPolynomialLT b G) (h : b ≠ 0 → a + b ≤ c) :
    IsPolynomialLT c (fun x => f x • G x) := by
  by_cases hb : b = 0
  · subst hb
    have : (fun x => f x • G x) = fun _ => (0 : A) := by
      funext x
      rw [hG.eq_zero x, smul_zero]
    rw [this]
    exact IsPolynomialLT.zero c
  · exact (hf.smul hG).mono (by have := h hb; omega)

def coordinateProjection (i : Fin n) : (Fin n → ℤ) →+ (Fin n → ℤ) :=
  AddMonoidHom.mk' (fun x => Function.update x i 0) (fun x y => by
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [Function.update_of_ne hl])

theorem coordinateProjection_apply (i : Fin n) (x : Fin n → ℤ) :
    coordinateProjection i x = Function.update x i 0 :=
  rfl

theorem update_eq_add_smul_unitVector (x : Fin n → ℤ) (i : Fin n) (t : ℤ) :
    Function.update x i t = Function.update x i 0 + t • unitVector i := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [unitVector]
  · simp [unitVector, hl]

theorem update_add_unitVector (x : Fin n → ℤ) (i : Fin n) (t : ℤ) :
    Function.update x i t + unitVector i = Function.update x i (t + 1) := by
  rw [update_eq_add_smul_unitVector x i t, update_eq_add_smul_unitVector x i (t + 1), add_smul,
    one_smul, add_assoc]

theorem update_add_of_eq_zero (x w : Fin n → ℤ) (i : Fin n) (hw : w i = 0) (t : ℤ) :
    Function.update (x + w) i t = Function.update x i t + w := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [hw]
  · simp [Function.update_of_ne hl]

theorem update_add_smul_unitVector_self (x : Fin n → ℤ) (i : Fin n) (c t : ℤ) :
    Function.update (x + c • unitVector i) i t = Function.update x i t := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [unitVector, hl]

theorem add_smul_unitVector_apply_self (x : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    (x + c • unitVector i) i = x i + c := by
  simp [unitVector]

theorem IsPolynomialLT.comp_update {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (i : Fin n) (t : ℤ) : IsPolynomialLT r (fun x => F (Function.update x i t)) := by
  have h : (fun x => F (Function.update x i t)) =
      fun y => F (coordinateProjection i y + t • unitVector i) := by
    funext x
    rw [coordinateProjection_apply, ← update_eq_add_smul_unitVector]
  rw [h]
  exact hF.comp_affine _ _

theorem eq_sum_choose_of_fwdDiff_iterate_eq_zero (u : Fin n → ℤ) :
    ∀ (M : ℕ) (F : (Fin n → ℤ) → A), (fwdDiff u)^[M] F = 0 →
      ∀ (t : ℤ) (x : Fin n → ℤ),
        F (x + t • u) = ∑ j ∈ range M, Ring.choose t j • (fwdDiff u)^[j] F x
  | 0, F, hF, t, x => by
    simp only [Function.iterate_zero, id_eq] at hF
    simp [hF]
  | M + 1, F, hF, t, x => by
    rw [Function.iterate_succ_apply] at hF
    have ih := eq_sum_choose_of_fwdDiff_iterate_eq_zero u M (fwdDiff u F) hF
    have h1 : ∀ s : ℤ, F (x + (s + 1) • u) - F (x + s • u) =
        ∑ j ∈ range M, Ring.choose s j • (fwdDiff u)^[j] (fwdDiff u F) x := by
      intro s
      rw [← ih s x, add_smul, one_smul, ← add_assoc]
      rfl
    have h2 : ∀ s : ℤ, (∑ j ∈ range (M + 1), Ring.choose (s + 1) j • (fwdDiff u)^[j] F x) -
        ∑ j ∈ range (M + 1), Ring.choose s j • (fwdDiff u)^[j] F x =
          ∑ j ∈ range M, Ring.choose s j • (fwdDiff u)^[j] (fwdDiff u F) x := by
      intro s
      simp only [Finset.sum_range_succ', Ring.choose_zero_right, Ring.choose_succ_succ, add_smul,
        Finset.sum_add_distrib, Function.iterate_succ_apply]
      abel
    have e1 := eq_indefiniteSum (G := fun s : ℤ => F (x + s • u)) h1 t
    have e2 := eq_indefiniteSum
      (G := fun s : ℤ => ∑ j ∈ range (M + 1), Ring.choose s j • (fwdDiff u)^[j] F x) h2 t
    simp only [zero_smul, add_zero] at e1 e2
    rw [e1, e2]
    congr 1
    rw [Finset.sum_range_succ']
    simp [Ring.choose_zero_succ ℤ]

theorem eq_sum_choose_coord {M : ℕ} {F : (Fin n → ℤ) → A} (i : Fin n)
    (hF : (fwdDiff (unitVector i))^[M] F = 0) (x : Fin n → ℤ) :
    F x = ∑ j ∈ range M,
      Ring.choose (x i) j • (fwdDiff (unitVector i))^[j] F (Function.update x i 0) := by
  have := eq_sum_choose_of_fwdDiff_iterate_eq_zero (unitVector i) M F hF (x i)
    (Function.update x i 0)
  rwa [← update_eq_add_smul_unitVector, Function.update_eq_self] at this

theorem choose_add_prime_add_smul {p : ℕ} (hp : p.Prime) {z : A} (hz : p • z = 0) (t : ℤ)
    (j : ℕ) :
    Ring.choose (t + p) (j + p) • z = Ring.choose t (j + p) • z + Ring.choose t j • z := by
  rw [Ring.add_choose_eq _ (Commute.all _ _), Finset.sum_smul,
    Finset.sum_eq_add_of_mem (j + p, 0) (j, p) (by simp) (by simp)
      (by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _; exact hp.ne_zero.symm)]
  · simp [Ring.choose_natCast]
  · rintro ⟨a, b⟩ hab hne
    simp only [Finset.mem_antidiagonal] at hab
    simp only [ne_eq, Prod.mk.injEq] at hne
    show (Ring.choose t a * Ring.choose (p : ℤ) b) • z = 0
    rw [Ring.choose_natCast]
    rcases lt_trichotomy b p with hb | hb | hb
    · have hb0 : b ≠ 0 := by
        rintro rfl
        exact hne.1 ⟨by omega, rfl⟩
      obtain ⟨c, hc⟩ := hp.dvd_choose_self hb0 hb
      rw [hc, Nat.cast_mul, mul_comm (p : ℤ), ← mul_assoc, mul_smul, natCast_zsmul, hz, smul_zero]
    · exact (hne.2 ⟨by omega, hb⟩).elim
    · rw [Nat.choose_eq_zero_of_lt hb]
      simp

theorem exists_fwdDiff_prime_smul_unitVector_eq {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0)
    {r : ℕ} {R : (Fin n → ℤ) → A} (hR : IsPolynomialLT (r - p) R) (j : Fin n) :
    ∃ P : (Fin n → ℤ) → A, IsPolynomialLT r P ∧ fwdDiff ((p : ℤ) • unitVector j) P = R ∧
      ∀ w : Fin n → ℤ, w j = 0 → (∀ x, R (x + w) = R x) → ∀ x, P (x + w) = P x := by
  refine ⟨fun x => ∑ m ∈ range (r - p), Ring.choose (x j) (m + p) •
    (fwdDiff (unitVector j))^[m] R (Function.update x j 0), ?_, ?_, ?_⟩
  · refine IsPolynomialLT.sum _ fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    exact (isPolynomialLT_choose j (m + p)).smul_of_le
      ((hR.fwdDiff_iterate (unitVector j) m).comp_update j 0) (fun _ => by omega)
  · funext x
    have hzero : (fwdDiff (unitVector j))^[r - p] R = 0 := by
      funext y
      have := hR.fwdDiff_iterate (unitVector j) (r - p)
      rw [Nat.sub_self] at this
      exact this.eq_zero y
    rw [fwdDiff, add_smul_unitVector_apply_self, update_add_smul_unitVector_self,
      ← Finset.sum_sub_distrib, eq_sum_choose_coord j hzero x]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [choose_add_prime_add_smul hp (hA _), add_sub_cancel_left]
  · intro w hw hRw x
    have hR' : (fun y => R (y + w)) = R := funext hRw
    simp only [Pi.add_apply, hw, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [update_add_of_eq_zero x w j hw, ← fwdDiff_iter_comp_add, hR']

theorem exists_fwdDiff_prime_smul_eq_aux {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0)
    {r : ℕ} (D : Finset (Fin n)) :
    ∀ R : Fin n → (Fin n → ℤ) → A, (∀ i, IsPolynomialLT (r - p) (R i)) →
      (∀ i j, fwdDiff ((p : ℤ) • unitVector j) (R i) = fwdDiff ((p : ℤ) • unitVector i) (R j)) →
      (∀ i ∉ D, R i = fun _ => 0) →
      ∃ P : (Fin n → ℤ) → A, IsPolynomialLT r P ∧
        ∀ i, fwdDiff ((p : ℤ) • unitVector i) P = R i := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro R _ _ h0
    refine ⟨fun _ => 0, IsPolynomialLT.zero r, fun i => ?_⟩
    rw [h0 i (Finset.notMem_empty i), fwdDiff_const]
  | insert j D hj ih =>
    intro R hR hc h0
    obtain ⟨Pj, hPj, hPjd, hPjw⟩ := exists_fwdDiff_prime_smul_unitVector_eq hp hA (hR j) j
    have hout : ∀ i ∉ insert j D, fwdDiff ((p : ℤ) • unitVector i) Pj = fun _ => 0 := by
      intro i hi
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have hRj : ∀ x, R j (x + (p : ℤ) • unitVector i) = R j x := by
        intro x
        have := congrFun (hc j i) x
        rw [h0 i hi, fwdDiff_const] at this
        exact sub_eq_zero.1 this
      funext x
      have := hPjw ((p : ℤ) • unitVector i) (by simp [unitVector, Ne.symm hij]) hRj x
      show Pj (x + (p : ℤ) • unitVector i) - Pj x = 0
      rw [this, sub_self]
    obtain ⟨P', hP', hP'd⟩ := ih (fun i x => R i x - fwdDiff ((p : ℤ) • unitVector i) Pj x)
      (fun i => (hR i).sub (hPj.fwdDiff_prime_smul hp hA _))
      (fun i k => by
        rw [fwdDiff_sub_fun, fwdDiff_sub_fun, hc i k, fwdDiff_comm ((p : ℤ) • unitVector k)])
      (fun i hi => by
        by_cases hij : i = j
        · subst hij
          funext x
          rw [hPjd, sub_self]
        · have hi' : i ∉ insert j D := by
            simp [hij, hi]
          funext x
          rw [h0 i hi', hout i hi', sub_self])
    refine ⟨fun x => P' x + Pj x, hP'.add hPj, fun i => ?_⟩
    rw [fwdDiff_add_fun, hP'd i]
    funext x
    simp

theorem exists_fwdDiff_prime_smul_eq {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {r : ℕ}
    (R : Fin n → (Fin n → ℤ) → A) (hR : ∀ i, IsPolynomialLT (r - p) (R i))
    (hc : ∀ i j, fwdDiff ((p : ℤ) • unitVector j) (R i) = fwdDiff ((p : ℤ) • unitVector i) (R j)) :
    ∃ P : (Fin n → ℤ) → A, IsPolynomialLT r P ∧ ∀ i, fwdDiff ((p : ℤ) • unitVector i) P = R i :=
  exists_fwdDiff_prime_smul_eq_aux hp hA univ R hR hc (fun i hi => absurd (Finset.mem_univ i) hi)

end B0058
