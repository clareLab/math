module

public import SelbergOrthogonality.SignMoment
public import SelbergOrthogonality.SignOrthogonality
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Finset

namespace Selberg

abbrev SignCube (n : ℕ) := Fin n → Bool

def cubeCharacter {n : ℕ} (s ε : SignCube n) : ℝ :=
  ∏ i, if s i then signValue (ε i) else 1

def cubeDegree {n : ℕ} (s : SignCube n) : ℕ :=
  ∑ i, if s i then 1 else 0

def cubePolynomial {n : ℕ} {R : Type*} [AddCommMonoid R] [Module ℝ R]
    (c : SignCube n → R) (ε : SignCube n) : R :=
  ∑ s, cubeCharacter s ε • c s

private theorem cube_sum_cons {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : SignCube (n+1) → R) :
    (∑ ε, f ε) = ∑ ε : SignCube n, (f (Fin.cons false ε) + f (Fin.cons true ε)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro ε _
  rw [Fintype.sum_bool]
  exact add_comm _ _

private theorem cubeCharacter_cons {n : ℕ} (s ε : SignCube n) (b e : Bool) :
    cubeCharacter (Fin.cons b s) (Fin.cons e ε) =
      (if b then signValue e else 1) * cubeCharacter s ε := by
  simp [cubeCharacter, Fin.prod_univ_succ]

private theorem cubeDegree_cons {n : ℕ} (s : SignCube n) (b : Bool) :
    cubeDegree (Fin.cons b s) = (if b then 1 else 0) + cubeDegree s := by
  simp only [cubeDegree, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem cubePolynomial_cons {n : ℕ} (c : SignCube (n+1) → ℝ)
    (ε : SignCube n) (e : Bool) :
    cubePolynomial c (Fin.cons e ε) =
      cubePolynomial (fun s => c (Fin.cons false s)) ε +
        signValue e * cubePolynomial (fun s => c (Fin.cons true s)) ε := by
  simp only [cubePolynomial, smul_eq_mul]
  rw [cube_sum_cons, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp [cubeCharacter_cons]
  ring

private def momentRoot {I : Type*} [Fintype I] (k : ℕ) (B : ℝ) (f : I → ℝ) : ℝ :=
  ((∑ i, f i ^ k) / B) ^ (1 / (k : ℝ))

private theorem momentRoot_add_le {I : Type*} [Fintype I] {k : ℕ} (hk : 0 < k)
    {B : ℝ} (hB : 0 < B) {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    momentRoot k B (f + g) ≤ momentRoot k B f + momentRoot k B g := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := Real.Lp_add_le_of_nonneg (univ : Finset I) (f := f) (g := g) hk'
    (fun i _ => hf i) (fun i _ => hg i)
  simp only [Real.rpow_natCast] at h
  unfold momentRoot
  simp only [Pi.add_apply]
  rw [Real.div_rpow (sum_nonneg fun i _ => pow_nonneg (add_nonneg (hf i) (hg i)) _) hB.le,
    Real.div_rpow (sum_nonneg fun i _ => pow_nonneg (hf i) _) hB.le,
    Real.div_rpow (sum_nonneg fun i _ => pow_nonneg (hg i) _) hB.le, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem momentRoot_mul_left {I : Type*} [Fintype I] {k : ℕ} (hk : 0 < k)
    {B a : ℝ} (hB : 0 < B) (ha : 0 ≤ a) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    momentRoot k B (fun i => a * f i) = a * momentRoot k B f := by
  unfold momentRoot
  simp_rw [mul_pow]
  rw [← mul_sum, mul_div_assoc, Real.mul_rpow (pow_nonneg ha _)
    (div_nonneg (sum_nonneg fun i _ => pow_nonneg (hf i) _) hB.le),
    ← Real.rpow_natCast_mul ha, mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'),
    Real.rpow_one]

private def cubeWeight {n : ℕ} (k : ℕ) (c : SignCube n → ℝ) : ℝ :=
  ∑ s, (2*(k:ℝ)-1) ^ cubeDegree s * c s ^ 2

private theorem cubeWeight_cons {n k : ℕ} (c : SignCube (n+1) → ℝ) :
    cubeWeight k c =
      cubeWeight k (fun s => c (Fin.cons false s)) +
        (2*(k:ℝ)-1) * cubeWeight k (fun s => c (Fin.cons true s)) := by
  rw [cubeWeight, cube_sum_cons]
  simp only [cubeWeight, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [cubeDegree_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [pow_add, pow_one]
  ring

private theorem cube_moment_root_real {n k : ℕ} (hk : 0 < k) (c : SignCube n → ℝ) :
    momentRoot k ((2:ℝ)^n) (fun ε => cubePolynomial c ε ^ 2) ≤ cubeWeight k c := by
  induction n with
  | zero =>
    let _ : Unique (SignCube 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    have h (s ε : SignCube 0) : cubeCharacter s ε = 1 := by simp [cubeCharacter]
    have h' (s : SignCube 0) : cubeDegree s = 0 := by simp [cubeDegree]
    simp only [momentRoot, cubeWeight, cubePolynomial, h, h', pow_zero, one_smul, one_mul,
      Fintype.sum_unique, div_one]
    rw [← Real.rpow_natCast_mul (sq_nonneg _), mul_one_div_cancel
      (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  | succ n ih =>
    let c₀ (s : SignCube n) := c (Fin.cons false s)
    let c₁ (s : SignCube n) := c (Fin.cons true s)
    let P (ε : SignCube n) := cubePolynomial c₀ ε
    let Q (ε : SignCube n) := cubePolynomial c₁ ε
    let w : ℝ := 2*(k:ℝ)-1
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hB : 0 < (2:ℝ)^n := by positivity
    have hstep :
        momentRoot k ((2:ℝ)^(n+1)) (fun ε => cubePolynomial c ε ^ 2) ≤
          momentRoot k ((2:ℝ)^n) (fun ε => P ε ^ 2 + w * Q ε ^ 2) := by
      unfold momentRoot
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [cube_sum_cons, pow_succ, ← div_div, div_right_comm, sum_div]
      apply div_le_div_of_nonneg_right _ hB.le
      apply sum_le_sum
      intro ε _
      simp only [cubePolynomial_cons, signValue, Bool.false_eq_true, ↓reduceIte,
        neg_one_mul, one_mul, ← pow_mul, ← sub_eq_add_neg]
      exact (by simpa [P, Q, c₀, c₁, w, add_comm] using two_point_even_moment hk (P ε) (Q ε))
    rw [cubeWeight_cons]
    refine hstep.trans ((momentRoot_add_le hk hB (fun ε => sq_nonneg (P ε))
      (fun ε => mul_nonneg hw (sq_nonneg (Q ε)))).trans ?_)
    rw [momentRoot_mul_left hk hB hw (fun ε => sq_nonneg (Q ε))]
    exact add_le_add (ih c₀) (mul_le_mul_of_nonneg_left (ih c₁) hw)

theorem cube_moment_complex {n k : ℕ} (hk : 0 < k) (c : SignCube n → ℂ) :
    (∑ ε, ‖cubePolynomial c ε‖ ^ (2*k)) / (2:ℝ)^n ≤
      (∑ s, (2*(k:ℝ)-1) ^ cubeDegree s * ‖c s‖^2)^k := by
  let P (ε : SignCube n) := cubePolynomial (fun s => (c s).re) ε
  let Q (ε : SignCube n) := cubePolynomial (fun s => (c s).im) ε
  have hPQ (ε : SignCube n) : ‖cubePolynomial c ε‖ ^ 2 = P ε ^ 2 + Q ε ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [P, Q, cubePolynomial, Complex.re_sum, Complex.im_sum, sq]
  have hsum (s : SignCube n) : ‖c s‖^2 = (c s).re^2 + (c s).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hB : 0 < (2:ℝ)^n := by positivity
  have hroot := (momentRoot_add_le hk hB (fun ε => sq_nonneg (P ε))
    (fun ε => sq_nonneg (Q ε))).trans (add_le_add
      (cube_moment_root_real hk (fun s => (c s).re))
      (cube_moment_root_real hk (fun s => (c s).im)))
  have he : cubeWeight k (fun s => (c s).re) + cubeWeight k (fun s => (c s).im) =
      ∑ s, (2*(k:ℝ)-1)^cubeDegree s * ‖c s‖^2 := by
    simp only [cubeWeight, ← sum_add_distrib, ← mul_add, hsum]
  rw [he] at hroot
  unfold momentRoot at hroot
  simp only [Pi.add_apply, ← hPQ, ← pow_mul] at hroot
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hroot k
  rwa [← Real.rpow_mul_natCast (by positivity),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one] at hh

end Selberg
