module

public import B0197.Statements.Main
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem Heis.mul_x (g h : Heis k) : (g * h).x = g.x + h.x := rfl

theorem Heis.mul_y (g h : Heis k) : (g * h).y = g.y + h.y := rfl

theorem Heis.mul_t (g h : Heis k) : (g * h).t = g.t + h.t + symp g.x g.y h.x h.y / 2 := rfl

theorem Heis.one_x : (1 : Heis k).x = 0 := rfl

theorem Heis.one_y : (1 : Heis k).y = 0 := rfl

theorem Heis.one_t : (1 : Heis k).t = 0 := rfl

theorem Heis.inv_x (g : Heis k) : g⁻¹.x = -g.x := rfl

theorem Heis.inv_y (g : Heis k) : g⁻¹.y = -g.y := rfl

theorem Heis.inv_t (g : Heis k) : g⁻¹.t = -g.t := rfl

theorem Heis.one_eq : (1 : Heis k) = ⟨0, 0, 0⟩ := rfl

theorem symp_zero_left (x y : Fin k → ℝ) : symp 0 0 x y = 0 := by
  simp [symp]

theorem symp_zero_right (x y : Fin k → ℝ) : symp x y 0 0 = 0 := by
  simp [symp]

theorem symp_neg_left (x y x' y' : Fin k → ℝ) : symp (-x) (-y) x' y' = -symp x y x' y' := by
  simp only [symp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

theorem symp_neg_right (x y x' y' : Fin k → ℝ) : symp x y (-x') (-y') = -symp x y x' y' := by
  simp only [symp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

theorem symp_comm (x y x' y' : Fin k → ℝ) : symp x' y' x y = -symp x y x' y' := by
  simp only [symp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem symp_self (x y : Fin k → ℝ) : symp x y x y = 0 := by
  have h := symp_comm x y x y
  linarith

theorem symp_smul (r s : ℝ) (x y x' y' : Fin k → ℝ) :
    symp (r • x) (r • y) (s • x') (s • y') = r * s * symp x y x' y' := by
  simp only [symp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sum_two_mul_le_sqrt (a b c d : Fin k → ℝ) :
    |∑ i, (a i * b i + c i * d i)| ≤
      √(∑ i, (a i ^ 2 + c i ^ 2)) * √(∑ i, (b i ^ 2 + d i ^ 2)) := by
  have h0 : (0 : ℝ) ≤ ∑ i, (a i ^ 2 + c i ^ 2) := Finset.sum_nonneg fun i _ => by positivity
  rw [← Real.sqrt_mul h0]
  apply Real.abs_le_sqrt
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    positivity
  · intro i _
    positivity
  · intro i _
    nlinarith [sq_nonneg (a i * d i - b i * c i)]

theorem horizNorm_nonneg (p : (Fin k → ℝ) × (Fin k → ℝ)) : 0 ≤ horizNorm p :=
  Real.sqrt_nonneg _

theorem horizNorm_sq (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizNorm p ^ 2 = ∑ i, (p.1 i ^ 2 + p.2 i ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)

theorem horizNorm_zero : horizNorm ((0, 0) : (Fin k → ℝ) × (Fin k → ℝ)) = 0 := by
  simp [horizNorm]

theorem horizNorm_neg (p : (Fin k → ℝ) × (Fin k → ℝ)) : horizNorm (-p) = horizNorm p := by
  simp [horizNorm]

theorem horizNorm_smul (r : ℝ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizNorm (r • p) = |r| * horizNorm p := by
  unfold horizNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

theorem abs_symp_le (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    |symp p.1 p.2 q.1 q.2| ≤ horizNorm p * horizNorm q := by
  have h := sum_two_mul_le_sqrt p.1 q.2 p.2 (-q.1)
  have e : ∑ i, (p.1 i * q.2 i + p.2 i * (-q.1) i) = symp p.1 p.2 q.1 q.2 :=
    Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  have e' : ∑ i, (q.2 i ^ 2 + (-q.1) i ^ 2) = ∑ i, (q.1 i ^ 2 + q.2 i ^ 2) :=
    Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  rw [e, e'] at h
  exact h

theorem horizNorm_add_le (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizNorm (p + q) ≤ horizNorm p + horizNorm q := by
  have h := sum_two_mul_le_sqrt p.1 q.1 p.2 q.2
  rw [show √(∑ i, (p.1 i ^ 2 + p.2 i ^ 2)) = horizNorm p from rfl,
    show √(∑ i, (q.1 i ^ 2 + q.2 i ^ 2)) = horizNorm q from rfl] at h
  show √(∑ i, ((p + q).1 i ^ 2 + (p + q).2 i ^ 2)) ≤ _
  rw [Real.sqrt_le_left (add_nonneg (horizNorm_nonneg p) (horizNorm_nonneg q))]
  have e : ∑ i, ((p + q).1 i ^ 2 + (p + q).2 i ^ 2) = ∑ i, (p.1 i ^ 2 + p.2 i ^ 2) +
      ∑ i, (q.1 i ^ 2 + q.2 i ^ 2) + 2 * ∑ i, (p.1 i * q.1 i + p.2 i * q.2 i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  rw [e, ← horizNorm_sq p, ← horizNorm_sq q]
  have := (le_abs_self _).trans h
  nlinarith

theorem horiz_mul (p : (Fin k → ℝ) × (Fin k → ℝ)) (g : Heis k) :
    horiz p * g = ⟨p.1 + g.x, p.2 + g.y, g.t + symp p.1 p.2 g.x g.y / 2⟩ := by
  ext i
  · rfl
  · rfl
  · show 0 + g.t + symp p.1 p.2 g.x g.y / 2 = _
    ring

theorem horiz_neg (p : (Fin k → ℝ) × (Fin k → ℝ)) : horiz (-p) = (horiz p)⁻¹ := by
  ext i
  · rfl
  · rfl
  · show (0 : ℝ) = -0
    simp

theorem horiz_add_of_symp (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    horiz p * horiz q = ⟨p.1 + q.1, p.2 + q.2, symp p.1 p.2 q.1 q.2 / 2⟩ := by
  rw [horiz_mul]
  ext i
  · rfl
  · rfl
  · show (0 : ℝ) + _ = _
    simp [horiz]

def pathProd (l : List ((Fin k → ℝ) × (Fin k → ℝ))) : Heis k :=
  (l.map horiz).prod

theorem pathProd_nil : pathProd ([] : List ((Fin k → ℝ) × (Fin k → ℝ))) = 1 := rfl

theorem pathProd_cons (p : (Fin k → ℝ) × (Fin k → ℝ)) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathProd (p :: l) = horiz p * pathProd l := by
  simp [pathProd]

theorem pathProd_append (l l' : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathProd (l ++ l') = pathProd l * pathProd l' := by
  simp [pathProd]

def pathLength (l : List ((Fin k → ℝ) × (Fin k → ℝ))) : ℝ :=
  (l.map horizNorm).sum

theorem pathLength_nil : pathLength ([] : List ((Fin k → ℝ) × (Fin k → ℝ))) = 0 := rfl

theorem pathLength_cons (p : (Fin k → ℝ) × (Fin k → ℝ)) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathLength (p :: l) = horizNorm p + pathLength l := by
  simp [pathLength]

theorem pathLength_append (l l' : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathLength (l ++ l') = pathLength l + pathLength l' := by
  simp [pathLength]

theorem pathLength_nonneg (l : List ((Fin k → ℝ) × (Fin k → ℝ))) : 0 ≤ pathLength l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => rw [pathLength_cons]; exact add_nonneg (horizNorm_nonneg p) ih

def hproj (g : Heis k) : (Fin k → ℝ) × (Fin k → ℝ) := (g.x, g.y)

theorem pathProd_bound (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    horizNorm (hproj (pathProd l)) ≤ pathLength l ∧
      4 * |(pathProd l).t| ≤ pathLength l ^ 2 := by
  induction l with
  | nil => simp [pathProd_nil, pathLength_nil, hproj, Heis.one_x, Heis.one_y, Heis.one_t,
      horizNorm_zero]
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pathProd_cons, pathLength_cons, horiz_mul]
    have hp := horizNorm_nonneg p
    have hl := pathLength_nonneg l
    refine ⟨?_, ?_⟩
    · have := horizNorm_add_le p (hproj (pathProd l))
      exact this.trans (by linarith)
    · have hs := abs_symp_le p (hproj (pathProd l))
      have hq := horizNorm_nonneg (hproj (pathProd l))
      have : |(pathProd l).t + symp p.1 p.2 (pathProd l).x (pathProd l).y / 2| ≤
          |(pathProd l).t| + |symp p.1 p.2 (pathProd l).x (pathProd l).y| / 2 := by
        have h := abs_add_le (pathProd l).t (symp p.1 p.2 (pathProd l).x (pathProd l).y / 2)
        rwa [abs_div, abs_two] at h
      show 4 * |(pathProd l).t + symp p.1 p.2 (pathProd l).x (pathProd l).y / 2| ≤ _
      have hs' : |symp p.1 p.2 (pathProd l).x (pathProd l).y| ≤ horizNorm p * pathLength l :=
        hs.trans (mul_le_mul_of_nonneg_left h1 hp)
      nlinarith

end

end B0197
