module

public import B0197.Heis.Metric
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

def pad (m : ℕ) (x : Fin k → ℝ) : Fin (k + m) → ℝ :=
  Fin.append x 0

theorem pad_add (m : ℕ) (x x' : Fin k → ℝ) : pad m (x + x') = pad m x + pad m x' := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pad]

theorem pad_neg (m : ℕ) (x : Fin k → ℝ) : pad m (-x) = -pad m x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pad]

theorem pad_zero (m : ℕ) : pad m (0 : Fin k → ℝ) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pad]

theorem symp_pad (m : ℕ) (x y x' y' : Fin k → ℝ) :
    symp (pad m x) (pad m y) (pad m x') (pad m y') = symp x y x' y' := by
  simp [symp, Fin.sum_univ_add, pad]

def padPair (m : ℕ) (p : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin (k + m) → ℝ) × (Fin (k + m) → ℝ) :=
  (pad m p.1, pad m p.2)

theorem horizNorm_padPair (m : ℕ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    horizNorm (padPair m p) = horizNorm p := by
  simp [horizNorm, padPair, Fin.sum_univ_add, pad]

def inclusion (m : ℕ) (g : Heis k) : Heis (k + m) :=
  ⟨pad m g.x, pad m g.y, g.t⟩

theorem inclusion_mul (m : ℕ) (g h : Heis k) :
    inclusion m (g * h) = inclusion m g * inclusion m h := by
  ext i
  · exact congrFun (pad_add m g.x h.x) i
  · exact congrFun (pad_add m g.y h.y) i
  · simp only [inclusion, Heis.mul_t, symp_pad]

theorem inclusion_one (m : ℕ) : inclusion m (1 : Heis k) = 1 := by
  ext i
  · exact congrFun (pad_zero m) i
  · exact congrFun (pad_zero m) i
  · rfl

theorem inclusion_inv (m : ℕ) (g : Heis k) : inclusion m g⁻¹ = (inclusion m g)⁻¹ := by
  ext i
  · exact congrFun (pad_neg m g.x) i
  · exact congrFun (pad_neg m g.y) i
  · rfl

theorem inclusion_horiz (m : ℕ) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    inclusion m (horiz p) = horiz (padPair m p) := rfl

theorem inclusion_pathProd (m : ℕ) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    inclusion m (pathProd l) = pathProd (l.map (padPair m)) := by
  induction l with
  | nil => simp [pathProd_nil, inclusion_one]
  | cons p l ih => rw [List.map_cons, pathProd_cons, pathProd_cons, inclusion_mul, ih,
      inclusion_horiz]

theorem pathLength_padPair (m : ℕ) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathLength (l.map (padPair m)) = pathLength l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, pathLength_cons, pathLength_cons, ih, horizNorm_padPair]

theorem hproj_inclusion (m : ℕ) (g : Heis k) :
    horizNorm (hproj (inclusion m g)) = horizNorm (hproj g) :=
  horizNorm_padPair m (hproj g)

theorem heisDist_inclusion_le (hk : 0 < k) (m : ℕ) (g h : Heis k) :
    heisDist (inclusion m g) (inclusion m h) ≤ heisDist g h :=
  le_heisDist (pathLengths_nonempty hk g h) fun l hl => by
    rw [← pathLength_padPair m l]
    exact heisDist_le_pathLength _ (by rw [← inclusion_pathProd, ← inclusion_mul, hl])

theorem heisDist_le_three_inclusion (hk : 0 < k) (m : ℕ) (g h : Heis k) :
    heisDist g h ≤ 3 * heisDist (inclusion m g) (inclusion m h) := by
  have hk' : 0 < k + m := Nat.lt_of_lt_of_le hk (Nat.le_add_right k m)
  rw [heisDist_eq_one_left g h, heisDist_eq_one_left (inclusion m g) (inclusion m h),
    ← inclusion_inv, ← inclusion_mul]
  have h1 := heisDist_one_le hk (g⁻¹ * h)
  have h2 := horizNorm_le_heisDist hk' (inclusion m (g⁻¹ * h))
  have h3 := two_sqrt_le_heisDist hk' (inclusion m (g⁻¹ * h))
  rw [hproj_inclusion] at h2
  have e : (inclusion m (g⁻¹ * h)).t = (g⁻¹ * h).t := rfl
  rw [e] at h3
  linarith

end

end B0197
