module

public import B0031.Statements.Main

@[expose] public section

namespace B0031

open Statements Complex Matrix

noncomputable section

def halfLogThree : ℝ := Real.log 3 / 2

def avec (x : Word) : ℝ :=
  if x = (0, 0, 1, 1) ∨ x = (1, 1, 0, 0) then 1 / Real.sqrt 6
  else if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then
    -1 / (2 * Real.sqrt 6)
  else 0

def bvec (x : Word) : ℝ :=
  if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) then 1 / (2 * Real.sqrt 2)
  else if x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then -1 / (2 * Real.sqrt 2)
  else 0

def dvec (z : ℂ) (x : Word) : ℂ :=
  Complex.exp (-(halfLogThree * z)) * avec x + I * Complex.exp (halfLogThree * z) * bvec x

def dvecPow (n : ℕ) (z : ℂ) (x : Fin n → Word) : ℂ := ∏ i, dvec z (x i)

def shape (j : Fin 4) (p : Pair) : ℤ :=
  if j = 0 then (if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0)
  else if j = 1 then (if p = (0, 0) then 1 else 0)
  else if j = 2 then (if p = (1, 1) then 1 else 0)
  else if p = (0, 1) ∨ p = (1, 0) then 1 else 0

def scale (j : Fin 4) : ℝ := if j = 0 ∨ j = 3 then 1 / Real.sqrt 2 else 1

def uvec (j : Fin 4) (p : Pair) : ℂ := (scale j : ℂ) * (shape j p : ℂ)

def vvec (j : Fin 4) (p : Pair) : ℂ :=
  if j = 0 then uvec 0 p else if j = 1 then uvec 2 p else if j = 2 then uvec 1 p else -uvec 3 p

def lam (j : Fin 4) (z : ℂ) : ℂ :=
  if j = 0 then I * Complex.exp (halfLogThree * z) / Real.sqrt 2
  else Complex.exp (-(halfLogThree * z)) / Real.sqrt 6

def kap (j : Fin 4) (t : ℝ) : ℂ :=
  ((if j = 0 then 3 / (2 * Real.sqrt 6) else -1 / (2 * Real.sqrt 6) : ℝ) : ℂ) *
      Complex.exp (-(halfLogThree * (t * I))) +
    I / (2 * Real.sqrt 2) * Complex.exp (halfLogThree * (t * I))

def pval (t : ℝ) : ℝ := 1 / 2 - Real.sqrt 3 / 4 * Real.sin (t * Real.log 3)

def phi (q : ℝ) : ℝ := q ^ ((2 : ℝ) / 3) + 3 * ((1 - q) / 3) ^ ((2 : ℝ) / 3)

def uJ {n : ℕ} (J : Fin n → Fin 4) (a : Fin n → Pair) : ℂ := ∏ i, uvec (J i) (a i)

def vJ {n : ℕ} (J : Fin n → Fin 4) (c : Fin n → Pair) : ℂ := ∏ i, vvec (J i) (c i)

def lamJ {n : ℕ} (J : Fin n → Fin 4) (z : ℂ) : ℂ := ∏ i, lam (J i) z

def kapJ {n : ℕ} (J : Fin n → Fin 4) (t : ℝ) : ℂ := ∏ i, kap (J i) t

def eAB : Pair × Pair ≃ Word where
  toFun p := cutAB p.1 p.2
  invFun x := ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def eAC : Pair × Pair ≃ Word where
  toFun p := cutAC p.1 p.2
  invFun x := ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def cutEquiv (e : Pair × Pair ≃ Word) (n : ℕ) :
    (Fin n → Pair) × (Fin n → Pair) ≃ (Fin n → Word) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Pair) (fun _ => Pair)).symm.trans
    (Equiv.piCongrRight fun _ => e)

def overlap (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) (z : ℂ) : ℂ :=
  star (statePow n) ⬝ᵥ (σ *ᵥ dvecPow n z)

end

end B0031
