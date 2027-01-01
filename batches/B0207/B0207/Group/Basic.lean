module

public import B0207.Base.Statements.Main
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0207

noncomputable section

def heisenbergMul (g h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)

def heisenbergInv (g : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-g.1, -g.2.1, -g.2.2 + g.1 * g.2.1)

def horizontalStep (i : Fin 2) (t : ℝ) : ℝ × ℝ × ℝ :=
  (if i = 0 then t else 0, if i = 0 then 0 else t, 0)

def centralElement (t : ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, t)

def dilation (r : ℝ) (g : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * g.1, r * g.2.1, r ^ 2 * g.2.2)

def ofDiscrete (g : B0207.DiscreteHeisenberg) : ℝ × ℝ × ℝ :=
  ((g.p : ℝ), (g.q : ℝ), (g.r : ℝ))

theorem heisenbergMul_assoc (g h k : ℝ × ℝ × ℝ) :
    heisenbergMul (heisenbergMul g h) k = heisenbergMul g (heisenbergMul h k) := by
  simp only [heisenbergMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

@[simp]
theorem heisenbergMul_zero (g : ℝ × ℝ × ℝ) : heisenbergMul g 0 = g := by
  simp [heisenbergMul]

@[simp]
theorem zero_heisenbergMul (g : ℝ × ℝ × ℝ) : heisenbergMul 0 g = g := by
  simp [heisenbergMul]

@[simp]
theorem heisenbergInv_mul (g : ℝ × ℝ × ℝ) : heisenbergMul (heisenbergInv g) g = 0 := by
  simp only [heisenbergMul, heisenbergInv, Prod.mk_eq_zero]
  refine ⟨by ring, by ring, by ring⟩

@[simp]
theorem heisenbergMul_inv (g : ℝ × ℝ × ℝ) : heisenbergMul g (heisenbergInv g) = 0 := by
  simp only [heisenbergMul, heisenbergInv, Prod.mk_eq_zero]
  refine ⟨by ring, by ring, by ring⟩

@[simp]
theorem heisenbergInv_inv (g : ℝ × ℝ × ℝ) : heisenbergInv (heisenbergInv g) = g := by
  simp only [heisenbergInv]
  ext <;> simp

@[simp]
theorem heisenbergInv_zero : heisenbergInv 0 = 0 := by
  simp [heisenbergInv]

theorem heisenbergInv_mul_rev (g h : ℝ × ℝ × ℝ) :
    heisenbergInv (heisenbergMul g h) = heisenbergMul (heisenbergInv h) (heisenbergInv g) := by
  simp only [heisenbergInv, heisenbergMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem heisenbergInv_mul_cancel_left (g h : ℝ × ℝ × ℝ) :
    heisenbergMul (heisenbergInv g) (heisenbergMul g h) = h := by
  rw [← heisenbergMul_assoc, heisenbergInv_mul, zero_heisenbergMul]

theorem heisenbergMul_inv_cancel_left (g h : ℝ × ℝ × ℝ) :
    heisenbergMul g (heisenbergMul (heisenbergInv g) h) = h := by
  rw [← heisenbergMul_assoc, heisenbergMul_inv, zero_heisenbergMul]

theorem heisenbergInv_mul_mul (k g h : ℝ × ℝ × ℝ) :
    heisenbergMul (heisenbergInv (heisenbergMul k g)) (heisenbergMul k h) =
      heisenbergMul (heisenbergInv g) h := by
  rw [heisenbergInv_mul_rev, heisenbergMul_assoc, heisenbergInv_mul_cancel_left]

@[simp]
theorem horizontalStep_zero (i : Fin 2) : horizontalStep i 0 = 0 := by
  fin_cases i <;> simp [horizontalStep]

theorem horizontalStep_add (i : Fin 2) (s t : ℝ) :
    horizontalStep i (s + t) = heisenbergMul (horizontalStep i s) (horizontalStep i t) := by
  fin_cases i <;> simp [horizontalStep, heisenbergMul]

theorem heisenbergInv_horizontalStep (i : Fin 2) (t : ℝ) :
    heisenbergInv (horizontalStep i t) = horizontalStep i (-t) := by
  fin_cases i <;> simp [horizontalStep, heisenbergInv]

theorem heisenbergMul_horizontalStep_zero (g : ℝ × ℝ × ℝ) (t : ℝ) :
    heisenbergMul g (horizontalStep 0 t) = (g.1 + t, g.2.1, g.2.2) := by
  simp [heisenbergMul, horizontalStep]

theorem heisenbergMul_horizontalStep_one (g : ℝ × ℝ × ℝ) (t : ℝ) :
    heisenbergMul g (horizontalStep 1 t) = (g.1, g.2.1 + t, g.2.2 + g.1 * t) := by
  simp [heisenbergMul, horizontalStep]

theorem heisenbergMul_centralElement (g : ℝ × ℝ × ℝ) (t : ℝ) :
    heisenbergMul g (centralElement t) = (g.1, g.2.1, g.2.2 + t) := by
  simp [heisenbergMul, centralElement]

theorem centralElement_heisenbergMul_comm (g : ℝ × ℝ × ℝ) (t : ℝ) :
    heisenbergMul (centralElement t) g = heisenbergMul g (centralElement t) := by
  simp only [heisenbergMul, centralElement, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem commutator_horizontalStep (s σ : ℝ) :
    heisenbergMul (horizontalStep 0 s) (heisenbergMul (horizontalStep 1 σ)
      (heisenbergMul (horizontalStep 0 (-s)) (horizontalStep 1 (-σ)))) =
      centralElement (s * σ) := by
  simp only [heisenbergMul, horizontalStep, centralElement, Prod.mk.injEq]
  simp

theorem horizontalStep_zero_mul_one (u v : ℝ) :
    heisenbergMul (horizontalStep 0 u) (horizontalStep 1 v) = (u, v, u * v) := by
  simp [heisenbergMul, horizontalStep]

theorem horizontalStep_one_mul_zero (u v : ℝ) :
    heisenbergMul (horizontalStep 1 v) (horizontalStep 0 u) = (u, v, 0) := by
  simp [heisenbergMul, horizontalStep]

theorem dilation_heisenbergMul (r : ℝ) (g h : ℝ × ℝ × ℝ) :
    dilation r (heisenbergMul g h) = heisenbergMul (dilation r g) (dilation r h) := by
  simp only [dilation, heisenbergMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem dilation_heisenbergInv (r : ℝ) (g : ℝ × ℝ × ℝ) :
    dilation r (heisenbergInv g) = heisenbergInv (dilation r g) := by
  simp only [dilation, heisenbergInv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem dilation_horizontalStep (r : ℝ) (i : Fin 2) (t : ℝ) :
    dilation r (horizontalStep i t) = horizontalStep i (r * t) := by
  fin_cases i <;> simp [dilation, horizontalStep]

theorem dilation_centralElement (r t : ℝ) :
    dilation r (centralElement t) = centralElement (r ^ 2 * t) := by
  simp [dilation, centralElement]

theorem dilation_dilation (r s : ℝ) (g : ℝ × ℝ × ℝ) :
    dilation r (dilation s g) = dilation (r * s) g := by
  simp only [dilation, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

@[simp]
theorem dilation_one (g : ℝ × ℝ × ℝ) : dilation 1 g = g := by
  simp [dilation]

@[simp]
theorem dilation_zero_point (r : ℝ) : dilation r 0 = 0 := by
  simp [dilation]

theorem ofDiscrete_mul (g h : B0207.DiscreteHeisenberg) :
    ofDiscrete (g * h) = heisenbergMul (ofDiscrete g) (ofDiscrete h) := by
  change ofDiscrete ⟨g.p + h.p, g.q + h.q, g.r + h.r + g.p * h.q⟩ = _
  simp [ofDiscrete, heisenbergMul]

theorem ofDiscrete_one : ofDiscrete 1 = 0 := by
  change ofDiscrete ⟨0, 0, 0⟩ = _
  simp [ofDiscrete]

theorem ofDiscrete_inv (g : B0207.DiscreteHeisenberg) :
    ofDiscrete g⁻¹ = heisenbergInv (ofDiscrete g) := by
  change ofDiscrete ⟨-g.p, -g.q, -g.r + g.p * g.q⟩ = _
  simp [ofDiscrete, heisenbergInv]

theorem ofDiscrete_injective : Function.Injective ofDiscrete := by
  intro g h hgh
  simp only [ofDiscrete, Prod.mk.injEq, Int.cast_inj] at hgh
  exact B0207.DiscreteHeisenberg.ext hgh.1 hgh.2.1 hgh.2.2

end

end B0207
