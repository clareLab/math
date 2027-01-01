module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace B0207

open MeasureTheory Filter Topology

universe u

structure Stratification (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] where
  step : ℕ
  layer : ℕ → Submodule ℝ 𝔤
  isInternal : DirectSum.IsInternal fun j : Fin step => layer ((j : ℕ) + 1)
  span_bracket : ∀ j, 1 ≤ j → j < step →
    Submodule.span ℝ {z | ∃ x ∈ layer 1, ∃ y ∈ layer j, ⁅x, y⁆ = z} = layer (j + 1)
  bracket_top : ∀ x ∈ layer 1, ∀ y ∈ layer step, ⁅x, y⁆ = 0
  top_ne_bot : layer step ≠ ⊥
  inner : LinearMap.BilinForm ℝ (layer 1)
  inner_isSymm : inner.IsSymm
  inner_pos : ∀ v, v ≠ 0 → 0 < inner v v

def rightNormedBracket {𝔤 : Type u} [LieRing 𝔤] : List 𝔤 → 𝔤
  | [] => 0
  | [x] => x
  | x :: y :: l => ⁅x, rightNormedBracket (y :: l)⁆

def dynkinWord {𝔤 : Type u} {n s : ℕ} (a b : 𝔤) (e : Fin n → Fin (s + 1) × Fin (s + 1)) :
    List 𝔤 :=
  (List.ofFn fun i => List.replicate (e i).1 a ++ List.replicate (e i).2 b).flatten

noncomputable def bchProduct {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s : ℕ) (a b : 𝔤) : 𝔤 :=
  ∑ n ∈ Finset.range s, ∑ e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1),
    if (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s then
      ((-1 : ℝ) ^ n / (((n : ℝ) + 1) * ((∑ i, (((e i).1 : ℕ) + (e i).2) : ℕ) : ℝ) *
        ((∏ i, (((e i).1 : ℕ).factorial * ((e i).2 : ℕ).factorial) : ℕ) : ℝ))) •
        rightNormedBracket (dynkinWord a b e)
    else 0

noncomputable def carnotCaratheodoryDist {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (σ : Stratification 𝔤) (x y : 𝔤) : ℝ :=
  sInf {ℓ | ∃ v : List (σ.layer 1), (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧
    ℓ = (v.map fun w => Real.sqrt (σ.inner w w)).sum}

def HasDistortionLE {α Y : Type*} [Sub Y] (d : α → α → ℝ) (N : Y → ℝ) (E : Set α) (f : α → Y)
    (D : ℝ) : Prop :=
  ∃ c > 0, ∀ x ∈ E, ∀ y ∈ E, c * d x y ≤ N (f x - f y) ∧ N (f x - f y) ≤ D * c * d x y

@[ext]
structure DiscreteHeisenberg where
  p : ℤ
  q : ℤ
  r : ℤ

namespace DiscreteHeisenberg

instance : Mul DiscreteHeisenberg :=
  ⟨fun g h => ⟨g.p + h.p, g.q + h.q, g.r + h.r + g.p * h.q⟩⟩

instance : One DiscreteHeisenberg :=
  ⟨⟨0, 0, 0⟩⟩

instance : Inv DiscreteHeisenberg :=
  ⟨fun g => ⟨-g.p, -g.q, -g.r + g.p * g.q⟩⟩

instance : Group DiscreteHeisenberg where
  mul_assoc a b c := DiscreteHeisenberg.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    change a.r + b.r + a.p * b.q + c.r + (a.p + b.p) * c.q =
      a.r + (b.r + c.r + b.p * c.q) + a.p * (b.q + c.q)
    ring)
  one_mul a := DiscreteHeisenberg.ext (zero_add _) (zero_add _) (by
    change 0 + a.r + 0 * a.q = a.r
    ring)
  mul_one a := DiscreteHeisenberg.ext (add_zero _) (add_zero _) (by
    change a.r + 0 + a.p * 0 = a.r
    ring)
  inv_mul_cancel a := DiscreteHeisenberg.ext (neg_add_cancel _) (neg_add_cancel _) (by
    change -a.r + a.p * a.q + a.r + -a.p * a.q = 0
    ring)

def a : DiscreteHeisenberg :=
  ⟨1, 0, 0⟩

def b : DiscreteHeisenberg :=
  ⟨0, 1, 0⟩

def z : DiscreteHeisenberg :=
  ⟨0, 0, 1⟩

def generator : Fin 4 → DiscreteHeisenberg :=
  ![a, a⁻¹, b, b⁻¹]

noncomputable def wordDist (g h : DiscreteHeisenberg) : ℕ :=
  sInf {n | ∃ w : List (Fin 4), w.length = n ∧ g * (w.map generator).prod = h}

def wordBall (N : ℕ) : Set DiscreteHeisenberg :=
  {g | wordDist 1 g ≤ N}

end DiscreteHeisenberg

noncomputable def realHeisenbergMul (g h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + (g.1 * h.2.1 - g.2.1 * h.1) / 2)

end B0207
