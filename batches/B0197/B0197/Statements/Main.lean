module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Bases

@[expose] public section

namespace B0197.Statements

noncomputable section

@[ext]
structure Heis (k : ℕ) where
  x : Fin k → ℝ
  y : Fin k → ℝ
  t : ℝ

def symp {k : ℕ} (x y x' y' : Fin k → ℝ) : ℝ :=
  ∑ i, (x i * y' i - y i * x' i)

def heisMul {k : ℕ} (g h : Heis k) : Heis k :=
  ⟨g.x + h.x, g.y + h.y, g.t + h.t + symp g.x g.y h.x h.y / 2⟩

theorem symp_add_left {k : ℕ} (x y x' y' x'' y'' : Fin k → ℝ) :
    symp (x + x') (y + y') x'' y'' = symp x y x'' y'' + symp x' y' x'' y'' := by
  simp only [symp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem symp_add_right {k : ℕ} (x y x' y' x'' y'' : Fin k → ℝ) :
    symp x y (x' + x'') (y' + y'') = symp x y x' y' + symp x y x'' y'' := by
  simp only [symp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

instance (k : ℕ) : Group (Heis k) where
  mul := heisMul
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.x, -g.y, -g.t⟩
  mul_assoc a b c := by
    show heisMul (heisMul a b) c = heisMul a (heisMul b c)
    simp only [heisMul, symp_add_left, symp_add_right, Heis.mk.injEq]
    refine ⟨add_assoc _ _ _, add_assoc _ _ _, ?_⟩
    ring
  one_mul a := by
    show heisMul ⟨0, 0, 0⟩ a = a
    ext i <;> simp [heisMul, symp]
  mul_one a := by
    show heisMul a ⟨0, 0, 0⟩ = a
    ext i <;> simp [heisMul, symp]
  inv_mul_cancel a := by
    show heisMul ⟨-a.x, -a.y, -a.t⟩ a = ⟨0, 0, 0⟩
    simp only [heisMul, symp, Heis.mk.injEq, neg_add_cancel, true_and]
    rw [Finset.sum_eq_zero fun i _ => by simp only [Pi.neg_apply]; ring]
    ring

def horiz {k : ℕ} (p : (Fin k → ℝ) × (Fin k → ℝ)) : Heis k :=
  ⟨p.1, p.2, 0⟩

def horizNorm {k : ℕ} (p : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ :=
  Real.sqrt (∑ i, (p.1 i ^ 2 + p.2 i ^ 2))

def heisDist {k : ℕ} (g h : Heis k) : ℝ :=
  sInf {s | ∃ l : List ((Fin k → ℝ) × (Fin k → ℝ)),
    g * (l.map horiz).prod = h ∧ s = (l.map horizNorm).sum}

def latticeGens (k : ℕ) : Set (Heis k) :=
  {g | ∃ i : Fin k, g = ⟨Pi.single i 1, 0, 0⟩ ∨ g = ⟨0, Pi.single i 1, 0⟩}

def lattice (k : ℕ) : Subgroup (Heis k) :=
  Subgroup.closure (latticeGens k)

def wordDist {k : ℕ} (g h : lattice k) : ℕ :=
  sInf {n | ∃ l : List (Heis k), l.length = n ∧
    (∀ s ∈ l, s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k) ∧ l.prod = (g : Heis k)⁻¹ * h}

def IsBiLipschitzEmbedding {M X : Type*} [NormedAddCommGroup X] (δ : M → M → ℝ)
    (f : M → X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x y, c * δ x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * δ x y

def GroupEmbeds (k : ℕ) (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∃ f : Heis k → X, IsBiLipschitzEmbedding heisDist f

def LatticeEmbeds (k : ℕ) (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∃ f : lattice k → X, IsBiLipschitzEmbedding (fun g h => (wordDist g h : ℝ)) f

def BallDistortionLE (k : ℕ) (X : Type*) [NormedAddCommGroup X] (R : ℕ) (C : ℝ) : Prop :=
  ∃ (f : lattice k → X) (s : ℝ), 0 < s ∧ ∀ g h : lattice k, wordDist 1 g ≤ R →
    wordDist 1 h ≤ R → s * wordDist g h ≤ ‖f g - f h‖ ∧ ‖f g - f h‖ ≤ C * s * wordDist g h

def BallsEmbedUniformly (k : ℕ) (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∃ C : ℝ, ∀ R : ℕ, BallDistortionLE k X R C


/-- R0539 Strict nesting of Banach space classes excluding Heisenberg groups: for integers j ≥ 1 let
  Γ_j and H_j be the integral and real Heisenberg groups of dimension 2j + 1 with the word metric
  for a_i = (e_i, 0, 0), b_i = (0, e_i, 0) and the standard sub-Riemannian metric, respectively. Let
  B_j(R) be the closed word ball of radius R ∈ ℕ about 1 in Γ_j. For every integer k ≥ 1 and every
  normed abelian group Y, bi-Lipschitz embeddability into Y passes from j = k + 1 to j = k
  separately for Γ_j, H_j and the balls B_j(R), with distortion bounded independently of R in the
  last case. For each such k there is a separable real Banach space X with all three properties at
  j = k and no uniform linear copies of ℓ_∞^N. For this X the distortion of B_l(R) in X tends to
  infinity as R → ∞ uniformly in l > k, and for every integer l > k no open ball of positive radius
  about 1 in H_l admits a bi-Lipschitz embedding into X -/
def HeisenbergClassesStrict : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ (X : Type) [NormedAddCommGroup X],
      (LatticeEmbeds (k + 1) X → LatticeEmbeds k X) ∧ (GroupEmbeds (k + 1) X → GroupEmbeds k X) ∧
      (BallsEmbedUniformly (k + 1) X → BallsEmbedUniformly k X)) ∧
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧
      LatticeEmbeds k X ∧ GroupEmbeds k X ∧ BallsEmbedUniformly k X ∧
      (¬ ∃ c : ℝ, ∀ N : ℕ, ∃ T : (Fin N → ℝ) →ₗ[ℝ] X, ∀ v, ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ c * ‖v‖) ∧
      (∀ C : ℝ, ∃ R : ℕ, ∀ l : ℕ, k < l → ¬ BallDistortionLE l X R C) ∧
      ∀ l : ℕ, k < l → ∀ r : ℝ, 0 < r → ¬ ∃ f : {g : Heis l // heisDist 1 g < r} → X,
        IsBiLipschitzEmbedding (fun g h => heisDist g.1 h.1) f

end

end B0197.Statements
