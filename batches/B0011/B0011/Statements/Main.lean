module

public import OAI.Computability.VPVNP.SpectralRealizable
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0011

open OAI.Computability.VPVNP.WireTensor

def HasSpectralPointExpanders (k : Type*) [Field k] : Prop :=
  ∃ (d : ℕ) (γ : ℝ), ∀ N : ℕ, ∃ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℕ), N ≤ n ∧
    (∀ i j, G i j = G j i) ∧ (∀ i, ∑ j, G i j = d) ∧
    ∀ (J : Type) [Fintype J] (F : SpectralPoint k J) (x : Fin n → J),
      (∑ i, ∑ j, F.wireDistance (x i) (x j) ^ 2) / (n : ℝ) ^ 2 ≤
        γ * ((∑ i, ∑ j, ((G i j : ℝ) / d) * F.wireDistance (x i) (x j) ^ 2) / n)

structure RealFiltration (K E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  weight : E → WithTop ℝ
  weight_eq_top_iff : ∀ v, weight v = ⊤ ↔ v = 0
  weight_smul : ∀ (c : K) (v : E), c ≠ 0 → weight (c • v) = weight v
  min_le_weight_add : ∀ u v, min (weight u) (weight v) ≤ weight (u + v)

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

def IsAdaptedBasis (f : RealFiltration K E) (b : Module.Basis ι K E) : Prop :=
  ∀ c : ι →₀ K, f.weight (b.repr.symm c) = c.support.inf fun i => f.weight (b i)

noncomputable def apartmentDist [Fintype ι] (f g : RealFiltration K E)
    (b : Module.Basis ι K E) : ℝ :=
  Real.sqrt (∑ i, (WithTop.untopD 0 (f.weight (b i)) - WithTop.untopD 0 (g.weight (b i))) ^ 2)

noncomputable def buildingDist {n : ℕ} (f g : RealFiltration K (Fin n → K)) : ℝ :=
  sInf {r : ℝ | ∃ b : Module.Basis (Fin n) K (Fin n → K),
    IsAdaptedBasis f b ∧ IsAdaptedBasis g b ∧ apartmentDist f g b = r}

namespace Statements

/-- R0036 Finite sets of real filtrations of F_2^n are realised by EPR-pair distances of spectral
  points over fields without expanders for spectral points: δ_F(a, b) = log₂ F(e_ab), where e_ab is
  the EPR pair between the parties a and b of a spectral point F; a field k has expanders for
  spectral points if for some d ∈ ℕ and γ ∈ ℝ and every N there are n ≥ N and a symmetric n × n
  matrix G over ℕ with row sums d such that Σ_{u,v} δ_F(x_u, x_v)²/n² ≤ γ·Σ_{u,v} G_uv·δ_F(x_u,
  x_v)²/(dn) for every spectral point F over k and every map x from {1, …, n} to its parties; if k
  has none, then for all n and m and all real filtrations p_1, …, p_m of F_2^n there are a spectral
  point F over k with at least two parties, parties a_1, …, a_m of F and c > 0 such that the
  building distance of p_i and p_j is c·δ_F(a_i, a_j) for all i and j -/
def RealFiltrationsRealizable.{u} : Prop :=
  ∀ (k : Type u) [Field k], ¬ HasSpectralPointExpanders k →
    ∀ (n m : ℕ) (p : Fin m → RealFiltration (ZMod 2) (Fin n → ZMod 2)),
      RealizableUpToScale k (fun i j => buildingDist (p i) (p j))

end Statements

end B0011
