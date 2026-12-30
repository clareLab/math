module

public import B0192.Hughes.OrbitRank
public import B0192.Hughes.KernelTwist

@[expose] public section

namespace B0192

open SkewLaurentSeries MulAction Matrix

variable {G U D V : Type*} [Group G] [Group U] [DivisionRing D] [MulAction G V]

inductive IncidenceTwist (deg : U →* G) (φ : U →* Dˣ) {J : Subgroup G}
    (ψ : J →* Multiplicative ℤ) (x v : V) (s : U) : D → CentralLaurentSeries D → Prop
  | zero : IncidenceTwist deg φ ψ x v s 0 0
  | add {a b a' b'} : IncidenceTwist deg φ ψ x v s a a' → IncidenceTwist deg φ ψ x v s b b' →
      IncidenceTwist deg φ ψ x v s (a + b) (a' + b')
  | unit (h : U) (hh : deg h ∈ J) (hx : deg h • (deg s • v) = x) :
      IncidenceTwist deg φ ψ x v s ((φ h : D) * (φ s : D))
        (twistedUnit deg φ ψ h * C 1 (φ s : D))

variable {deg : U →* G} {φ : U →* Dˣ} {J E : Subgroup G}
  {ψ : J →* Multiplicative ℤ} {x v : V} {s t : U}

theorem IncidenceTwist.mul {a q : D} {a' z : CentralLaurentSeries D}
    (ha : IncidenceTwist deg φ ψ x v s a a') (hq : IsEdgeTwist V deg φ E ψ s t q z)
    (hv : E ≤ stabilizer G v) :
    TwistRelation deg φ ψ x (deg t • v) (a * q * (φ t⁻¹ : D))
      (a' * z * C 1 (φ t⁻¹ : D)) := by
  induction ha with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact .add h₁ h₂
  | unit h hh hx =>
    rw [← hx]
    simpa only [mul_assoc] using hq.2.2.2 v hv h hh

theorem twistRelation_sum {ι : Type*} (S : Finset ι) (a : ι → D)
    (b : ι → CentralLaurentSeries D) (h : ∀ i, TwistRelation deg φ ψ x v (a i) (b i)) :
    TwistRelation deg φ ψ x v (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i) ih

variable {I : Type*} [Fintype I] [DecidableEq I] {ι κ : I → Type*}
  [∀ i, Fintype (ι i)] {μ : Type*}

theorem mul_blockDiagonal'_apply (A : Matrix μ (Σ i, ι i) D)
    (W : ∀ i, Matrix (ι i) (κ i) D) (a : μ) (i : I) (b : κ i) :
    (A * blockDiagonal' W) a ⟨i, b⟩ = ∑ j, A a ⟨i, j⟩ * W i j b := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem twistRelation_mul_blockDiagonal' {E : I → Subgroup G}
    {s : ∀ i, ι i → U} {v : I → V} {x : μ → V}
    {A : Matrix μ (Σ i, ι i) D} {A' : Matrix μ (Σ i, ι i) (CentralLaurentSeries D)}
    {W : ∀ i, Matrix (ι i) (κ i) (unitClosure deg φ (E i))}
    {B : ∀ i, Matrix (ι i) (κ i) (CentralLaurentSeries D)} {r : ∀ i, κ i → ι i}
    (ha : ∀ a i j, IncidenceTwist deg φ ψ (x a) (v i) (s i j) (A a ⟨i, j⟩) (A' a ⟨i, j⟩))
    (hw : ∀ i j k, IsEdgeTwist V deg φ (E i) ψ (s i j) (s i (r i k)) (W i j k) (B i j k))
    (hv : ∀ i, E i ≤ stabilizer G (v i)) (a : μ) (i : I) (b : κ i) :
    TwistRelation deg φ ψ (x a) (deg (s i (r i b)) • v i)
      ((A * blockDiagonal' (fun j => (W j).map (unitClosure deg φ (E j)).subtype)) a ⟨i, b⟩ *
        (φ (s i (r i b))⁻¹ : D))
      ((A' * blockDiagonal' B) a ⟨i, b⟩ * C 1 (φ (s i (r i b))⁻¹ : D)) := by
  rw [mul_blockDiagonal'_apply, mul_blockDiagonal'_apply, Finset.sum_mul, Finset.sum_mul]
  exact twistRelation_sum _ _ _ fun j => (ha a i j).mul (hw i j b) (hv i)

end B0192
