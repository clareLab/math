module

public import B0188.ProP.FoxPowers
public import B0188.ProP.FoxRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

theorem proj_one : D.proj 1 = 1 := by
  rw [← groupElement_one R (G := G), D.proj_apply, map_one, map_one]

theorem proj_difference_pow (j : Q) (m : ℕ) :
    D.proj ((groupElement R (t j) - 1) ^ m) = (groupElement R (t j) - 1) ^ m := by
  induction m with
  | zero => rw [pow_zero, D.proj_one]
  | succ m ih => rw [pow_succ, D.proj_mul, ih, map_sub, D.proj_apply, he _, D.proj_one]

theorem exists_normalization [CharP R p] (U : OpenNormalSubgroup G) (J : Finset X) :
    ∃ n : ℕ, ∀ V : OpenNormalSubgroup G,
      subgroupIntersection f.ker V = subgroupIntersection f.ker U →
      ∀ W : OpenNormalSubgroup G,
      (∀ x ∈ J, ∀ a c : A, quotientEvaluation R W a = quotientEvaluation R W c →
        quotientEvaluation R V (D.deriv x a) = quotientEvaluation R V (D.deriv x c)) →
      ∀ (j : Q) (e m : ℕ), e ≤ p ^ n * m →
      let z := groupElement R (t j) - 1
      ∀ {a : ℕ} (y w : Fin a → A),
      (∀ i, quotientEvaluation R W (y i) = quotientEvaluation R W (w i * z ^ e)) →
      ∀ T : Set (Fin a → MonoidAlgebra R (GroupQuotient V)),
      (∀ x ∈ J, ∀ u : A, D.proj u = u → ∀ v : MonoidAlgebra R (GroupQuotient V),
        (fun i => quotientEvaluation R V (D.deriv x (y i * u)) * v) ∈ T) →
      ∀ x ∈ J, ∀ v : MonoidAlgebra R (GroupQuotient V),
        (fun i => quotientEvaluation R V (D.deriv x (w i)) *
          (quotientEvaluation R V (z ^ (p ^ n * m)) * v)) ∈ T := by
  obtain ⟨n, hn⟩ := D.exists_deriv_mul_difference_pow U J
  refine ⟨n, ?_⟩
  intro V hv W hc j e m hem z a y w hy T ht x hx v
  let k := p ^ n * m - e
  have heq (i : Fin a) : quotientEvaluation R V (D.deriv x (y i * z ^ k)) =
      quotientEvaluation R V (D.deriv x (w i)) * quotientEvaluation R V (z ^ (p ^ n * m)) := by
    rw [← map_mul, ← hn V hv x hx j m (w i)]
    apply hc x hx
    rw [map_mul, hy i, ← map_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hem]
  have h := ht x hx (z ^ k) (D.proj_difference_pow j k) v
  simp only [heq, mul_assoc] at h
  exact h

end FoxDerivatives

end B0188
