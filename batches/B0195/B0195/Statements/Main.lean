module

public import B0135.Statements.Main
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace B0195

open B0135 MeasureTheory Filter ProbabilityTheory
open scoped Pointwise symmDiff MatrixGroups

def UniformExpansion {G : Type*} [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) : Prop :=
  ∃ (S : Finset H) (κ : ℝ), 0 < κ ∧ ∀ᶠ j in atTop, ∀ A : Set (H ⧸ (c j).subgroupOf H),
    κ * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) ≤
      (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) * ∑ s ∈ S, (((s • A) ∆ A).ncard : ℝ)

def CoinductionCondition {G : Type*} [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) : Prop :=
  H = ⊤ ∨ (H.index = 0 ∧ ⨅ j, (H ⊔ c j) = H)

def PreservesAllActions (G : Type) [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ],
    (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
    partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
      partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ

def IsEssentiallyFree (Γ X : Type*) [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ g : Γ, g ≠ 1 → μ {x | g • x = x} = 0

def BernoulliProduct (H L B : Type*) : Type _ := L × (H → B)

instance {H L B : Type*} [Group H] [MulAction H L] : MulAction H (BernoulliProduct H L B) where
  smul h z := (h • z.1, fun x => z.2 (h⁻¹ * x))
  one_smul z := by
    show ((1 : H) • z.1, fun x => z.2 ((1 : H)⁻¹ * x)) = z
    simp only [one_smul, inv_one, one_mul]
    rfl
  mul_smul g h z := by
    show ((g * h) • z.1, fun x => z.2 ((g * h)⁻¹ * x)) =
      (g • h • z.1, fun x => z.2 (h⁻¹ * (g⁻¹ * x)))
    simp only [mul_smul, mul_inv_rev, mul_assoc]

instance {H L B : Type*} [MeasurableSpace L] [MeasurableSpace B] :
    MeasurableSpace (BernoulliProduct H L B) :=
  inferInstanceAs (MeasurableSpace (L × (H → B)))

noncomputable def bernoulliProductMeasure (H L B : Type*) [MeasurableSpace L] [MeasurableSpace B]
    [Finite B] [Nonempty B] : Measure (BernoulliProduct H L B) :=
  (uniformOn (Set.univ : Set L)).prod
    (Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B))

instance {H L B : Type*} [MeasurableSpace L] [MeasurableSpace B] [Finite L] [Nonempty L]
    [Finite B] [Nonempty B] : IsProbabilityMeasure (bernoulliProductMeasure H L B) :=
  Measure.prod.instIsProbabilityMeasure _ _

def principalCongruenceSubgroup (n m : ℕ) : Subgroup SL(n, ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m))).ker

def congruenceLevelTwo : Subgroup (SL(3, ℤ) × SL(3, ℤ)) :=
  (principalCongruenceSubgroup 3 2).prod ⊥

def congruenceChain (j : ℕ) : Subgroup (SL(3, ℤ) × SL(3, ℤ)) :=
  (principalCongruenceSubgroup 3 (3 ^ (j + 1))).prod (principalCongruenceSubgroup 3 (3 ^ (j + 1)))

def SpecialLinearModular (m : ℕ) : Type := SL(3, ZMod m)

instance (m : ℕ) : Group (SpecialLinearModular m) := inferInstanceAs (Group SL(3, ZMod m))

instance (m : ℕ) [NeZero m] : Fintype (SpecialLinearModular m) :=
  inferInstanceAs (Fintype SL(3, ZMod m))

instance (m : ℕ) : MeasurableSpace (SpecialLinearModular m) := ⊤

instance (m : ℕ) : MulAction SL(3, ZMod m) (SpecialLinearModular m) :=
  inferInstanceAs (MulAction SL(3, ZMod m) SL(3, ZMod m))

instance : MulAction congruenceLevelTwo (SpecialLinearModular 3) :=
  MulAction.compHom (SpecialLinearModular 3)
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))).comp
      ((MonoidHom.fst SL(3, ℤ) SL(3, ℤ)).comp congruenceLevelTwo.subtype))

noncomputable def awayThreeReduction (m : ℕ) (h : Nat.Coprime 3 m) :
    Localization.Away (3 : ℤ) →+* ZMod m :=
  IsLocalization.Away.lift (3 : ℤ) (g := Int.castRingHom (ZMod m))
    (by simpa using (ZMod.unitOfCoprime 3 h).isUnit)

noncomputable def awayThreeTransvection : SL(3, Localization.Away (3 : ℤ)) :=
  ⟨Matrix.transvection 0 1 (2 * IsLocalization.Away.invSelf (3 : ℤ)),
    Matrix.det_transvection_of_ne 0 1 (by decide) _⟩

noncomputable def awayThreeGroup : Subgroup SL(3, Localization.Away (3 : ℤ)) :=
  Subgroup.closure (Set.range (Matrix.SpecialLinearGroup.map (algebraMap ℤ
    (Localization.Away (3 : ℤ)))) ∪ {awayThreeTransvection})

noncomputable def awayThreeSubgroup : Subgroup (awayThreeGroup × Multiplicative ℤ) :=
  ((Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (3 : ℤ)))).range.subgroupOf
    awayThreeGroup).prod ⊥

noncomputable def awayThreeGroupReduction (m : ℕ) (h : Nat.Coprime 3 m) :
    awayThreeGroup →* SL(3, ZMod m) :=
  (Matrix.SpecialLinearGroup.map (awayThreeReduction m h)).comp awayThreeGroup.subtype

noncomputable def awayThreeChain (j : ℕ) : Subgroup (awayThreeGroup × Multiplicative ℤ) :=
  (awayThreeGroupReduction (2 ^ (j + 1)) (Nat.Coprime.pow_right _ (by decide))).ker.prod
    (Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (j + 1))))

noncomputable instance : MulAction awayThreeSubgroup (SpecialLinearModular 2) :=
  MulAction.compHom (SpecialLinearModular 2)
    ((awayThreeGroupReduction 2 (by decide)).comp
      ((MonoidHom.fst awayThreeGroup (Multiplicative ℤ)).comp awayThreeSubgroup.subtype))

/-- R0531 Exact criterion for the sofic measure entropy equality of R0331 under uniform expansion
  of the subgroup quotients: let G be a countable group, H an infinite subgroup and (c_j) a
  descending chain of finite-index normal subgroups of G with trivial intersection such that there
  are a finite set S ⊆ H and a real κ > 0 with κ|A||D_j ∖ A| ≤ |D_j| ∑_{s ∈ S} |sA ∆ A| for all
  large j and every A ⊆ D_j = H/(H ∩ c_j). Consider the assertion that for every action of H by
  measurable maps on a measurable space preserving a probability measure, the coinduced G-action
  with the coinduced measure and the original H-action have equal sofic measure entropy in the
  partition form of R0331 along G/c_j. This assertion holds if and only if H = G or
  ([G : H] = ∞ and ⋂_j H c_j = H) -/
def CoinductionEntropyCriterion : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → Infinite H → UniformExpansion H c →
    (PreservesAllActions G H c ↔ CoinductionCondition H c)

/-- R0532 Finite witnesses and their products with Bernoulli shifts: under the hypotheses of
  R0531, if neither H = G nor both [G : H] = ∞ and ⋂_j H c_j = H, there is a finite transitive
  H-set L with at least two points, on which H ∩ c_k acts trivially for some k, such that the
  uniform measure on L has sofic measure entropy 0 along G/c_j and its coinduced measure has
  sofic measure entropy −∞, and for every finite set B with at least two points the action of H
  on L × B^H by h(ℓ, b) = (hℓ, b(h⁻¹ ·)) with the uniform product measure is essentially free and
  ergodic, has sofic measure entropy log |B| along G/c_j, and its coinduced measure has sofic
  measure entropy −∞ -/
def CoinductionEntropyWitnesses : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → Infinite H → UniformExpansion H c → ¬ CoinductionCondition H c →
    ∃ (L : Type) (_ : Fintype L) (_ : Nontrivial L) (_ : MeasurableSpace L)
      (_ : MeasurableSingletonClass L) (_ : MulAction H L),
      MulAction.IsPretransitive H L ∧ (∃ k, ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) ∧
      partitionEntropy (Γ := H) (fun j => G ⧸ c j) (uniformOn (Set.univ : Set L)) = 0 ∧
      partitionEntropy (Γ := G) (fun j => G ⧸ c j)
        (coinducedSpaceMeasure H (uniformOn (Set.univ : Set L))) = ⊥ ∧
      ∀ (B : Type) [Fintype B] [Nontrivial B] [MeasurableSpace B] [MeasurableSingletonClass B],
        IsEssentiallyFree H (BernoulliProduct H L B) (bernoulliProductMeasure H L B) ∧
        ErgodicSMul H (BernoulliProduct H L B) (bernoulliProductMeasure H L B) ∧
        partitionEntropy (Γ := H) (fun j => G ⧸ c j) (bernoulliProductMeasure H L B) =
          (Real.log (Fintype.card B) : EReal) ∧
        partitionEntropy (Γ := G) (fun j => G ⧸ c j)
          (coinducedSpaceMeasure H (bernoulliProductMeasure H L B)) = ⊥

/-- R0533 Two sufficient conditions for coinduced partition entropy −∞ from finite factors: let
  (c_j) be a descending chain of finite-index normal subgroups of a group G with trivial
  intersection, H ≤ G a subgroup satisfying the expansion hypothesis of R0531 and μ a probability
  measure on a measurable space Z preserved by an action of H by measurable maps. Evaluate the
  finite-partition formula of R0331 for the coinduced action with the coinduced measure along
  G/c_j, also for uncountable G or bounded quotient sizes. If ⋂_j H c_j ≠ H, the value is −∞
  whenever there is an equivariant map p with measurable fibres from Z to a finite H-set on which
  H ∩ c_k acts trivially for some k and p_*μ is not a point mass. For every k with c_k ≤ H, the
  value is −∞ whenever there is an equivariant map p with measurable fibres from Z to a finite
  H-set L on which c_k acts trivially such that |L|^[G : H] > [G : c_k] and p_*μ is uniform -/
def CoinducedEntropyObstruction : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (c : ℕ → Subgroup G),
    IsResidualChain c → UniformExpansion H c →
    (⨅ j, (H ⊔ c j) ≠ H →
      ∀ (Z : Type) [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ]
        (L : Type) [Fintype L] [MulAction H L] (p : Z → L),
        (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
        (∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) → (∀ (h : H) (z : Z), p (h • z) = h • p z) →
        (∃ k, ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) → (∀ ℓ, μ (p ⁻¹' {ℓ}) ≠ 1) →
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) = ⊥) ∧
    (∀ k, c k ≤ H →
      ∀ (Z : Type) [MeasurableSpace Z] [MulAction H Z] (μ : Measure Z) [IsProbabilityMeasure μ]
        (L : Type) [Fintype L] [MulAction H L] (p : Z → L),
        (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
        (∀ ℓ, MeasurableSet (p ⁻¹' {ℓ})) → (∀ (h : H) (z : Z), p (h • z) = h • p z) →
        (∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) →
        Nat.card (G ⧸ c k) < Fintype.card L ^ H.index →
        (∀ ℓ, μ (p ⁻¹' {ℓ}) = ((Fintype.card L : ENNReal))⁻¹) →
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) = ⊥)

/-- R0534 Coinduction from Γ(2) × 1 to SL₃(ℤ) × SL₃(ℤ) drops sofic entropy from 0 to −∞ along
  congruence quotients: let Γ(m) be the principal congruence subgroup of level m of SL₃(ℤ),
  G = SL₃(ℤ) × SL₃(ℤ), H = Γ(2) × 1 and c_j = Γ(3^(j+1)) × Γ(3^(j+1)). Then (c_j) is a descending
  chain of finite-index normal subgroups with trivial intersection, [G : H] = ∞,
  H c_j = SL₃(ℤ) × Γ(3^(j+1)), ⋂_j H c_j = SL₃(ℤ) × 1 ≠ H, the expansion hypothesis of R0531
  holds, and the action of H on SL₃(𝔽₃) by left multiplication via the first coordinate modulo 3
  is transitive and ergodic for the uniform measure, which has sofic measure entropy 0 along G/c_j
  while its coinduced measure has sofic measure entropy −∞ -/
def CongruenceChainCounterexample : Prop :=
  IsResidualChain congruenceChain ∧ congruenceLevelTwo.index = 0 ∧
  (∀ j, congruenceLevelTwo ⊔ congruenceChain j =
    (⊤ : Subgroup SL(3, ℤ)).prod (principalCongruenceSubgroup 3 (3 ^ (j + 1)))) ∧
  ⨅ j, (congruenceLevelTwo ⊔ congruenceChain j) = (⊤ : Subgroup SL(3, ℤ)).prod ⊥ ∧
  (⊤ : Subgroup SL(3, ℤ)).prod ⊥ ≠ congruenceLevelTwo ∧
  UniformExpansion congruenceLevelTwo congruenceChain ∧
  MulAction.IsPretransitive congruenceLevelTwo (SpecialLinearModular 3) ∧
  ErgodicSMul congruenceLevelTwo (SpecialLinearModular 3) (uniformOn Set.univ) ∧
  partitionEntropy (Γ := congruenceLevelTwo) (fun j => (SL(3, ℤ) × SL(3, ℤ)) ⧸ congruenceChain j)
    (uniformOn (Set.univ : Set (SpecialLinearModular 3))) = 0 ∧
  partitionEntropy (Γ := SL(3, ℤ) × SL(3, ℤ)) (fun j => (SL(3, ℤ) × SL(3, ℤ)) ⧸ congruenceChain j)
    (coinducedSpaceMeasure congruenceLevelTwo
      (uniformOn (Set.univ : Set (SpecialLinearModular 3)))) = ⊥

/-- R0535 Coinduction from SL₃(ℤ) × 0 drops sofic entropy from 0 to −∞ along congruence quotients
  modulo powers of 2: let u = I + (2/3)E₁₂ ∈ SL₃(ℤ[1/3]), K the subgroup generated by SL₃(ℤ) and
  u, G = K × ℤ, H = SL₃(ℤ) × 0 and c_j = K_(j+1) × 2^(j+1)ℤ, where K_n is the kernel of reduction
  K → SL₃(ℤ/2^n). Then (c_j) is a descending chain of finite-index normal subgroups with trivial
  intersection, [G : H] = ∞, [G : H c_j] = 2^(j+1), ⋂_j H c_j = K × 0 ≠ H, the expansion
  hypothesis of R0531 holds, and the action of H on SL₃(𝔽₂) by left multiplication via reduction
  modulo 2 is transitive and ergodic for the uniform measure, which has sofic measure entropy 0
  along G/c_j while its coinduced measure has sofic measure entropy −∞ -/
def AwayThreeCounterexample : Prop :=
  IsResidualChain awayThreeChain ∧ awayThreeSubgroup.index = 0 ∧
  (∀ j, (awayThreeSubgroup ⊔ awayThreeChain j).index = 2 ^ (j + 1)) ∧
  ⨅ j, (awayThreeSubgroup ⊔ awayThreeChain j) = (⊤ : Subgroup awayThreeGroup).prod ⊥ ∧
  (⊤ : Subgroup awayThreeGroup).prod ⊥ ≠ awayThreeSubgroup ∧
  UniformExpansion awayThreeSubgroup awayThreeChain ∧
  MulAction.IsPretransitive awayThreeSubgroup (SpecialLinearModular 2) ∧
  ErgodicSMul awayThreeSubgroup (SpecialLinearModular 2) (uniformOn Set.univ) ∧
  partitionEntropy (Γ := awayThreeSubgroup)
    (fun j => (awayThreeGroup × Multiplicative ℤ) ⧸ awayThreeChain j)
    (uniformOn (Set.univ : Set (SpecialLinearModular 2))) = 0 ∧
  partitionEntropy (Γ := awayThreeGroup × Multiplicative ℤ)
    (fun j => (awayThreeGroup × Multiplicative ℤ) ⧸ awayThreeChain j)
    (coinducedSpaceMeasure awayThreeSubgroup
      (uniformOn (Set.univ : Set (SpecialLinearModular 2)))) = ⊥

end B0195
