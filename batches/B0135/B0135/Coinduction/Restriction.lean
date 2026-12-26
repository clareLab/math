module

public import B0135.Coinduction.Orbits
public import B0135.Entropy.Counting

@[expose] public section

namespace B0135

open MulAction Filter Topology

variable {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [N.Normal] {A : Type*}

noncomputable def orbitCurry (φ : G ⧸ N → A) :
    orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A :=
  fun o x => φ (orbitEquiv H N (o, x))

noncomputable def orbitUncurry (Φ : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A) :
    G ⧸ N → A :=
  fun v => Φ ((orbitEquiv H N).symm v).1 ((orbitEquiv H N).symm v).2

theorem orbitCurry_uncurry (Φ : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A) :
    orbitCurry H N (orbitUncurry H N Φ) = Φ := by
  funext o x
  simp [orbitCurry, orbitUncurry]

theorem orbitCurry_injective : Function.Injective (orbitCurry H N (A := A)) := by
  intro φ φ' h
  funext v
  have := congrFun (congrFun h ((orbitEquiv H N).symm v).1) ((orbitEquiv H N).symm v).2
  simpa [orbitCurry] using this

theorem nameOn_orbitEquiv (φ : G ⧸ N → A)
    (p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H)) :
    nameOn (Γ := H) φ (orbitEquiv H N p) = nameOn (orbitCurry H N φ p.1) p.2 :=
  nameOn_orbitPoint H N φ p.1 p.2

theorem preimage_forbiddenPoints (X : Set (H → A)) (W : Finset H) (φ : G ⧸ N → A) :
    orbitEquiv H N ⁻¹' forbiddenPoints (Γ := H) X W φ =
      {p | p.2 ∈ forbiddenPoints X W (orbitCurry H N φ p.1)} := by
  ext p
  simp only [Set.mem_preimage, forbiddenPoints, Set.mem_ofPred_eq, nameOn_orbitEquiv]

theorem ncard_forbiddenPoints_eq [Fintype (orbitRel.Quotient H (G ⧸ N))] [N.FiniteIndex]
    (X : Set (H → A)) (W : Finset H) (φ : G ⧸ N → A) :
    (forbiddenPoints (Γ := H) X W φ).ncard =
      ∑ o, (forbiddenPoints X W (orbitCurry H N φ o)).ncard := by
  have := finite_quotient_subgroupOf H N
  rw [← Set.ncard_preimage_of_injective_subset_range (orbitEquiv H N).injective
    (fun v _ => ⟨(orbitEquiv H N).symm v, (orbitEquiv H N).apply_symm_apply v⟩),
    preimage_forbiddenPoints]
  exact ncard_setOf_prod (fun o => forbiddenPoints X W (orbitCurry H N φ o))

theorem image_orbitCurry_topMicrostatesOn [Fintype (orbitRel.Quotient H (G ⧸ N))]
    [N.FiniteIndex] (X : Set (H → A)) (W : Finset H) (δ : ℝ) :
    orbitCurry H N '' topMicrostatesOn (Γ := H) (G ⧸ N) X W δ =
      {Φ | ((∑ o, (forbiddenPoints X W (Φ o)).ncard : ℕ) : ℝ) ≤ δ * Nat.card (G ⧸ N)} := by
  ext Φ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    simp only [topMicrostatesOn, Set.mem_ofPred_eq] at hφ ⊢
    rwa [← ncard_forbiddenPoints_eq]
  · intro hΦ
    refine ⟨orbitUncurry H N Φ, ?_, orbitCurry_uncurry H N Φ⟩
    simp only [topMicrostatesOn, Set.mem_ofPred_eq] at hΦ ⊢
    rwa [ncard_forbiddenPoints_eq, orbitCurry_uncurry]

theorem ncard_topMicrostatesOn_eq [Fintype (orbitRel.Quotient H (G ⧸ N))] [N.FiniteIndex]
    (X : Set (H → A)) (W : Finset H) (δ : ℝ) :
    (topMicrostatesOn (Γ := H) (G ⧸ N) X W δ).ncard =
      {Φ : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A |
        ((∑ o, (forbiddenPoints X W (Φ o)).ncard : ℕ) : ℝ) ≤ δ * Nat.card (G ⧸ N)}.ncard := by
  rw [← image_orbitCurry_topMicrostatesOn, Set.ncard_image_of_injective _
    (orbitCurry_injective H N)]

theorem pow_ncard_topMicrostatesOn_le [Fintype (orbitRel.Quotient H (G ⧸ N))] [N.FiniteIndex]
    [Finite A] (X : Set (H → A)) (W : Finset H) (δ : ℝ) :
    (topMicrostatesOn (H ⧸ N.subgroupOf H) X W δ).ncard ^
        Fintype.card (orbitRel.Quotient H (G ⧸ N)) ≤
      (topMicrostatesOn (Γ := H) (G ⧸ N) X W δ).ncard := by
  have := finite_quotient_subgroupOf H N
  rw [ncard_topMicrostatesOn_eq]
  have := pow_ncard_le_ncard_image id (topMicrostatesOn (H ⧸ N.subgroupOf H) X W δ)
    {Φ : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A |
        ((∑ o, (forbiddenPoints X W (Φ o)).ncard : ℕ) : ℝ) ≤ δ * Nat.card (G ⧸ N)}
    (fun Ψ hΨ => by
      simp only [topMicrostatesOn, Set.mem_ofPred_eq] at hΨ ⊢
      rw [card_quotient_eq_mul H N, Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
      push_cast
      calc (∑ o, ((forbiddenPoints X W (Ψ o)).ncard : ℝ))
          ≤ ∑ _o : orbitRel.Quotient H (G ⧸ N), δ * Nat.card (H ⧸ N.subgroupOf H) :=
            Finset.sum_le_sum fun o _ => hΨ o
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  simpa [Set.image_id, Set.image_id', Function.id_comp] using this

end B0135
