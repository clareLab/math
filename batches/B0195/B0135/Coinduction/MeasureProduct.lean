module

public import B0135.Coinduction.Restriction
public import B0135.Entropy.Measure

@[expose] public section

namespace B0135

open MulAction Filter MeasureTheory

variable {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [N.Normal] {A : Type*}

theorem ncard_nameOn_mem_eq [Fintype (orbitRel.Quotient H (G ⧸ N))] [N.FiniteIndex]
    (P : Set (H → A)) (φ : G ⧸ N → A) :
    {v | nameOn (Γ := H) φ v ∈ P}.ncard =
      ∑ o, {x | nameOn (orbitCurry H N φ o) x ∈ P}.ncard := by
  have := finite_quotient_subgroupOf H N
  have hpre : orbitEquiv H N ⁻¹' {v | nameOn (Γ := H) φ v ∈ P} =
      {p | p.2 ∈ {x | nameOn (orbitCurry H N φ p.1) x ∈ P}} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, nameOn_orbitEquiv]
  rw [← Set.ncard_preimage_of_injective_subset_range (orbitEquiv H N).injective
    (fun v _ => ⟨(orbitEquiv H N).symm v, (orbitEquiv H N).apply_symm_apply v⟩), hpre]
  exact ncard_setOf_prod (fun o => {x | nameOn (orbitCurry H N φ o) x ∈ P})

theorem frequencyOn_eq_average [Fintype (orbitRel.Quotient H (G ⧸ N))] [N.FiniteIndex]
    (φ : G ⧸ N → A) (W : Finset H) (a : W → A) :
    frequencyOn (Γ := H) φ W a =
      (∑ o, frequencyOn (orbitCurry H N φ o) W a) /
        Fintype.card (orbitRel.Quotient H (G ⧸ N)) := by
  unfold frequencyOn
  rw [ncard_nameOn_mem_eq H N (cylinder W a) φ, card_quotient_eq_mul H N,
    Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  push_cast
  rw [← Finset.sum_div, div_div, mul_comm (Nat.card (H ⧸ N.subgroupOf H) : ℝ)]

theorem orbitUncurry_mem_measureMicrostatesOn [Fintype (orbitRel.Quotient H (G ⧸ N))]
    [N.FiniteIndex] [MeasurableSpace A] (μ : Measure (H → A)) (W : Finset H) (ε : ℝ)
    (Ψ : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → A)
    (hΨ : ∀ o, Ψ o ∈ measureMicrostatesOn (H ⧸ N.subgroupOf H) μ W ε) :
    orbitUncurry H N Ψ ∈ measureMicrostatesOn (Γ := H) (G ⧸ N) μ W ε := by
  simp only [measureMicrostatesOn, Set.mem_ofPred_eq] at hΨ ⊢
  intro a
  rw [frequencyOn_eq_average, orbitCurry_uncurry]
  have hne : (Finset.univ : Finset (orbitRel.Quotient H (G ⧸ N))).Nonempty :=
    ⟨Quotient.mk _ ((1 : G) : G ⧸ N), Finset.mem_univ _⟩
  have hm : (0 : ℝ) < Fintype.card (orbitRel.Quotient H (G ⧸ N)) := by
    have := Finset.card_pos.2 hne
    rw [Finset.card_univ] at this
    exact_mod_cast this
  set t := (μ (cylinder W a)).toReal
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm]
    calc ∑ o, frequencyOn (Ψ o) W a < ∑ _o : orbitRel.Quotient H (G ⧸ N), (ε + t) :=
          Finset.sum_lt_sum_of_nonempty hne fun o _ => by
            have := (abs_sub_lt_iff.1 (hΨ o a)).1
            linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [sub_lt_comm, lt_div_iff₀ hm]
    calc (t - ε) * Fintype.card (orbitRel.Quotient H (G ⧸ N))
        = ∑ _o : orbitRel.Quotient H (G ⧸ N), (t - ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < ∑ o, frequencyOn (Ψ o) W a :=
          Finset.sum_lt_sum_of_nonempty hne fun o _ => by
            have := (abs_sub_lt_iff.1 (hΨ o a)).2
            linarith

variable {c : ℕ → Subgroup G}

theorem relMeasureEntropyOn_subgroupOf_le {A' : Type*} [Finite A] [MeasurableSpace A]
    (hc : IsResidualChain c) (μ : Measure (H → A)) (q : A → A') :
    relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
      relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q := by
  apply relMeasureEntropyOn_le_relMeasureEntropyOn
  intro W ε hε
  refine ⟨W, ε, hε, Eventually.of_forall fun j => ?_⟩
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  show logCard ((fun φ : H ⧸ (c j).subgroupOf H → A => q ∘ φ) ''
      measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal) ≤
    logCard ((fun φ : G ⧸ c j → A => q ∘ φ) ''
      measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε).ncard / (Nat.card (G ⧸ c j) : EReal)
  rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  apply logCard_div_le_of_pow_le hm hn
  have hpow := pow_ncard_le_ncard_image (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f)
    (measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε)
    (orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε)
    (fun Ψ hΨ => ⟨orbitUncurry H (c j) Ψ,
      orbitUncurry_mem_measureMicrostatesOn H (c j) μ W ε Ψ hΨ, orbitCurry_uncurry H (c j) Ψ⟩)
  have himg : (fun Ψ => (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) ∘ Ψ) ''
      (orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε) =
      orbitCurry H (c j) '' ((fun φ : G ⧸ c j → A => q ∘ φ) ''
        measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W ε) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himg, Set.ncard_image_of_injective _ (orbitCurry_injective H (c j))] at hpow
  exact hpow

end B0135
