module

public import B0039.Action.Limit

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

theorem condEntropy_nonneg {V : Type*} [Fintype V] {μ : V × V → ℝ} (hμ : ∀ p, 0 ≤ μ p) :
    0 ≤ condEntropy μ := by
  unfold condEntropy
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact le_rfl
  · have hS : 0 ≤ ∑ y', μ (x, y') := Finset.sum_nonneg fun y' _ => hμ _
    have hS' : 0 < ∑ y', μ (x, y') := lt_of_le_of_ne hS (Ne.symm h)
    have h1 : μ (x, y) ≤ ∑ y', μ (x, y') :=
      Finset.single_le_sum (f := fun y' => μ (x, y')) (fun y' _ => hμ _) (Finset.mem_univ y)
    have h2 : 0 ≤ Real.negMulLog (μ (x, y) / ∑ y', μ (x, y')) :=
      Real.negMulLog_nonneg (div_nonneg (hμ _) hS) ((div_le_one hS').2 h1)
    have := Real.log_pos one_lt_two
    positivity

theorem entropyEnergyComparison_mono {C C' : ℝ} (h : EntropyEnergyComparison C) (hC : C ≤ C') :
    EntropyEnergyComparison C' := by
  intro V _ μ α β hμ hα hβ hen
  refine (h V μ α β hμ hα hβ hen).trans ?_
  have h1 : 0 ≤ condEntropy (fun p => (α p + α p.swap) / 2) :=
    condEntropy_nonneg fun p => by have := hα.1 p; have := hα.1 p.swap; positivity
  have h2 : 0 ≤ (1 + β) * (1 + condEntropy (fun p => (α p + α p.swap) / 2)) := by positivity
  nlinarith

theorem soficGaussianAction_of_entropyEnergyComparison {C : ℝ} (hCpos : 0 < C)
    (hC : EntropyEnergyComparison C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
          (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          Summable (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) ∧
          ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K := by
  set C' := max C (1 / 4) with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le hCpos (le_max_left _ _)
  have hC'c : EntropyEnergyComparison C' := entropyEnergyComparison_mono hC (le_max_left _ _)
  refine ⟨4 * C', by linarith [le_max_right C (1 / 4)], ?_⟩
  intro Γ _ _ hΓ ι _ s c hgen hc1 hsum hsum'
  exact sofic_action_of_entropyEnergyComparison hC'pos hC'c Γ hΓ ι s c hgen hc1 hsum hsum'

theorem finite_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) (R : ℝ) :
    {g : Γ | dist o (ρ g o) ≤ R}.Finite := by
  classical
  by_contra hinf
  have hR : 0 ≤ (2 : ℝ) ^ (-K * R ^ 2) := (Real.rpow_pos_of_pos two_pos _).le
  have hRpos : 0 < (2 : ℝ) ^ (-K * R ^ 2) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ K / (2 : ℝ) ^ (-K * R ^ 2))
  obtain ⟨F, hF, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h1 : ∀ g ∈ F, (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    intro g hg
    have hg' : dist o (ρ g o) ≤ R := hF hg
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h0 := dist_nonneg (x := o) (y := ρ g o)
    have h2 : dist o (ρ g o) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hg' 2
    nlinarith
  have h2 : (n : ℝ) * (2 : ℝ) ^ (-K * R ^ 2) ≤ ∑ g ∈ F, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    have := Finset.sum_le_sum h1
    rwa [Finset.sum_const, hFcard, nsmul_eq_mul] at this
  have h3 : ∑ g ∈ F, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤
      ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) :=
    hsum.sum_le_tsum F fun g _ => (Real.rpow_pos_of_pos two_pos _).le
  have h4 : (2 : ℝ) ^ K / (2 : ℝ) ^ (-K * R ^ 2) * (2 : ℝ) ^ (-K * R ^ 2) = (2 : ℝ) ^ K :=
    div_mul_cancel₀ _ hRpos.ne'
  have h5 := mul_lt_mul_of_pos_right hn hRpos
  rw [h4] at h5
  linarith

theorem metricallyProper_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) :
    MetricallyProper ρ := by
  intro x R
  refine (finite_of_gaussian ρ o hK hsum hbound (R + 2 * dist o x)).subset fun g hg => ?_
  have hg' : dist x (ρ g x) ≤ R := hg
  show dist o (ρ g o) ≤ R + 2 * dist o x
  have h1 := dist_triangle4 o x (ρ g x) (ρ g o)
  have h2 : dist (ρ g x) (ρ g o) = dist x o := (ρ g).dist_eq x o
  rw [h2, dist_comm x o] at h1
  linarith

theorem two_rpow_one_sub_three_add (n : ℕ) :
    (2 : ℝ) ^ (1 - (3 + (n : ℝ))) = 1 / 4 * (1 / 2) ^ n := by
  rw [show (1 : ℝ) - (3 + n) = -(2 + n) by ring, Real.rpow_neg two_pos.le, Real.rpow_add two_pos,
    Real.rpow_natCast, Real.rpow_two, one_div, one_div, inv_pow, ← mul_inv]
  norm_num

theorem exists_geometric_weights {Γ : Type} [Countable Γ] :
    ∃ c : Γ → ℝ, (∀ g, 1 ≤ c g) ∧ Summable (fun g => (2 : ℝ) ^ (1 - c g)) ∧
      ∑' g, (2 : ℝ) ^ (1 - c g) ≤ 1 / 2 := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Γ
  have hgeo : Summable fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨fun g => 3 + (e g : ℝ), fun g => by have := Nat.cast_nonneg (α := ℝ) (e g); linarith,
    ?_, ?_⟩
  · simp only [two_rpow_one_sub_three_add]
    exact hgeo.comp_injective he
  · simp only [two_rpow_one_sub_three_add]
    have htot : ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ n = 1 / 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hF : ∀ F : Finset Γ, ∑ g ∈ F, (1 / 4 : ℝ) * (1 / 2) ^ (e g) ≤
        ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ n := by
      intro F
      rw [← Finset.sum_image (f := fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n)
        fun x _ y _ h => he h]
      exact hgeo.sum_le_tsum _ fun n _ => by positivity
    exact le_of_le_of_eq ((hgeo.comp_injective he).tsum_le_of_sum_le hF) htot

theorem soficProperAction_of_entropyEnergyComparison {C : ℝ} (hCpos : 0 < C)
    (hC : EntropyEnergyComparison C)
    (Γ : Type) [Group Γ] [Countable Γ] (hΓ : IsSofic Γ) :
    ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (_o : X),
      MetricallyProper ρ := by
  obtain ⟨K, hK, hA⟩ := soficGaussianAction_of_entropyEnergyComparison hCpos hC
  obtain ⟨c, hc1, hcs, hct⟩ := exists_geometric_weights (Γ := Γ)
  have hgen : Subgroup.closure (Set.range (id : Γ → Γ)) = ⊤ := by
    rw [Set.range_id, Subgroup.closure_univ]
  obtain ⟨X, hX, ρ, o, -, hsum, hbound⟩ := hA Γ hΓ Γ id c hgen hc1 hcs hct
  exact ⟨X, hX, ρ, o, metricallyProper_of_gaussian ρ o (by linarith) hsum hbound⟩

theorem finite_or_not_sofic_of_entropyEnergyComparison {C : ℝ} (hCpos : 0 < C)
    (hC : EntropyEnergyComparison C)
    (Γ : Type) [Group Γ] [Countable Γ] (hFP : HadamardFixedPointProperty Γ) :
    Finite Γ ∨ ¬ IsSofic Γ := by
  by_cases hΓ : IsSofic Γ
  · obtain ⟨X, -, ρ, o, hprop⟩ := soficProperAction_of_entropyEnergyComparison hCpos hC Γ hΓ
    have : Nonempty X := ⟨o⟩
    obtain ⟨p, hp⟩ := hFP X ρ
    left
    have hfin := hprop o (2 * dist o p)
    have huniv : {g : Γ | dist o (ρ g o) ≤ 2 * dist o p} = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1 := dist_triangle o p (ρ g o)
      have h2 : dist p (ρ g o) = dist p o := by
        calc dist p (ρ g o) = dist (ρ g p) (ρ g o) := by rw [hp g]
          _ = dist p o := (ρ g).dist_eq p o
      rw [h2, dist_comm p o] at h1
      linarith
    rw [huniv] at hfin
    exact Set.finite_univ_iff.1 hfin
  · exact Or.inr hΓ

end

end B0039
