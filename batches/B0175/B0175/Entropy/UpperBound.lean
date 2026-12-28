module

public import B0175.Entropy.FiniteType
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace B0175

open Real Filter Topology

theorem log_natCast_div_le {m n : ℕ} {B : ℝ} (hB : 0 < B) (hm : (m : ℝ) ≤ B) :
    ENNReal.log (m : ENNReal) / (n : EReal) ≤ ((Real.log B / n : ℝ) : EReal) := by
  have h1 : ENNReal.log (m : ENNReal) ≤ (Real.log B : EReal) := by
    rw [← ENNReal.log_ofReal_of_pos hB]
    refine ENNReal.log_monotone ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hm
  rw [EReal.coe_div, ← EReal.coe_natCast]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n)) h1

theorem le_of_le_tendsto_halving {s : EReal} {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hs : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → s ≤ (f δ : EReal)) : s ≤ (f 0 : EReal) := by
  have hδ : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hlim : Tendsto (fun m : ℕ => (f (1 / ((m : ℝ) + 1) / 2) : EReal)) atTop
      (𝓝 (f 0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hf.tendsto.comp hδ)
  refine ge_of_tendsto' hlim fun m => hs _ (by positivity) ?_
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  linarith

variable {G : Type*} [Group G]

variable {ι A : Type*} [AddCommGroup A] {B : ι → Type*} [∀ i, AddCommGroup (B i)]
  (proj : ∀ i, A →+ B i) (L : ι → Subgroup G) (W₀ : ∀ i, Finset (L i))
  (P : ∀ i, AddSubgroup (W₀ i → B i))

theorem one_le_card_windowMicrostates [∀ i, Finite (B i)] (N : Subgroup G) [N.FiniteIndex]
    (i : ι) : (1 : ℝ) ≤ Nat.card (windowMicrostates N (L i) (W₀ i) (P i)) := by
  have h0 : (0 : G ⧸ N → B i) ∈ windowMicrostates N (L i) (W₀ i) (P i) := by
    simp only [windowMicrostates, Set.mem_ofPred_eq]
    intro v
    exact zero_mem _
  have : Nonempty (windowMicrostates N (L i) (W₀ i) (P i)) := ⟨⟨0, h0⟩⟩
  exact Nat.one_le_cast.mpr Nat.card_pos

theorem soficTopologicalEntropy_le_sum [Fintype ι] [Fintype A] [∀ i, Fintype (B i)]
    (hproj : ∀ a, (∀ i, proj i a = 0) → a = 0) {X : Set (G → A)}
    (hX : ∀ x ∈ X, ∀ i,
      (fun g => proj i (x g)) ∈ coinduced (L i) (finiteTypeSubshift (L i) (W₀ i) (P i)))
    (c : ℕ → Subgroup G) (hc : ∀ j, (c j).FiniteIndex) (γ : ι → ℝ)
    (hγ : ∀ i, Tendsto (fun j => Real.log (Nat.card (windowMicrostates (c j) (L i) (W₀ i) (P i)))
      / (c j).index) atTop (𝓝 (γ i))) :
    soficTopologicalEntropy X c ≤ ((∑ i, γ i : ℝ) : EReal) := by
  classical
  let W : Finset G := Finset.univ.biUnion fun i => (W₀ i).image fun w : L i => (w : G)
  have hW : ∀ i, ∀ w ∈ W₀ i, ((w : L i) : G) ∈ W := fun i w hw =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩
  have hQ : ∀ i, Finite ((W₀ i → B i) ⧸ P i) := fun i =>
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (P i))
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (Nat.card (∀ i, (W₀ i → B i) ⧸ P i) : ℝ) = q := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [← hq]
    have : Nonempty (∀ i, (W₀ i → B i) ⧸ P i) := ⟨0⟩
    exact Nat.one_le_cast.mpr Nat.card_pos
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  let f : ℝ → ℝ := fun δ => binEntropy δ + δ * Real.log q + ∑ i, γ i
  have hf : ContinuousAt f 0 :=
    ((binEntropy_continuous.add (continuous_id.mul continuous_const)).add
      continuous_const).continuousAt
  have hf0 : f 0 = ∑ i, γ i := by simp [f]
  rw [← hf0]
  refine le_of_le_tendsto_halving hf fun δ hδ0 hδ => ?_
  unfold soficTopologicalEntropy
  refine (iInf_le _ W).trans ((iInf_le _ δ).trans ((iInf_le _ hδ0).trans ?_))
  let r : ℕ → ℝ := fun j => binEntropy δ + δ * Real.log q +
    ∑ i, Real.log (Nat.card (windowMicrostates (c j) (L i) (W₀ i) (P i))) / (c j).index
  have hr : Tendsto r atTop (𝓝 (f δ)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => hγ i)
  have hrE : Tendsto (fun j => (r j : EReal)) atTop (𝓝 (f δ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hr
  rw [← hrE.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  have := hc j
  have hn : (0 : ℝ) < (c j).index := by
    exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := c j))
  have hwin := fun i => one_le_card_windowMicrostates L W₀ P (c j) i
  have hprod : 0 < ∏ i, (Nat.card (windowMicrostates (c j) (L i) (W₀ i) (P i)) : ℝ) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (hwin i)
  have hbound := card_topologicalMicrostates_le proj L W₀ P (c j) hproj hX hW hδ0 hδ
  rw [hq] at hbound
  have hqpow : 0 < q ^ ⌊δ * ((c j).index : ℝ)⌋₊ := pow_pos (lt_of_lt_of_le one_pos hq1) _
  have hE : 0 < exp (((c j).index : ℝ) * binEntropy δ) * q ^ ⌊δ * ((c j).index : ℝ)⌋₊ :=
    mul_pos (exp_pos _) hqpow
  refine (log_natCast_div_le (mul_pos hE hprod) hbound).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [Real.log_mul hE.ne' hprod.ne', Real.log_mul (exp_pos _).ne' hqpow.ne', Real.log_exp,
    Real.log_pow, Real.log_prod (fun i _ => (lt_of_lt_of_le one_pos (hwin i)).ne'),
    add_div, add_div, Finset.sum_div]
  have hfl : (⌊δ * ((c j).index : ℝ)⌋₊ : ℝ) ≤ δ * (c j).index := Nat.floor_le (by positivity)
  have h1 : ((c j).index : ℝ) * binEntropy δ / (c j).index = binEntropy δ :=
    mul_div_cancel_left₀ _ hn.ne'
  have h2 : (⌊δ * ((c j).index : ℝ)⌋₊ : ℝ) * Real.log q / (c j).index ≤ δ * Real.log q := by
    rw [div_le_iff₀ hn]
    nlinarith
  simp only [r]
  linarith

end B0175
