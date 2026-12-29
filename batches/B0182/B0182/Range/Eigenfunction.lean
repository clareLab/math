module

public import B0182.Range.Isotypic
public import B0182.Range.Criteria
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sub_sq_eq_of_inner_eq {v w : E} (h : inner ℂ w v = inner ℂ w w) :
    ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - ‖w‖ ^ 2 := by
  have h' : RCLike.re (inner ℂ v w) = ‖w‖ ^ 2 := by
    rw [← inner_conj_symm, h, RCLike.conj_re, inner_self_eq_norm_sq]
  rw [norm_sub_sq (𝕜 := ℂ), h']
  ring

theorem cauchySeq_of_inner_eq {v : ℕ → E}
    (h : ∀ n N, n ≤ N → inner ℂ (v N) (v n) = inner ℂ (v N) (v N)) : CauchySeq v := by
  have hsub : ∀ n N, n ≤ N → ‖v n - v N‖ ^ 2 = ‖v n‖ ^ 2 - ‖v N‖ ^ 2 := fun n N hnN =>
    norm_sub_sq_eq_of_inner_eq (h n N hnN)
  have anti : Antitone fun n => ‖v n‖ ^ 2 := fun n N hnN => by
    have := hsub n N hnN
    nlinarith [sq_nonneg ‖v n - v N‖]
  have bdd : BddBelow (Set.range fun n => ‖v n‖ ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have ht := tendsto_atTop_ciInf anti bdd
  have hL : ∀ n, ⨅ n, ‖v n‖ ^ 2 ≤ ‖v n‖ ^ 2 := fun n => ciInf_le bdd n
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  have hlt : ⨅ n, ‖v n‖ ^ 2 < (⨅ n, ‖v n‖ ^ 2) + ε ^ 2 := by
    have := pow_pos hε 2
    linarith
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hlt)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 := hsub N n hn
  have h2 := hL n
  have h3 := hN N le_rfl
  have h4 : ‖v N - v n‖ ^ 2 < ε ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h4

end Hilbert

section Ergodic

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

theorem exists_ae_eq_const_of_isErgodicAction (herg : Statements.IsErgodicAction Γ μ)
    {g : X → ℂ} (hg : Measurable g) (hinv : ∀ γ : Γ, (fun x => g (γ +ᵥ x)) =ᵐ[μ] g) :
    ∃ c : ℂ, g =ᵐ[μ] fun _ => c := by
  have key : ∀ U : Set ℂ, MeasurableSet U → (∀ᵐ x ∂μ, g x ∈ U) ∨ ∀ᵐ x ∂μ, g x ∉ U := by
    intro U hU
    have hsinv : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' (g ⁻¹' U) =ᵐ[μ] g ⁻¹' U := fun γ =>
      (hinv γ).mono fun x hx => by
        change g (γ +ᵥ x) ∈ U ↔ g x ∈ U
        rw [show g (γ +ᵥ x) = g x from hx]
    rcases herg (g ⁻¹' U) (hg hU) hsinv with h0 | h1
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
      simpa using hx
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating MeasurableSet key
  exact ⟨c, hc⟩

end Ergodic

section Selection

theorem exists_forall_mem_of_restrict {α : ℕ → Type*} [∀ n, Finite (α n)]
    (r : ∀ n N, n ≤ N → α N → α n) (hrefl : ∀ n x, r n n le_rfl x = x)
    (htrans : ∀ n l N (h1 : n ≤ l) (h2 : l ≤ N) x, r n l h1 (r l N h2 x) = r n N (h1.trans h2) x)
    (C : ∀ n, Set (α n)) (hC : ∀ n, (C n).Nonempty)
    (hCr : ∀ n N (h : n ≤ N) x, x ∈ C N → r n N h x ∈ C n) :
    ∃ s : ∀ n, α n, ∀ n, s n ∈ C n ∧ ∀ N (h : n ≤ N), r n N h (s N) = s n := by
  let : ∀ n, TopologicalSpace (α n) := fun _ => ⊥
  have : ∀ n, DiscreteTopology (α n) := fun _ => ⟨rfl⟩
  let T : ℕ → Set (∀ n, α n) := fun N =>
    (fun s => s N) ⁻¹' C N ∩ ⋂ n, ⋂ (h : n ≤ N), {s | r n N h (s N) = s n}
  have hcl : ∀ N, IsClosed (T N) := by
    intro N
    refine IsClosed.inter ((isClosed_discrete (C N)).preimage (continuous_apply N)) ?_
    refine isClosed_iInter fun n => isClosed_iInter fun h => ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply N))
      (continuous_apply n)
  have hne : ∀ N, (T N).Nonempty := by
    intro N
    obtain ⟨x, hx⟩ := hC N
    refine ⟨fun n => if h : n ≤ N then r n N h x else (hC n).some, ?_,
      Set.mem_iInter₂.2 fun n h => ?_⟩
    · show (if h : N ≤ N then r N N h x else (hC N).some) ∈ C N
      simp only [le_refl, ↓reduceDIte, hrefl]
      exact hx
    · show r n N h (if h : N ≤ N then r N N h x else (hC N).some) =
        if h : n ≤ N then r n N h x else (hC n).some
      simp only [le_refl, ↓reduceDIte, hrefl, h]
  have hmono : ∀ N, T (N + 1) ⊆ T N := by
    rintro N s ⟨hs1, hs2⟩
    rw [Set.mem_iInter₂] at hs2
    have e : s N = r N (N + 1) (Nat.le_succ N) (s (N + 1)) := (hs2 N (Nat.le_succ N)).symm
    refine ⟨?_, Set.mem_iInter₂.2 fun n h => ?_⟩
    · show s N ∈ C N
      rw [e]
      exact hCr N (N + 1) _ _ hs1
    · show r n N h (s N) = s n
      rw [e, htrans]
      exact hs2 n _
  obtain ⟨s, hs⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hmono hne
      (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hs
  exact ⟨s, fun n => ⟨(hs n).1, fun N h => Set.mem_iInter₂.1 (hs N).2 n h⟩⟩

end Selection

section L2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem memLp_two_of_bound [IsFiniteMeasure μ] {g : X → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

theorem inner_lp_eq_integral (V G : Lp ℂ 2 μ) :
    inner ℂ V G = ∫ x, G x * conj (V x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show inner ℂ (V x) (G x) = G x * conj (V x)
  rw [RCLike.inner_apply, mul_comm]

theorem inner_toLp_left {v : X → ℂ} (hv : MemLp v 2 μ) (G : Lp ℂ 2 μ) :
    inner ℂ (hv.toLp v) G = ∫ x, G x * conj (v x) ∂μ := by
  rw [inner_lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

theorem inner_toLp_right (G : Lp ℂ 2 μ) {v : X → ℂ} (hv : MemLp v 2 μ) :
    inner ℂ G (hv.toLp v) = ∫ x, v x * conj (G x) ∂μ := by
  rw [inner_lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

theorem inner_toLp_toLp {v w : X → ℂ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    inner ℂ (hv.toLp v) (hw.toLp w) = ∫ x, w x * conj (v x) ∂μ := by
  rw [inner_toLp_left]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx]

theorem integral_mul_conj_self_eq (g : X → ℂ) :
    ∫ x, g x * conj (g x) ∂μ = ((∫ x, ‖g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.mul_conj', Complex.ofReal_pow]

theorem norm_sq_lp_eq_integral (G : Lp ℂ 2 μ) : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_lp_eq_integral, integral_mul_conj_self_eq]
  simp

theorem norm_sq_toLp_eq_integral {v : X → ℂ} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [norm_sq_lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

end L2

section Limit

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ] [IsFiniteMeasure μ]

theorem exists_tendsto_isotypicProjection (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (ψ : ∀ n, AddChar (E n) ℂ)
    (hψ : ∀ n N (h : n ≤ N) (y : E n), ψ N (AddSubgroup.inclusion (hE h) y) = ψ n y)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hL : ∀ n, MemLp (isotypicProjection (E n) (ψ n) f) 2 μ) :
    ∃ G : Lp ℂ 2 μ, Tendsto (fun n => (hL n).toLp (isotypicProjection (E n) (ψ n) f)) atTop
        (𝓝 G) ∧
      ∀ N (γ : E N), (fun x => G ((γ : Γ) +ᵥ x)) =ᵐ[μ] fun x => ψ N γ * G x := by
  have hum : ∀ n, Measurable (isotypicProjection (E n) (ψ n) f) := fun n =>
    measurable_isotypicProjection (E n) (ψ n) hf
  have huC : ∀ n x, ‖isotypicProjection (E n) (ψ n) f x‖ ≤ C := fun n =>
    norm_isotypicProjection_le (E n) (ψ n) hC
  have hproj : ∀ n N (h : n ≤ N), isotypicProjection (E N) (ψ N)
      (isotypicProjection (E n) (ψ n) f) = isotypicProjection (E N) (ψ N) f := fun n N h =>
    isotypicProjection_isotypicProjection_of_le (E n) (hE h) (ψ n) (ψ N) (hψ n N h) f
  have hinner : ∀ n N, n ≤ N →
      inner ℂ ((hL N).toLp (isotypicProjection (E N) (ψ N) f))
        ((hL n).toLp (isotypicProjection (E n) (ψ n) f)) =
      inner ℂ ((hL N).toLp (isotypicProjection (E N) (ψ N) f))
        ((hL N).toLp (isotypicProjection (E N) (ψ N) f)) := by
    intro n N h
    rw [inner_toLp_toLp, inner_toLp_toLp]
    have := integral_mul_conj_isotypicProjection (μ := μ) (E N) (ψ N) (hum n) (huC n)
    rw [hproj n N h] at this
    exact this
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_inner_eq hinner)
  refine ⟨G, hG, fun N γ => ?_⟩
  have hT : MeasurePreserving (fun x : X => (γ : Γ) +ᵥ x) μ μ := measurePreserving_vadd _ μ
  have h1 : Tendsto (fun n => Lp.compMeasurePreserving _ hT
      ((hL n).toLp (isotypicProjection (E n) (ψ n) f))) atTop
      (𝓝 (Lp.compMeasurePreserving _ hT G)) :=
    ((Lp.isometry_compMeasurePreserving hT).continuous.tendsto G).comp hG
  have h2 : Tendsto (fun n => ψ N γ • (hL n).toLp (isotypicProjection (E n) (ψ n) f)) atTop
      (𝓝 (ψ N γ • G)) := hG.const_smul _
  have heq : ∀ n, N ≤ n → Lp.compMeasurePreserving _ hT
      ((hL n).toLp (isotypicProjection (E n) (ψ n) f)) =
      ψ N γ • (hL n).toLp (isotypicProjection (E n) (ψ n) f) := by
    intro n hn
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving
      ((hL n).toLp (isotypicProjection (E n) (ψ n) f)) hT,
      Lp.coeFn_smul (ψ N γ) ((hL n).toLp (isotypicProjection (E n) (ψ n) f)),
      hT.quasiMeasurePreserving.ae_eq_comp (hL n).coeFn_toLp, (hL n).coeFn_toLp]
      with x k1 k2 k3 k4
    rw [k1, k2]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at k3 ⊢
    rw [k3, k4]
    have e := isotypicProjection_vadd (E n) (ψ n) f (AddSubgroup.inclusion (hE hn) γ) x
    rw [AddSubgroup.coe_inclusion, hψ N n hn γ] at e
    exact e
  have hGeq : Lp.compMeasurePreserving _ hT G = ψ N γ • G :=
    tendsto_nhds_unique_of_eventuallyEq h1 h2 (eventually_atTop.2 ⟨N, heq⟩)
  have k1 := Lp.coeFn_compMeasurePreserving G hT
  rw [hGeq] at k1
  filter_upwards [k1, Lp.coeFn_smul (ψ N γ) G] with x hx1 hx2
  have := hx1.symm.trans hx2
  simpa using this

end Limit

end B0182
