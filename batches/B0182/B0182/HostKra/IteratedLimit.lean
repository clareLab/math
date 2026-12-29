module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0182

open Filter Topology

section DoubleSequence

variable {α : Type*} [PseudoMetricSpace α]

theorem exists_forall_dist_lt_of_cauchySeq_prod {f : ℕ → ℕ → α}
    (hf : CauchySeq fun p : ℕ × ℕ => f p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ n m n' m', K ≤ n → K ≤ m → K ≤ n' → K ≤ m' → dist (f n m) (f n' m') < ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
  refine ⟨max N.1 N.2, fun n m n' m' hn hm hn' hm' => ?_⟩
  exact hN (n, m) (Prod.le_def.2 ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)
    (n', m') (Prod.le_def.2 ⟨(le_max_left _ _).trans hn', (le_max_right _ _).trans hm'⟩)

theorem cauchySeq_prod_of_forall_dist_lt {f : ℕ → ℕ → α}
    (h₁ : ∀ ε > 0, ∃ K, ∀ n n' m, K ≤ n → K ≤ n' → K ≤ m → dist (f n m) (f n' m) < ε)
    (h₂ : ∀ ε > 0, ∃ K, ∀ n m m', K ≤ n → K ≤ m → K ≤ m' → dist (f n m) (f n m') < ε) :
    CauchySeq fun p : ℕ × ℕ => f p.1 p.2 := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨K₁, hK₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨(max K₁ K₂, max K₁ K₂), fun p hp q hq => ?_⟩
  rw [ge_iff_le, Prod.le_def] at hp hq
  have a₁ := hK₁ p.1 q.1 p.2 ((le_max_left _ _).trans hp.1) ((le_max_left _ _).trans hq.1)
    ((le_max_left _ _).trans hp.2)
  have a₂ := hK₂ q.1 p.2 q.2 ((le_max_right _ _).trans hq.1) ((le_max_right _ _).trans hp.2)
    ((le_max_right _ _).trans hq.2)
  calc dist (f p.1 p.2) (f q.1 q.2)
      ≤ dist (f p.1 p.2) (f q.1 p.2) + dist (f q.1 p.2) (f q.1 q.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add a₁ a₂
    _ = ε := add_halves ε

theorem cauchySeq_prod_of_cauchySeq {f : ℕ → ℕ → α} (h₁ : ∀ m, CauchySeq fun n => f n m)
    (h₂ : ∀ ε > 0, ∃ K, ∀ n m m', K ≤ n → K ≤ m → K ≤ m' → dist (f n m) (f n m') < ε) :
    CauchySeq fun p : ℕ × ℕ => f p.1 p.2 := by
  refine cauchySeq_prod_of_forall_dist_lt (fun ε hε => ?_) h₂
  obtain ⟨K₂, hK₂⟩ := h₂ (ε / 3) (by positivity)
  obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.1 (h₁ K₂) (ε / 3) (by positivity)
  refine ⟨max K₁ K₂, fun n n' m hn hn' hm => ?_⟩
  have b₁ : dist (f n m) (f n K₂) < ε / 3 :=
    hK₂ n m K₂ ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hm) le_rfl
  have b₂ : dist (f n K₂) (f n' K₂) < ε / 3 :=
    hK₁ n ((le_max_left _ _).trans hn) n' ((le_max_left _ _).trans hn')
  have b₃ : dist (f n' K₂) (f n' m) < ε / 3 :=
    hK₂ n' K₂ m ((le_max_right _ _).trans hn') le_rfl ((le_max_right _ _).trans hm)
  calc dist (f n m) (f n' m)
      ≤ dist (f n m) (f n K₂) + dist (f n K₂) (f n' K₂) + dist (f n' K₂) (f n' m) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add b₁ b₂) b₃
    _ = ε := by ring

theorem forall_dist_lt_of_sq_le {f g₁ g₂ : ℕ → ℕ → α}
    (h₁ : CauchySeq fun p : ℕ × ℕ => g₁ p.1 p.2) (h₂ : CauchySeq fun p : ℕ × ℕ => g₂ p.1 p.2)
    (h : ∀ n n' m, n ≤ n' →
      dist (f n m) (f n' m) ^ 2 ≤ dist (g₁ n m) (g₁ n' m) * dist (g₂ n m) (g₂ n' m)) :
    ∀ ε > 0, ∃ K, ∀ n n' m, K ≤ n → K ≤ n' → K ≤ m → dist (f n m) (f n' m) < ε := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_forall_dist_lt_of_cauchySeq_prod h₁ hε
  obtain ⟨K₂, hK₂⟩ := exists_forall_dist_lt_of_cauchySeq_prod h₂ hε
  refine ⟨max K₁ K₂, fun n n' m hn hn' hm => ?_⟩
  have key : ∀ a b, max K₁ K₂ ≤ a → max K₁ K₂ ≤ b → a ≤ b → dist (f a m) (f b m) < ε := by
    intro a b ha hb hab
    have c₁ := hK₁ a m b m (le_of_max_le_left ha) (le_of_max_le_left hm) (le_of_max_le_left hb)
      (le_of_max_le_left hm)
    have c₂ := hK₂ a m b m (le_of_max_le_right ha) (le_of_max_le_right hm)
      (le_of_max_le_right hb) (le_of_max_le_right hm)
    have hsq : dist (f a m) (f b m) ^ 2 < ε ^ 2 :=
      (h a b m hab).trans_lt (by rw [sq]; exact mul_lt_mul'' c₁ c₂ dist_nonneg dist_nonneg)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  rcases le_total n n' with hle | hle
  · exact key n n' hn hn' hle
  · rw [dist_comm]
    exact key n' n hn' hn hle

theorem tendsto_of_tendsto_prod {u : ℕ × ℕ → α} {L : α} {r : ℕ → α}
    (h : Tendsto u atTop (𝓝 L)) (hr : ∀ n, Tendsto (fun m => u (n, m)) atTop (𝓝 (r n))) :
    Tendsto r atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  refine ⟨N.1, fun n hn => ?_⟩
  have hle : dist (r n) L ≤ ε / 2 := by
    refine le_of_tendsto ((hr n).dist tendsto_const_nhds)
      (eventually_atTop.2 ⟨N.2, fun m hm => ?_⟩)
    exact (hN (n, m) (Prod.le_def.2 ⟨hn, hm⟩)).le
  linarith

theorem tendsto_comp_swap {u : ℕ × ℕ → α} {L : α} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun p : ℕ × ℕ => u p.swap) atTop (𝓝 L) := by
  have hs : Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b.swap, fun a ha =>
      Prod.le_def.2 ⟨(Prod.le_def.1 ha).2, (Prod.le_def.1 ha).1⟩⟩
  exact h.comp hs

end DoubleSequence

theorem cauchySeq_prod_of_antitone {f : ℕ → ℕ → ℝ} (h₁ : ∀ m, Antitone fun n => f n m)
    (h₂ : ∀ n, Antitone (f n)) (h₀ : ∀ n m, 0 ≤ f n m) :
    CauchySeq fun p : ℕ × ℕ => f p.1 p.2 := by
  have hanti : Antitone fun p : ℕ × ℕ => f p.1 p.2 := fun p q hpq =>
    (h₁ q.2 (Prod.le_def.1 hpq).1).trans (h₂ p.1 (Prod.le_def.1 hpq).2)
  exact (tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨p, rfl⟩; exact h₀ _ _⟩).cauchySeq

theorem cauchySeq_of_antitone {f : ℕ → ℝ} (h : Antitone f) (h₀ : ∀ n, 0 ≤ f n) :
    CauchySeq f :=
  (tendsto_atTop_ciInf h ⟨0, by rintro _ ⟨n, rfl⟩; exact h₀ _⟩).cauchySeq

theorem cauchySeq_ofReal {β : Type*} [Nonempty β] [SemilatticeSup β] {f : β → ℝ}
    (h : CauchySeq f) : CauchySeq fun b => (f b : ℂ) :=
  Complex.isometry_ofReal.uniformContinuous.comp_cauchySeq h

theorem tendsto_expect_of_tendsto {ι β : Type*} [Fintype ι] {l : Filter β} {F : ι → β → ℂ}
    {r : ι → ℂ} (h : ∀ i, Tendsto (F i) l (𝓝 (r i))) :
    Tendsto (fun b => Finset.univ.expect fun i => F i b) l (𝓝 (Finset.univ.expect r)) := by
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun i _ => h i).div_const _

end B0182
