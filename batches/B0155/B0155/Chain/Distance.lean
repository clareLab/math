module

public import B0155.Chain.Basic

@[expose] public section

namespace B0155

open Matrix Finset Filter Topology

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem totalVariation_nonneg (μ ν : S → ℝ) : 0 ≤ totalVariation μ ν :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

omit [DecidableEq S] in
theorem totalVariation_vecMul_le {K : Matrix S S ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (μ ν : S → ℝ) :
    totalVariation (μ ᵥ* K) (ν ᵥ* K) ≤ totalVariation μ ν := by
  unfold totalVariation
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ j, |(μ ᵥ* K) j - (ν ᵥ* K) j|
      = ∑ j, |∑ i, (μ i - ν i) * K i j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ∑ i, |μ i - ν i| * K i j := by
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hK i j)]
    _ = ∑ i, |μ i - ν i| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, hrow, mul_one]

def IsReversibleRates (q : S → S → ℝ) : Prop :=
  (∀ s s', q s s' = q s' s) ∧ ∀ s s', 0 ≤ q s s'

theorem continuous_totalVariation_transitionMatrix (L : Matrix S S ℝ) (x : S) (ν : S → ℝ) :
    Continuous fun t => totalVariation (transitionMatrix L t x) ν := by
  unfold totalVariation
  refine Continuous.div_const (continuous_finsetSum _ fun s _ => ?_) _
  exact ((continuous_transitionMatrix_apply L x s).sub continuous_const).abs

theorem totalVariation_le_worstCaseDistance (L : Matrix S S ℝ) (t : ℝ) (x : S) :
    totalVariation (transitionMatrix L t x) (fun _ => 1 / (Fintype.card S : ℝ)) ≤
      worstCaseDistance L t :=
  le_ciSup (f := fun x => totalVariation (transitionMatrix L t x)
    (fun _ => 1 / (Fintype.card S : ℝ))) (Set.finite_range _).bddAbove x

theorem worstCaseDistance_nonneg (L : Matrix S S ℝ) (t : ℝ) : 0 ≤ worstCaseDistance L t := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [worstCaseDistance]
  · obtain ⟨x⟩ := hS
    exact (totalVariation_nonneg _ _).trans (totalVariation_le_worstCaseDistance L t x)

theorem worstCaseDistance_le {L : Matrix S S ℝ} {t ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, totalVariation (transitionMatrix L t x) (fun _ => 1 / (Fintype.card S : ℝ)) ≤ ε) :
    worstCaseDistance L t ≤ ε := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simpa [worstCaseDistance] using hε
  · exact ciSup_le h

theorem worstCaseDistance_eq_of_forall {L : Matrix S S ℝ} {t : ℝ} (x₀ : S)
    (h : ∀ x, totalVariation (transitionMatrix L t x) (fun _ => 1 / (Fintype.card S : ℝ)) =
      totalVariation (transitionMatrix L t x₀) (fun _ => 1 / (Fintype.card S : ℝ))) :
    worstCaseDistance L t =
      totalVariation (transitionMatrix L t x₀) (fun _ => 1 / (Fintype.card S : ℝ)) := by
  refine le_antisymm (worstCaseDistance_le (totalVariation_nonneg _ _) fun x => (h x).le) ?_
  exact totalVariation_le_worstCaseDistance L t x₀

theorem worstCaseDistance_antitone {q : S → S → ℝ} (hq : IsReversibleRates q) {s t : ℝ}
    (hst : s ≤ t) :
    worstCaseDistance (generator q) t ≤ worstCaseDistance (generator q) s := by
  refine worstCaseDistance_le (worstCaseDistance_nonneg _ _) fun x => ?_
  have ht : t = s + (t - s) := by ring
  rw [ht, transitionMatrix_add_apply, ←
    const_vecMul_transitionMatrix hq.1 (t - s) (1 / (Fintype.card S : ℝ))]
  refine (totalVariation_vecMul_le (fun i j => transitionMatrix_nonneg (fun a b _ => hq.2 a b)
    (sub_nonneg.2 hst) i j) (sum_transitionMatrix_row q (t - s)) _ _).trans ?_
  exact totalVariation_le_worstCaseDistance _ s x

theorem mixingTime_nonneg (L : Matrix S S ℝ) (ε : ℝ) : 0 ≤ mixingTime L ε := by
  unfold mixingTime
  rcases Set.eq_empty_or_nonempty {t : ℝ | 0 ≤ t ∧ worstCaseDistance L t ≤ ε} with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun t ht => ht.1

theorem mixingTime_le {L : Matrix S S ℝ} {ε T : ℝ} (hT : 0 ≤ T) (h : worstCaseDistance L T ≤ ε) :
    mixingTime L ε ≤ T :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨hT, h⟩

theorem worstCaseDistance_mixingTime_le {q : S → S → ℝ} (hq : IsReversibleRates q) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∃ t, 0 ≤ t ∧ worstCaseDistance (generator q) t ≤ ε) :
    worstCaseDistance (generator q) (mixingTime (generator q) ε) ≤ ε := by
  set T := mixingTime (generator q) ε
  have hT : 0 ≤ T := mixingTime_nonneg _ _
  have hlt : ∀ t, T < t → worstCaseDistance (generator q) t ≤ ε := by
    intro t ht
    obtain ⟨t', ⟨-, ht'ε⟩, ht't⟩ :=
      exists_lt_of_csInf_lt (s := {t : ℝ | 0 ≤ t ∧ worstCaseDistance (generator q) t ≤ ε}) h ht
    exact (worstCaseDistance_antitone hq ht't.le).trans ht'ε
  refine worstCaseDistance_le hε fun x => ?_
  have hc := (continuous_totalVariation_transitionMatrix (generator q) x
    (fun _ => 1 / (Fintype.card S : ℝ))).continuousAt (x := T)
  refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi T))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (totalVariation_le_worstCaseDistance _ t x).trans (hlt t ht)

theorem mixingTime_lt_mixingTime {S' : Type} [Fintype S'] [DecidableEq S'] {qA : S → S → ℝ}
    {qB : S' → S' → ℝ} (hA : IsReversibleRates qA) {T₀ ε : ℝ} (hT₀ : 0 ≤ T₀) (hε : 0 < ε)
    (hlt : ∀ t, T₀ ≤ t → worstCaseDistance (generator qB) t < worstCaseDistance (generator qA) t)
    (hεT₀ : ε < worstCaseDistance (generator qA) T₀)
    (hex : ∃ t, 0 ≤ t ∧ worstCaseDistance (generator qA) t ≤ ε) :
    mixingTime (generator qB) ε < mixingTime (generator qA) ε := by
  set T := mixingTime (generator qA) ε
  have hdT := worstCaseDistance_mixingTime_le hA hε.le hex
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hT₀T : T₀ < T := by
    by_contra hc
    exact absurd ((worstCaseDistance_antitone hA (not_lt.1 hc)).trans hdT) (not_le.2 hεT₀)
  have hB : ∀ x, totalVariation (transitionMatrix (generator qB) T x)
      (fun _ => 1 / (Fintype.card S' : ℝ)) < ε := fun x =>
    ((totalVariation_le_worstCaseDistance _ T x).trans_lt (hlt T hT₀T.le)).trans_le hdT
  have hev : ∀ᶠ t in 𝓝 T, ∀ x, totalVariation (transitionMatrix (generator qB) t x)
      (fun _ => 1 / (Fintype.card S' : ℝ)) < ε :=
    Filter.eventually_all.2 fun x =>
      ((continuous_totalVariation_transitionMatrix _ x _).tendsto T).eventually (gt_mem_nhds (hB x))
  obtain ⟨t, ht, htI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hT₀T)).exists
  have ht0 : 0 ≤ t := hT₀.trans htI.1.le
  exact (mixingTime_le ht0 (worstCaseDistance_le hε.le fun x => (ht x).le)).trans_lt htI.2

end

end B0155
