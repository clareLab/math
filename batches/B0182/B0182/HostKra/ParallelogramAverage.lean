module

public import B0182.HostKra.Projection
public import B0182.HostKra.IteratedLimit

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]

noncomputable def parallelogramAverage (μ : Measure X) (H K : AddSubgroup Γ) [Fintype H]
    [Fintype K] (a b c d : X → ℂ) : ℂ :=
  𝔼 h : H, 𝔼 k : K, ∫ x, a x * b ((k : Γ) +ᵥ x) * c ((h : Γ) +ᵥ x) *
    d (((h : Γ) + k) +ᵥ x) ∂μ

variable (μ : Measure X) (H K : AddSubgroup Γ) [Fintype H] [Fintype K]

theorem parallelogramAverage_comm (a b c d : X → ℂ) :
    parallelogramAverage μ H K a b c d = parallelogramAverage μ K H a c b d := by
  unfold parallelogramAverage
  rw [expect_comm]
  refine expect_congr rfl fun k _ => expect_congr rfl fun h _ =>
    integral_congr_ae (ae_of_all _ fun x => ?_)
  show a x * b ((k : Γ) +ᵥ x) * c ((h : Γ) +ᵥ x) * d (((h : Γ) + k) +ᵥ x) =
    a x * c ((h : Γ) +ᵥ x) * b ((k : Γ) +ᵥ x) * d (((k : Γ) + h) +ᵥ x)
  rw [add_comm (h : Γ)]
  ring

variable [MeasurableConstVAdd Γ X] [IsFiniteMeasure μ]

theorem parallelogramAverage_eq_expect {a b c d : X → ℂ} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) (ha1 : ∀ x, ‖a x‖ ≤ 1)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hc1 : ∀ x, ‖c x‖ ≤ 1) (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    parallelogramAverage μ H K a b c d = 𝔼 k : K, ∫ x, a x * b ((k : Γ) +ᵥ x) *
      orbitAverage H (fun y => c y * d ((k : Γ) +ᵥ y)) x ∂μ := by
  unfold parallelogramAverage
  rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  have hi : ∀ h : H, Integrable (fun x => a x * b ((k : Γ) +ᵥ x) * c ((h : Γ) +ᵥ x) *
      d (((h : Γ) + k) +ᵥ x)) μ := fun h =>
    integrable_of_bound (((ha.mul (hb.comp (measurable_const_vadd _))).mul
      (hc.comp (measurable_const_vadd _))).mul (hd.comp (measurable_const_vadd _))) (C := 1)
      fun x => by
        simp only [norm_mul]
        exact mul_le_one_of_le_one (mul_le_one_of_le_one
          (mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hb1 _))
          (norm_nonneg _) (hc1 _)) (norm_nonneg _) (hd1 _)
  rw [← integral_expect _ _ fun h _ => hi h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [orbitAverage, mul_expect, vadd_vadd]
  refine expect_congr rfl fun h _ => ?_
  rw [add_comm (k : Γ)]
  ring

theorem parallelogramAverage_sub_eq (H' : AddSubgroup Γ) [Fintype H'] {a b c d : X → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hc1 : ∀ x, ‖c x‖ ≤ 1)
    (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    parallelogramAverage μ H K a b c d - parallelogramAverage μ H' K a b c d =
      𝔼 k : K, ∫ x, a x * b ((k : Γ) +ᵥ x) *
        (orbitAverage H (fun y => c y * d ((k : Γ) +ᵥ y)) x -
          orbitAverage H' (fun y => c y * d ((k : Γ) +ᵥ y)) x) ∂μ := by
  rw [parallelogramAverage_eq_expect μ H K ha hb hc hd ha1 hb1 hc1 hd1,
    parallelogramAverage_eq_expect μ H' K ha hb hc hd ha1 hb1 hc1 hd1, ← expect_sub_distrib]
  refine expect_congr rfl fun k _ => ?_
  have hcd : Measurable fun y => c y * d ((k : Γ) +ᵥ y) :=
    hc.mul (hd.comp (measurable_const_vadd _))
  have hcd1 : ∀ y, ‖c y * d ((k : Γ) +ᵥ y)‖ ≤ 1 := fun y => by
    rw [norm_mul]
    exact mul_le_one_of_le_one (hc1 _) (norm_nonneg _) (hd1 _)
  have hi : ∀ (L : AddSubgroup Γ) [Fintype L], Integrable (fun x => a x * b ((k : Γ) +ᵥ x) *
      orbitAverage L (fun y => c y * d ((k : Γ) +ᵥ y)) x) μ := fun L _ =>
    integrable_of_bound ((ha.mul (hb.comp (measurable_const_vadd _))).mul
      (measurable_orbitAverage L hcd)) (C := 1) fun x => by
        simp only [norm_mul]
        exact mul_le_one_of_le_one (mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hb1 _))
          (norm_nonneg _)
          (norm_orbitAverage_le L hcd1 x)
  rw [← integral_sub (hi H) (hi H')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

theorem parallelogramAverage_conj_eq {a b : X → ℂ} (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1) [VAddInvariantMeasure Γ X μ] :
    parallelogramAverage μ H K a b (fun x => conj (a x)) (fun x => conj (b x)) =
      ((𝔼 k : K, ∫ x, ‖orbitAverage H (fun y => conj (a y * b ((k : Γ) +ᵥ y))) x‖ ^ 2 ∂μ :
        ℝ) : ℂ) := by
  have hac : Measurable fun x => conj (a x) := Complex.continuous_conj.measurable.comp ha
  have hbc : Measurable fun x => conj (b x) := Complex.continuous_conj.measurable.comp hb
  rw [parallelogramAverage_eq_expect μ H K ha hb hac hbc ha1 hb1
    (fun x => by rw [Complex.norm_conj]; exact ha1 x)
    (fun x => by rw [Complex.norm_conj]; exact hb1 x), Complex.ofReal_expect]
  refine expect_congr rfl fun k _ => ?_
  have hw : Measurable fun y => conj (a y * b ((k : Γ) +ᵥ y)) :=
    Complex.continuous_conj.measurable.comp (ha.mul (hb.comp (measurable_const_vadd _)))
  have hw1 : ∀ y, ‖conj (a y * b ((k : Γ) +ᵥ y))‖ ≤ 1 := fun y => by
    rw [Complex.norm_conj, norm_mul]
    exact mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hb1 _)
  have e : ∀ x, a x * b ((k : Γ) +ᵥ x) *
      orbitAverage H (fun y => conj (a y) * conj (b ((k : Γ) +ᵥ y))) x =
        conj (conj (a x * b ((k : Γ) +ᵥ x)) *
          conj (orbitAverage H (fun y => conj (a y * b ((k : Γ) +ᵥ y))) x)) := fun x => by
    simp only [map_mul, Complex.conj_conj]
  rw [integral_congr_ae (ae_of_all _ e), integral_conj,
    integral_mul_conj_orbitAverage_eq_norm_sq H hw hw1, Complex.conj_ofReal]

theorem norm_sq_parallelogramAverage_sub_le (H' : AddSubgroup Γ) [Fintype H'] (hHH' : H ≤ H')
    [VAddInvariantMeasure Γ X μ] {a b c d : X → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hc1 : ∀ x, ‖c x‖ ≤ 1) (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    ‖parallelogramAverage μ H K a b c d - parallelogramAverage μ H' K a b c d‖ ^ 2 ≤
      ‖parallelogramAverage μ H K a b (fun x => conj (a x)) (fun x => conj (b x)) -
          parallelogramAverage μ H' K a b (fun x => conj (a x)) (fun x => conj (b x))‖ *
        ‖parallelogramAverage μ H K (fun x => conj (c x)) (fun x => conj (d x)) c d -
          parallelogramAverage μ H' K (fun x => conj (c x)) (fun x => conj (d x)) c d‖ := by
  have hac : Measurable fun x => conj (a x) := Complex.continuous_conj.measurable.comp ha
  have hbc : Measurable fun x => conj (b x) := Complex.continuous_conj.measurable.comp hb
  have hcc : Measurable fun x => conj (c x) := Complex.continuous_conj.measurable.comp hc
  have hdc : Measurable fun x => conj (d x) := Complex.continuous_conj.measurable.comp hd
  have n1 : ∀ {e : X → ℂ}, (∀ x, ‖e x‖ ≤ 1) → ∀ x, ‖conj (e x)‖ ≤ 1 := fun he x => by
    rw [Complex.norm_conj]
    exact he x
  rw [parallelogramAverage_sub_eq μ H K H' ha hb hc hd ha1 hb1 hc1 hd1,
    parallelogramAverage_sub_eq μ H K H' ha hb hac hbc ha1 hb1 (n1 ha1) (n1 hb1),
    parallelogramAverage_sub_eq μ H K H' hcc hdc hc hd (n1 hc1) (n1 hd1) hc1 hd1]
  have key := norm_sq_expect_integral_sub_le (μ := μ) H H' hHH'
    (u := fun (k : K) x => conj (a x) * conj (b ((k : Γ) +ᵥ x)))
    (v := fun (k : K) y => c y * d ((k : Γ) +ᵥ y))
    (fun k => hac.mul (hbc.comp (measurable_const_vadd _)))
    (fun k => hc.mul (hd.comp (measurable_const_vadd _)))
    (fun k x => by
      rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
      exact mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hb1 _))
    (fun k x => by
      rw [norm_mul]
      exact mul_le_one_of_le_one (hc1 _) (norm_nonneg _) (hd1 _))
  simp only [map_mul, Complex.conj_conj] at key ⊢
  exact key

section Limit

variable [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]

theorem cauchySeq_parallelogramAverage_diagonal (hE : Monotone E) {a : X → ℂ}
    (ha : Measurable a) (ha1 : ∀ x, ‖a x‖ ≤ 1) :
    CauchySeq fun p : ℕ × ℕ => parallelogramAverage μ (E p.1) (E p.2) a
      (fun x => conj (a x)) (fun x => conj (a x)) a := by
  have hac : Measurable fun x => conj (a x) := Complex.continuous_conj.measurable.comp ha
  have hac1 : ∀ x, ‖conj (a x)‖ ≤ 1 := fun x => by rw [Complex.norm_conj]; exact ha1 x
  set r : ℕ → ℕ → ℝ := fun n m => 𝔼 k : E m, ∫ x, ‖orbitAverage (E n)
    (fun y => conj (a y * conj (a ((k : Γ) +ᵥ y)))) x‖ ^ 2 ∂μ with hr
  have hv : ∀ n m, parallelogramAverage μ (E n) (E m) a (fun x => conj (a x))
      (fun x => conj (a x)) a = (r n m : ℂ) := by
    intro n m
    have h := parallelogramAverage_conj_eq μ (E n) (E m) ha hac ha1 hac1
    simp only [Complex.conj_conj] at h
    exact h
  have hanti : ∀ m, Antitone fun n => r n m := by
    intro m n n' hnn'
    refine expect_le_expect fun k _ => ?_
    refine integral_norm_sq_orbitAverage_anti (E n) (E n') (hE hnn')
      (Complex.continuous_conj.measurable.comp (ha.mul (hac.comp (measurable_const_vadd _))))
      (C := 1) fun y => ?_
    rw [Complex.norm_conj, norm_mul]
    exact mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hac1 _)
  have hsymm : ∀ n m, r n m = r m n := by
    intro n m
    have h := (hv n m).symm.trans ((parallelogramAverage_comm μ (E n) (E m) _ _ _ _).trans
      (hv m n))
    exact_mod_cast h
  have h0 : ∀ n m, 0 ≤ r n m := fun n m =>
    expect_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  have hc := cauchySeq_prod_of_antitone hanti
    (fun n m m' hmm' => by
      rw [hsymm n m', hsymm n m]
      exact hanti n hmm') h0
  have e : (fun p : ℕ × ℕ => parallelogramAverage μ (E p.1) (E p.2) a
      (fun x => conj (a x)) (fun x => conj (a x)) a) = fun p => ((r p.1 p.2 : ℝ) : ℂ) :=
    funext fun p => hv p.1 p.2
  rw [e]
  exact cauchySeq_ofReal hc

theorem cauchySeq_parallelogramAverage_conj (hE : Monotone E) {a b : X → ℂ}
    (ha : Measurable a) (hb : Measurable b) (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    CauchySeq fun p : ℕ × ℕ => parallelogramAverage μ (E p.1) (E p.2) a b
      (fun x => conj (a x)) (fun x => conj (b x)) := by
  have hac : Measurable fun x => conj (a x) := Complex.continuous_conj.measurable.comp ha
  have hbc : Measurable fun x => conj (b x) := Complex.continuous_conj.measurable.comp hb
  have hac1 : ∀ x, ‖conj (a x)‖ ≤ 1 := fun x => by rw [Complex.norm_conj]; exact ha1 x
  have hbc1 : ∀ x, ‖conj (b x)‖ ≤ 1 := fun x => by rw [Complex.norm_conj]; exact hb1 x
  refine cauchySeq_prod_of_cauchySeq (f := fun n m => parallelogramAverage μ (E n) (E m) a b
    (fun x => conj (a x)) (fun x => conj (b x))) (fun m => ?_) ?_
  · have hv : ∀ n, parallelogramAverage μ (E n) (E m) a b (fun x => conj (a x))
        (fun x => conj (b x)) = ((𝔼 k : E m, ∫ x, ‖orbitAverage (E n)
          (fun y => conj (a y * b ((k : Γ) +ᵥ y))) x‖ ^ 2 ∂μ : ℝ) : ℂ) := fun n =>
      parallelogramAverage_conj_eq μ (E n) (E m) ha hb ha1 hb1
    simp_rw [hv]
    refine cauchySeq_ofReal (cauchySeq_of_antitone (fun n n' hnn' => ?_)
      fun n => expect_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _)
    refine expect_le_expect fun k _ => ?_
    refine integral_norm_sq_orbitAverage_anti (E n) (E n') (hE hnn')
      (Complex.continuous_conj.measurable.comp (ha.mul (hb.comp (measurable_const_vadd _))))
      (C := 1) fun y => ?_
    rw [Complex.norm_conj, norm_mul]
    exact mul_le_one_of_le_one (ha1 _) (norm_nonneg _) (hb1 _)
  · have D₁ := cauchySeq_parallelogramAverage_diagonal μ E hE ha ha1
    have D₂ := cauchySeq_parallelogramAverage_diagonal μ E hE hbc hbc1
    simp only [Complex.conj_conj] at D₂
    have h := forall_dist_lt_of_sq_le
      (f := fun m n => parallelogramAverage μ (E n) (E m) a b (fun x => conj (a x))
        (fun x => conj (b x)))
      (g₁ := fun m n => parallelogramAverage μ (E m) (E n) a (fun x => conj (a x))
        (fun x => conj (a x)) a)
      (g₂ := fun m n => parallelogramAverage μ (E m) (E n) (fun x => conj (b x)) b b
        (fun x => conj (b x))) D₁ D₂ (fun m m' n hmm' => by
        simp only [dist_eq_norm]
        rw [parallelogramAverage_comm μ (E n) (E m), parallelogramAverage_comm μ (E n) (E m')]
        have key := norm_sq_parallelogramAverage_sub_le μ (E m) (E n) (E m') (hE hmm') ha hac
          hb hbc ha1 hac1 hb1 hbc1
        simp only [Complex.conj_conj] at key
        exact key)
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := h ε hε
    exact ⟨K₀, fun n m m' hn hm hm' => hK₀ m m' n hm hm' hn⟩

theorem cauchySeq_parallelogramAverage (hE : Monotone E) {a b c d : X → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hc1 : ∀ x, ‖c x‖ ≤ 1)
    (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    CauchySeq fun p : ℕ × ℕ => parallelogramAverage μ (E p.1) (E p.2) a b c d := by
  have hbc : Measurable fun x => conj (b x) := Complex.continuous_conj.measurable.comp hb
  have hcc : Measurable fun x => conj (c x) := Complex.continuous_conj.measurable.comp hc
  have hdc : Measurable fun x => conj (d x) := Complex.continuous_conj.measurable.comp hd
  have n1 : ∀ {e : X → ℂ}, (∀ x, ‖e x‖ ≤ 1) → ∀ x, ‖conj (e x)‖ ≤ 1 := fun he x => by
    rw [Complex.norm_conj]
    exact he x
  have V₁ := cauchySeq_parallelogramAverage_conj μ E hE ha hb ha1 hb1
  have V₂ := cauchySeq_parallelogramAverage_conj μ E hE hcc hdc (n1 hc1) (n1 hd1)
  have V₃ := cauchySeq_parallelogramAverage_conj μ E hE ha hc ha1 hc1
  have V₄ := cauchySeq_parallelogramAverage_conj μ E hE hbc hdc (n1 hb1) (n1 hd1)
  simp only [Complex.conj_conj] at V₂ V₄
  refine cauchySeq_prod_of_forall_dist_lt
    (f := fun n m => parallelogramAverage μ (E n) (E m) a b c d) ?_ ?_
  · exact forall_dist_lt_of_sq_le
      (f := fun n m => parallelogramAverage μ (E n) (E m) a b c d)
      (g₁ := fun n m => parallelogramAverage μ (E n) (E m) a b (fun x => conj (a x))
        (fun x => conj (b x)))
      (g₂ := fun n m => parallelogramAverage μ (E n) (E m) (fun x => conj (c x))
        (fun x => conj (d x)) c d) V₁ V₂
      (fun n n' m hnn' => by
        simp only [dist_eq_norm]
        exact norm_sq_parallelogramAverage_sub_le μ (E n) (E m) (E n') (hE hnn') ha hb
          hc hd ha1 hb1 hc1 hd1)
  · have h := forall_dist_lt_of_sq_le
      (f := fun m n => parallelogramAverage μ (E n) (E m) a b c d)
      (g₁ := fun m n => parallelogramAverage μ (E m) (E n) a c (fun x => conj (a x))
        (fun x => conj (c x)))
      (g₂ := fun m n => parallelogramAverage μ (E m) (E n) (fun x => conj (b x))
        (fun x => conj (d x)) b d) V₃ V₄
      (fun m m' n hmm' => by
        simp only [dist_eq_norm]
        rw [parallelogramAverage_comm μ (E n) (E m), parallelogramAverage_comm μ (E n) (E m')]
        exact norm_sq_parallelogramAverage_sub_le μ (E m) (E n) (E m') (hE hmm') ha hc
          hb hd ha1 hc1 hb1 hd1)
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := h ε hε
    exact ⟨K₀, fun n m m' hn hm hm' => hK₀ m m' n hm hm' hn⟩

end Limit

end B0182
