module

public import B0184.Region.Fiber
public import B0184.Counter.Small

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

variable {A B : Type}

def sumAtLeast (t : ℝ) : Set Point :=
  {v | t ≤ v 0 + v 1 + v 2 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2}

theorem isClosed_sumAtLeast (t : ℝ) : IsClosed (sumAtLeast t) := by
  have h0 : Continuous fun v : Point => v 0 := continuous_apply 0
  have h1 : Continuous fun v : Point => v 1 := continuous_apply 1
  have h2 : Continuous fun v : Point => v 2 := continuous_apply 2
  exact (isClosed_le continuous_const ((h0.add h1).add h2)).inter
    ((isClosed_le continuous_const h0).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)))

theorem convex_sumAtLeast (t : ℝ) : Convex ℝ (sumAtLeast t) := by
  intro x hx y hy a b ha hb hab
  simp only [sumAtLeast, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  refine ⟨?_, add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
    add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1),
    add_nonneg (mul_nonneg ha hx.2.2.2) (mul_nonneg hb hy.2.2.2)⟩
  have e1 := mul_le_mul_of_nonneg_left hx.1 ha
  have e2 := mul_le_mul_of_nonneg_left hy.1 hb
  have e3 : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
  linarith

theorem triple_mem_sumAtLeast {P : Table A B} (r : Extension P) :
    (![condMutualInfo r.μ r.X r.Y r.C, condMutualInfo r.μ r.X r.Y r.D,
      mutualInfo r.μ r.C r.D] : Point) ∈ sumAtLeast (T P) := by
  refine ⟨T_le r, condMutualInfo_nonneg r.isLaw _ _ _, condMutualInfo_nonneg r.isLaw _ _ _,
    mutualInfo_nonneg r.isLaw _ _⟩

theorem ingletonRegion_subset (P : Table A B) : ingletonRegion P ⊆ sumAtLeast (T P) :=
  closure_minimal (by rintro _ ⟨r, rfl⟩; exact triple_mem_sumAtLeast r) (isClosed_sumAtLeast _)

theorem sumAtLeast_mono {s t : ℝ} (h : s ≤ t) : sumAtLeast t ⊆ sumAtLeast s :=
  fun _ hv => ⟨h.trans hv.1, hv.2⟩

theorem smul_mem_sumAtLeast {c : ℝ} (hc : 0 ≤ c) {v : Point} (hv : v ∈ sumAtLeast 0) :
    c • v ∈ sumAtLeast 0 := by
  simp only [sumAtLeast, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
  refine ⟨?_, mul_nonneg hc hv.2.1, mul_nonneg hc hv.2.2.1, mul_nonneg hc hv.2.2.2⟩
  rw [← mul_add, ← mul_add]
  exact mul_nonneg hc hv.1

theorem stabilizedRegion_subset (P : Table A B) : stabilizedRegion P ⊆ sumAtLeast 0 := by
  refine closure_minimal (Set.iUnion_subset fun n => ?_) (isClosed_sumAtLeast _)
  rintro _ ⟨w, hw, rfl⟩
  exact smul_mem_sumAtLeast (by positivity)
    (sumAtLeast_mono (T_nonneg _) (ingletonRegion_subset _ hw))

theorem closure_convexHull_subset (P : Table A B) :
    closure (convexHull ℝ (ingletonRegion P)) ⊆ sumAtLeast (T P) :=
  closure_minimal (convexHull_min (ingletonRegion_subset P) (convex_sumAtLeast _))
    (isClosed_sumAtLeast _)

theorem vec_eta (v : Point) : (![v 0, v 1, v 2] : Point) = v := by
  funext i
  fin_cases i <;> rfl

section Finite

variable [Fintype A] [Fintype B]

def Extension.dropC {P : Table A B} (r : Extension P) : Extension P :=
  { r with C := fun _ => 0 }

def Extension.dropD {P : Table A B} (r : Extension P) : Extension P :=
  { r with D := fun _ => 0 }

theorem exists_bounded_C {P : Table A B} (hP : IsLaw P) (r : Extension P) :
    ∃ s : Extension P, condMutualInfo s.μ s.X s.Y s.C ≤ M P ∧
      condMutualInfo s.μ s.X s.Y s.D = condMutualInfo r.μ r.X r.Y r.D ∧
      s.costT ≤ r.costT := by
  by_cases h : condMutualInfo r.μ r.X r.Y r.C ≤ M P
  · exact ⟨r, h, rfl, le_rfl⟩
  · push Not at h
    have e1 : condMutualInfo r.dropC.μ r.dropC.X r.dropC.Y r.dropC.C = M P := by
      show condMutualInfo r.μ r.X r.Y (fun _ => 0) = M P
      rw [condMutualInfo_const r.isLaw, r.mutualInfo_source hP]
    have e2 : mutualInfo r.dropC.μ r.dropC.C r.dropC.D = 0 :=
      mutualInfo_const_left r.isLaw 0 r.D
    have e3 : condMutualInfo r.dropC.μ r.dropC.X r.dropC.Y r.dropC.D =
        condMutualInfo r.μ r.X r.Y r.D := rfl
    refine ⟨r.dropC, e1.le, e3, ?_⟩
    have := mutualInfo_nonneg r.isLaw r.C r.D
    rw [Extension.costT, Extension.costT, e1, e2, e3]
    linarith

theorem exists_bounded_D {P : Table A B} (hP : IsLaw P) (r : Extension P) :
    ∃ s : Extension P, condMutualInfo s.μ s.X s.Y s.D ≤ M P ∧
      condMutualInfo s.μ s.X s.Y s.C = condMutualInfo r.μ r.X r.Y r.C ∧
      s.costT ≤ r.costT := by
  by_cases h : condMutualInfo r.μ r.X r.Y r.D ≤ M P
  · exact ⟨r, h, rfl, le_rfl⟩
  · push Not at h
    have e1 : condMutualInfo r.dropD.μ r.dropD.X r.dropD.Y r.dropD.D = M P := by
      show condMutualInfo r.μ r.X r.Y (fun _ => 0) = M P
      rw [condMutualInfo_const r.isLaw, r.mutualInfo_source hP]
    have e2 : mutualInfo r.dropD.μ r.dropD.C r.dropD.D = 0 :=
      mutualInfo_const_right r.isLaw r.C 0
    have e3 : condMutualInfo r.dropD.μ r.dropD.X r.dropD.Y r.dropD.C =
        condMutualInfo r.μ r.X r.Y r.C := rfl
    refine ⟨r.dropD, e1.le, e3, ?_⟩
    have := mutualInfo_nonneg r.isLaw r.C r.D
    rw [Extension.costT, Extension.costT, e1, e2, e3]
    linarith

theorem exists_bounded {P : Table A B} (hP : IsLaw P) (r : Extension P) :
    ∃ s : Extension P, condMutualInfo s.μ s.X s.Y s.C ≤ M P ∧
      condMutualInfo s.μ s.X s.Y s.D ≤ M P ∧ s.costT ≤ r.costT := by
  obtain ⟨s, hs1, -, hs3⟩ := exists_bounded_C hP r
  obtain ⟨s', hs1', hs2', hs3'⟩ := exists_bounded_D hP s
  exact ⟨s', hs2'.trans_le hs1, hs1', hs3'.trans hs3⟩

theorem regionsSeparate_of_lt {P : Table A B} (hP : IsLaw P) (h : Tinf P < T P) :
    RegionsSeparate P := by
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show (⨅ n : ℕ, rate P (n + 1)) < T P from h)
  have hQ : IsLaw (power P (n + 1)) := isLaw_power hP _
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  have hTQ : T (power P (n + 1)) < ((n : ℝ) + 1) * T P := by
    rw [rate, hcast, div_lt_iff₀ hN] at hn
    linarith
  have := nonempty_extension hQ
  obtain ⟨r, hr⟩ := exists_costT_lt (P := power P (n + 1)) (sub_pos.2 hTQ)
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_bounded hQ r
  have hMQ : M (power P (n + 1)) = ((n : ℝ) + 1) * M P := by rw [M_power hP, hcast]
  rw [hMQ] at hs1 hs2
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hN
  have hcN : c * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ hN.ne'
  set a := condMutualInfo s.μ s.X s.Y s.C with ha
  set b := condMutualInfo s.μ s.X s.Y s.D with hb
  set d := mutualInfo s.μ s.C s.D with hd
  have ha0 : 0 ≤ a := condMutualInfo_nonneg s.isLaw _ _ _
  have hb0 : 0 ≤ b := condMutualInfo_nonneg s.isLaw _ _ _
  have hd0 : 0 ≤ d := mutualInfo_nonneg s.isLaw _ _
  have hsum : a + b + d < ((n : ℝ) + 1) * T P := by
    have : s.costT = a + b + d := rfl
    linarith
  set v : Point := c • ![a, b, d] with hv
  have hv0 : v 0 = c * a := rfl
  have hv1 : v 1 = c * b := rfl
  have hv2 : v 2 = c * d := rfl
  have hvmem : v ∈ stabilizedRegion P :=
    subset_closure (Set.mem_iUnion.2 ⟨n, ⟨![a, b, d], subset_closure ⟨s, rfl⟩, rfl⟩⟩)
  have hvsum : v 0 + v 1 + v 2 < T P := by
    rw [hv0, hv1, hv2, ← mul_add, ← mul_add]
    have := mul_lt_mul_of_pos_left hsum hc0
    rwa [← mul_assoc, hcN, one_mul] at this
  have hbound : ∀ x : ℝ, x ≤ ((n : ℝ) + 1) * M P → c * x ≤ M P := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hc0.le
    rwa [← mul_assoc, hcN, one_mul] at this
  refine ⟨v, hvmem, fun hcl => ?_, hvsum, ⟨n, ![a, b, d], ⟨s, rfl⟩, rfl⟩, ?_, ?_⟩
  · have := (closure_convexHull_subset P hcl).1
    linarith
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show 0 ≤ v 0
      rw [hv0]; exact mul_nonneg hc0.le ha0
    · show 0 ≤ v 1
      rw [hv1]; exact mul_nonneg hc0.le hb0
    · show v 0 ≤ M P
      rw [hv0]; exact hbound a hs1
    · show v 1 ≤ M P
      rw [hv1]; exact hbound b hs2
  · have hlow : lowerEnvelope (stabilizedRegion P) (v 0, v 1) ≤ v 2 := by
      refine csInf_le ⟨0, fun z hz => ?_⟩ ?_
      · exact (stabilizedRegion_subset P hz).2.2.2
      · show ![v 0, v 1, v 2] ∈ stabilizedRegion P
        rw [vec_eta]
        exact hvmem
    let f : ℝ × ℝ → ℝ := fun w => max 0 (T P - w.1 - w.2)
    have hfconv : ConvexOn ℝ (square (M P)) f := by
      have hsq : Convex ℝ (square (M P)) := by
        have h := (convex_Icc (𝕜 := ℝ) (0 : ℝ) (M P)).prod (convex_Icc (𝕜 := ℝ) (0 : ℝ) (M P))
        rwa [Set.Icc_prod_Icc] at h
      refine ⟨hsq, fun x _ y _ p q hp hq hpq => ?_⟩
      simp only [f, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      refine max_le (add_nonneg (mul_nonneg hp (le_max_left _ _))
        (mul_nonneg hq (le_max_left _ _))) ?_
      have e1 := mul_le_mul_of_nonneg_left (le_max_right 0 (T P - x.1 - x.2)) hp
      have e2 := mul_le_mul_of_nonneg_left (le_max_right 0 (T P - y.1 - y.2)) hq
      have e3 : T P = p * T P + q * T P := by rw [← add_mul, hpq, one_mul]
      linarith
    have hfle : ∀ w ∈ square (M P), f w ≤ lowerEnvelope (ingletonRegion P) w := by
      intro w hw
      obtain ⟨⟨hw1, hw2⟩, ⟨hw3, hw4⟩⟩ := hw
      obtain ⟨r', hr1, hr2⟩ := exists_extension_fiber hP hw1 hw3 hw2 hw4
      refine le_csInf ⟨mutualInfo r'.μ r'.C r'.D, subset_closure ⟨r', ?_⟩⟩ fun z hz => ?_
      · show ![_, _, _] = _
        rw [hr1, hr2]
      · have hk := ingletonRegion_subset P hz
        have k1 : T P ≤ w.1 + w.2 + z := hk.1
        have k2 : 0 ≤ z := hk.2.2.2
        exact max_le k2 (by linarith)
    have hbdd : BddAbove {z : ℝ | ∃ f : ℝ × ℝ → ℝ, ConvexOn ℝ (square (M P)) f ∧
        (∀ w ∈ square (M P), f w ≤ lowerEnvelope (ingletonRegion P) w) ∧ f (v 0, v 1) = z} := by
      refine ⟨lowerEnvelope (ingletonRegion P) (v 0, v 1), ?_⟩
      rintro z ⟨g, -, hg, rfl⟩
      refine hg _ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show 0 ≤ v 0
        rw [hv0]; exact mul_nonneg hc0.le ha0
      · show 0 ≤ v 1
        rw [hv1]; exact mul_nonneg hc0.le hb0
      · show v 0 ≤ M P
        rw [hv0]; exact hbound a hs1
      · show v 1 ≤ M P
        rw [hv1]; exact hbound b hs2
    have hf : f (v 0, v 1) ≤ convexEnvelope (ingletonRegion P) (M P) (v 0, v 1) :=
      le_csSup hbdd ⟨f, hfconv, hfle, rfl⟩
    have hfv : v 2 < f (v 0, v 1) := by
      show v 2 < max 0 (T P - v 0 - v 1)
      exact lt_max_of_lt_right (by linarith)
    exact ⟨hlow, by linarith⟩

end Finite

theorem region_separation : Statements.RegionSeparation := by
  refine ⟨fun P hP h => regionsSeparate_of_lt hP h, ?_, ?_⟩
  · have hc := finite_counterexample
    unfold Statements.FiniteCounterexample at hc
    simp only at hc
    obtain ⟨-, -, hT, -⟩ := hc
    rw [Nat.cast_pow, Nat.cast_ofNat] at hT
    set ε : ℝ := 1 / (400 * (2 : ℝ) ^ 400) with hε
    have h0 : 0 < ε := by positivity
    have h1 : ε < 1 := by
      rw [hε, div_lt_one (by positivity)]
      exact lt_of_lt_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ (by norm_num)))
    refine regionsSeparate_of_lt (isLaw_erasure h0.le h1.le) ?_
    have hrate : rate (erasure ε) (2 ^ 400) < T (erasure ε) := by
      rw [rate, div_lt_iff₀ (by positivity)]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_comm]
      exact hT
    exact (Tinf_le_rate _ (pow_pos two_pos 400)).trans_lt hrate
  · filter_upwards [Ioo_mem_nhdsGT (exp_pos (-10000))] with ε hε
    have h0 : 0 < ε := hε.1
    have hlt1 : exp (-10000) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by norm_num)
    have h1 : ε < 1 := hε.2.trans hlt1
    refine regionsSeparate_of_lt (isLaw_erasure h0.le h1.le) (Tinf_erasure_lt h0 ?_)
    rw [logScale, one_div, Real.log_inv, le_neg]
    rw [← Real.log_exp (-10000)]
    exact Real.log_le_log h0 hε.2.le

end B0184
