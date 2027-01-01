module

public import B0201.Components
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

def pairMass (P : Table A B) (a : A × A) : ℝ := rowMass P a.1 * rowMass P a.2

def expectation (Q : A × A × B → ℝ) (g : A × A → ℝ) : ℝ := ∑ z, Q z * g (z.1, z.2.1)

def cumulant (P : Table A B) (g : A × A → ℝ) : ℝ := log (∑ a, pairMass P a * exp (g a))

theorem cumulant_eq (P : Table A B) (g : A × A → ℝ) :
    cumulant P g = log (∑ x, ∑ x', rowMass P x * rowMass P x' * exp (g (x, x'))) := by
  rw [cumulant, Fintype.sum_prod_type]
  rfl

theorem dualValue_eq (P : Table A B) (g : A × A → ℝ) :
    dualValue P g = (⨅ Q : {Q : A × A × B → ℝ // IsCopyCoupling P Q}, expectation Q.1 g) -
      cumulant P g := by
  rw [cumulant_eq]
  rfl

theorem pairMass_nonneg (hP : IsLaw P) (a : A × A) : 0 ≤ pairMass P a :=
  mul_nonneg (rowMass_nonneg hP _) (rowMass_nonneg hP _)

theorem sum_pairMass (hP : IsLaw P) : ∑ a, pairMass P a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass, ← mul_sum, ← sum_mul, (isLaw_rowMass hP).2, one_mul]

theorem sum_pairMass_exp_pos (hP : IsLaw P) (g : A × A → ℝ) :
    0 < ∑ a, pairMass P a * exp (g a) := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < pairMass P a := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have := sum_pairMass hP
    have : ∑ a, pairMass P a ≤ 0 := sum_nonpos fun a _ => h a
    linarith
  exact lt_of_lt_of_le (mul_pos ha (exp_pos _))
    (single_le_sum (f := fun a => pairMass P a * exp (g a))
      (fun b _ => mul_nonneg (pairMass_nonneg hP b) (exp_pos _).le) (mem_univ a))

theorem law_pair_le_pairMass {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) {a : A × A}
    (ha : 0 < law Q (fun z => (z.1, z.2.1)) a) : 0 < pairMass P a := by
  have h1 : law Q (fun z => (z.1, z.2.1)) a ≤ law Q (fun z => z.1) a.1 :=
    law_le_law hQ.1.1 fun z e => by rw [← e]
  have h2 : law Q (fun z => (z.1, z.2.1)) a ≤ law Q (fun z => z.2.1) a.2 :=
    law_le_law hQ.1.1 fun z e => by rw [← e]
  rw [law_first_eq hQ] at h1
  rw [law_second_eq hQ] at h2
  exact mul_pos (ha.trans_le h1) (ha.trans_le h2)

theorem copyInfo_eq_sum {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    copyInfo Q = ∑ z, Q z * log (law Q (fun z => (z.1, z.2.1)) (z.1, z.2.1) /
      pairMass P (z.1, z.2.1)) := by
  rw [copyInfo, mutualInfo_eq hQ.1.1]
  refine sum_congr rfl fun z _ => ?_
  rw [law_first_eq hQ, law_second_eq hQ]
  rfl

theorem expectation_sub_cumulant_le {Q : A × A × B → ℝ} (hP : IsLaw P)
    (hQ : IsCopyCoupling P Q) (g : A × A → ℝ) :
    expectation Q g - cumulant P g ≤ copyInfo Q := by
  have hμ := hQ.1
  let s : A × A × B → A × A := fun z => (z.1, z.2.1)
  let H : A × A × B → ℝ := fun z =>
    pairMass P (s z) * exp (g (s z)) / law Q s (s z)
  have hq : ∀ z, 0 < Q z → 0 < law Q s (s z) := fun z hz => law_pos hμ.1 s hz
  have hR : ∀ z, 0 < Q z → 0 < pairMass P (s z) := fun z hz => law_pair_le_pairMass hQ (hq z hz)
  have hH : ∀ z, 0 < Q z → 0 < H z := fun z hz =>
    div_pos (mul_pos (hR z hz) (exp_pos _)) (hq z hz)
  have hj := sum_mul_log_le_log hμ H hH
  have hsum : ∑ z, Q z * H z ≤ ∑ a, pairMass P a * exp (g a) := by
    have e := sum_mul_div_law hμ.1 s (fun a => pairMass P a * exp (g a))
    simp only [H]
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
      mul_nonneg (pairMass_nonneg hP a) (exp_pos _).le
  have hpos : 0 < ∑ z, Q z * H z := by
    obtain ⟨z, hz⟩ : ∃ z, 0 < Q z := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have := hμ.2
      have : ∑ z, Q z ≤ 0 := sum_nonpos fun z _ => h z
      linarith
    exact lt_of_lt_of_le (mul_pos hz (hH z hz)) (single_le_sum
      (f := fun z => Q z * H z) (fun w _ => mul_nonneg_of_pos_imp hμ.1
        (fun w hw => (hH w hw).le) w) (mem_univ z))
  have hlog : log (∑ z, Q z * H z) ≤ cumulant P g := Real.log_le_log hpos hsum
  have e1 : ∑ z, Q z * log (H z) = expectation Q g - copyInfo Q := by
    rw [copyInfo_eq_sum hQ, expectation, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (hμ.1 z).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have h1 := hR z h0
      have h2 := hq z h0
      simp only [H, s] at h1 h2 ⊢
      rw [Real.log_div (mul_pos h1 (exp_pos _)).ne' h2.ne', Real.log_mul h1.ne' (exp_pos _).ne',
        Real.log_exp, Real.log_div h2.ne' h1.ne']
      ring
  linarith

theorem expectation_ge {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (g : A × A → ℝ) :
    -∑ a, |g a| ≤ expectation Q g := by
  have hb : ∀ z : A × A × B, -∑ a, |g a| ≤ g (z.1, z.2.1) := fun z =>
    (neg_le_neg (single_le_sum (f := fun a => |g a|) (fun a _ => abs_nonneg _)
      (mem_univ (z.1, z.2.1)))).trans (neg_abs_le _)
  calc -∑ a, |g a| = ∑ z, Q z * -∑ a, |g a| := by rw [← sum_mul, hQ.1.2, one_mul]
    _ ≤ expectation Q g := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb z) (hQ.1.1 z)

theorem iInf_expectation_le {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (g : A × A → ℝ) :
    (⨅ Q' : {Q : A × A × B → ℝ // IsCopyCoupling P Q}, expectation Q'.1 g) ≤
      expectation Q g := by
  have hbdd : BddBelow (Set.range fun Q' : {Q : A × A × B → ℝ // IsCopyCoupling P Q} =>
      expectation Q'.1 g) := by
    refine ⟨-∑ a, |g a|, ?_⟩
    rintro _ ⟨⟨Q', hQ'⟩, rfl⟩
    exact expectation_ge hQ' g
  exact ciInf_le hbdd ⟨Q, hQ⟩

theorem dualValue_le_copyInfo (hP : IsLaw P) {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q)
    (g : A × A → ℝ) : dualValue P g ≤ copyInfo Q := by
  rw [dualValue_eq]
  have := iInf_expectation_le hQ g
  have := expectation_sub_cumulant_le hP hQ g
  linarith

theorem dualValue_le_rowCopyBound (hP : IsLaw P) (g : A × A → ℝ) :
    dualValue P g ≤ rowCopyBound P := by
  obtain ⟨Q, hQ, eQ⟩ := exists_copyCoupling_eq hP
  rw [← eQ]
  exact dualValue_le_copyInfo hP hQ g

theorem exists_expectation_sub_cumulant_gt (hP : IsLaw P) {Q : A × A × B → ℝ}
    (hQ : IsCopyCoupling P Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, copyInfo Q - ε ≤ expectation Q g - cumulant P g := by
  let s : A × A × B → A × A := fun z => (z.1, z.2.1)
  let q : A × A → ℝ := law Q s
  let t : ℝ := -log ε
  let g : A × A → ℝ := fun a => if 0 < q a then log (q a / pairMass P a) else -t
  refine ⟨g, ?_⟩
  have hμ := hQ.1
  have he : expectation Q g = copyInfo Q := by
    rw [copyInfo_eq_sum hQ, expectation]
    refine sum_congr rfl fun z _ => ?_
    rcases (hμ.1 z).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · have hz : 0 < q (z.1, z.2.1) := law_pos hμ.1 s h0
      simp only [g, hz, ite_true]
      rfl
  have hsplit : ∑ a, pairMass P a * exp (g a) =
      1 + exp (-t) * ∑ a ∈ univ.filter (fun a => ¬ 0 < q a), pairMass P a := by
    have hq1 : ∑ a ∈ univ.filter (fun a => 0 < q a), q a = 1 := by
      rw [← (isLaw_law hμ s).2]
      refine sum_subset (subset_univ _) fun a _ ha => ?_
      simp only [mem_filter, mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (law_nonneg hμ.1 s a)
    rw [← sum_filter_add_sum_filter_not univ (fun a => 0 < q a), mul_sum, ← hq1]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      have ha' : 0 < q a := (mem_filter.1 ha).2
      have hR : 0 < pairMass P a := law_pair_le_pairMass hQ ha'
      simp only [g, ha', ite_true]
      rw [Real.exp_log (div_pos ha' hR)]
      field_simp
    · refine sum_congr rfl fun a ha => ?_
      have ha' : ¬ 0 < q a := (mem_filter.1 ha).2
      simp only [g, ha', ite_false]
      ring
  have hc0 : 0 ≤ ∑ a ∈ univ.filter (fun a => ¬ 0 < q a), pairMass P a :=
    sum_nonneg fun a _ => pairMass_nonneg hP a
  have hc1 : ∑ a ∈ univ.filter (fun a => ¬ 0 < q a), pairMass P a ≤ 1 := by
    rw [← sum_pairMass hP]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => pairMass_nonneg hP a
  have hexp : exp (-t) = ε := by
    simp only [t, neg_neg]
    exact Real.exp_log hε
  have hcum : cumulant P g ≤ ε := by
    rw [cumulant, hsplit, hexp]
    have hx : 0 < 1 + ε * ∑ a ∈ univ.filter (fun a => ¬ 0 < q a), pairMass P a := by
      nlinarith
    have := Real.log_le_sub_one_of_pos hx
    nlinarith
  rw [he]
  linarith

theorem isLUB_expectation_sub_cumulant (hP : IsLaw P) {Q : A × A × B → ℝ}
    (hQ : IsCopyCoupling P Q) :
    IsLUB {b | ∃ g ∈ (Set.univ : Set (A × A → ℝ)), expectation Q g - cumulant P g = b}
      (copyInfo Q) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact expectation_sub_cumulant_le hP hQ g
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, hg⟩ := exists_expectation_sub_cumulant_gt hP hQ hε
    have := hb ⟨g, Set.mem_univ _, rfl⟩
    linarith

theorem isGLB_expectation_sub_cumulant (hP : IsLaw P) (g : A × A → ℝ) :
    IsGLB {b | ∃ Q ∈ {Q | IsCopyCoupling P Q}, expectation Q g - cumulant P g = b}
      (dualValue P g) := by
  have hne : Nonempty {Q : A × A × B → ℝ // IsCopyCoupling P Q} := by
    obtain ⟨Q, hQ⟩ := nonempty_copyCouplings hP
    exact ⟨⟨Q, hQ⟩⟩
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [dualValue_eq]
    have := iInf_expectation_le hQ g
    linarith
  · rw [dualValue_eq]
    have : b + cumulant P g ≤
        ⨅ Q : {Q : A × A × B → ℝ // IsCopyCoupling P Q}, expectation Q.1 g := by
      refine le_ciInf fun Q => ?_
      have := hb ⟨Q.1, Q.2, rfl⟩
      linarith
    linarith

theorem convex_copyCouplings (P : Table A B) : Convex ℝ {Q | IsCopyCoupling P Q} := by
  intro Q₁ h₁ Q₂ h₂ a b ha hb hab
  have hl : ∀ {S : Type} (f : A × A × B → S) (x : S),
      law (a • Q₁ + b • Q₂) f x = a * law Q₁ f x + b * law Q₂ f x := by
    intro S f x
    simp only [law_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
  refine ⟨⟨fun z => ?_, ?_⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1.1 z)) (mul_nonneg hb (h₂.1.1 z))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h₁.1.2,
      h₂.1.2, mul_one, hab]
  · funext x
    rw [hl, h₁.2.1, h₂.2.1, ← add_mul, hab, one_mul]
  · funext x
    rw [hl, h₁.2.2, h₂.2.2, ← add_mul, hab, one_mul]

theorem log_sum_exp_convex {ι : Type} [Fintype ι] (w u v : ι → ℝ) (hw : ∀ c, 0 ≤ w c)
    {a b : ℝ} {Su Sv : ℝ} (hu : ∑ c, w c * exp (u c) = Su) (hv : ∑ c, w c * exp (v c) = Sv)
    (hSu : 0 < Su) (hSv : 0 < Sv) (hpos : 0 < ∑ c, w c * exp (a * u c + b * v c))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    log (∑ c, w c * exp (a * u c + b * v c)) ≤ a * log Su + b * log Sv := by
  have key : ∀ c, exp (a * u c + b * v c) ≤
      exp (a * log Su + b * log Sv) * (a / Su * exp (u c) + b / Sv * exp (v c)) := by
    intro c
    have hc := convexOn_exp.2 (Set.mem_univ (u c - log Su)) (Set.mem_univ (v c - log Sv))
      ha hb hab
    simp only [smul_eq_mul] at hc
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hSu, Real.exp_log hSv] at hc
    calc exp (a * u c + b * v c) = exp (a * log Su + b * log Sv) *
          exp (a * (u c - log Su) + b * (v c - log Sv)) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ exp (a * log Su + b * log Sv) * (a * (exp (u c) / Su) + b * (exp (v c) / Sv)) :=
          mul_le_mul_of_nonneg_left hc (exp_pos _).le
      _ = exp (a * log Su + b * log Sv) * (a / Su * exp (u c) + b / Sv * exp (v c)) := by ring
  have hsum : ∑ c, w c * exp (a * u c + b * v c) ≤ exp (a * log Su + b * log Sv) := by
    calc ∑ c, w c * exp (a * u c + b * v c)
        ≤ ∑ c, w c * (exp (a * log Su + b * log Sv) *
          (a / Su * exp (u c) + b / Sv * exp (v c))) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (key c) (hw c)
      _ = exp (a * log Su + b * log Sv) * (a / Su * ∑ c, w c * exp (u c) +
          b / Sv * ∑ c, w c * exp (v c)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ = exp (a * log Su + b * log Sv) := by
          rw [hu, hv, div_mul_cancel₀ _ hSu.ne', div_mul_cancel₀ _ hSv.ne', hab, mul_one]
  have := Real.log_le_log hpos hsum
  rwa [Real.log_exp] at this

theorem convexOn_cumulant (hP : IsLaw P) : ConvexOn ℝ Set.univ (cumulant P) := by
  refine ⟨convex_univ, fun g _ h _ a b ha hb hab => ?_⟩
  have e : ∀ c, (a • g + b • h) c = a * g c + b * h c := fun c => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpos := sum_pairMass_exp_pos hP (a • g + b • h)
  simp only [e] at hpos
  show log (∑ c, pairMass P c * exp ((a • g + b • h) c)) ≤
    a * log (∑ c, pairMass P c * exp (g c)) + b * log (∑ c, pairMass P c * exp (h c))
  simp only [e]
  exact log_sum_exp_convex (pairMass P) g h (pairMass_nonneg hP) rfl rfl
    (sum_pairMass_exp_pos hP g) (sum_pairMass_exp_pos hP h) hpos ha hb hab



theorem continuous_cumulant (hP : IsLaw P) : Continuous (cumulant P) := by
  refine Continuous.log ?_ fun g => (sum_pairMass_exp_pos hP g).ne'
  exact continuous_finsetSum _ fun a _ =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_apply a))

theorem expectation_affine (Q : A × A × B → ℝ) (g h : A × A → ℝ) (a b : ℝ) :
    expectation Q (a • g + b • h) = a * expectation Q g + b * expectation Q h := by
  simp only [expectation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

theorem expectation_affine_left (Q₁ Q₂ : A × A × B → ℝ) (g : A × A → ℝ) (a b : ℝ) :
    expectation (a • Q₁ + b • Q₂) g = a * expectation Q₁ g + b * expectation Q₂ g := by
  simp only [expectation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

theorem continuous_expectation (g : A × A → ℝ) :
    Continuous fun Q : A × A × B → ℝ => expectation Q g :=
  continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const

theorem continuous_expectation_right (Q : A × A × B → ℝ) :
    Continuous fun g : A × A → ℝ => expectation Q g :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

theorem copy_bound_duality :
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ g : A × A → ℝ, dualValue P g ≤ rowCopyBound P) ∧
    IsLUB (Set.range (dualValue P)) (rowCopyBound P) := by
  intro A B _ _ P hP
  have hle := dualValue_le_rowCopyBound hP
  refine ⟨hle, ?_⟩
  let f : (A × A × B → ℝ) → (A × A → ℝ) → ℝ := fun Q g => expectation Q g - cumulant P g
  let X : Set (A × A × B → ℝ) := {Q | IsCopyCoupling P Q}
  let Y : Set (A × A → ℝ) := Set.univ
  have hbdd : BddAbove (Set.range (dualValue P)) := ⟨rowCopyBound P, by
    rintro _ ⟨g, rfl⟩
    exact hle g⟩
  have hlub := isLUB_csSup (Set.range_nonempty (dualValue P)) hbdd
  have hglb : IsGLB {b | ∃ Q ∈ X, copyInfo Q = b} (rowCopyBound P) := by
    obtain ⟨Q, hQ, eQ⟩ := exists_copyCoupling_eq hP
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨Q', hQ', rfl⟩
      exact rowCopyBound_le hQ'
    · rw [← eQ]
      exact hb ⟨Q, hQ, rfl⟩
  have hlub' : IsLUB {b | ∃ g ∈ Y, dualValue P g = b} (sSup (Set.range (dualValue P))) := by
    have e : {b | ∃ g ∈ Y, dualValue P g = b} = Set.range (dualValue P) := by
      ext b
      simp [Y]
    rw [e]
    exact hlub
  have hfy : ∀ g ∈ Y, LowerSemicontinuousOn (fun Q => f Q g) X := fun g _ =>
    ((continuous_expectation g).sub continuous_const).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ g ∈ Y, QuasiconvexOn ℝ X fun Q => f Q g := by
    intro g _
    refine ConvexOn.quasiconvexOn ⟨convex_copyCouplings P, fun Q₁ _ Q₂ _ a b _ _ hab => ?_⟩
    simp only [f, smul_eq_mul, expectation_affine_left]
    have : cumulant P g = a * cumulant P g + b * cumulant P g := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hfx : ∀ Q ∈ X, UpperSemicontinuousOn (fun g => f Q g) Y := fun Q _ =>
    ((continuous_expectation_right Q).sub (continuous_cumulant hP)).continuousOn
      |>.upperSemicontinuousOn
  have hfx' : ∀ Q ∈ X, QuasiconcaveOn ℝ Y fun g => f Q g := by
    intro Q _
    refine ConcaveOn.quasiconcaveOn ⟨convex_univ, fun g _ h _ a b ha hb hab => ?_⟩
    have hc := (convexOn_cumulant hP).2 (Set.mem_univ g) (Set.mem_univ h) ha hb hab
    simp only [f, smul_eq_mul, expectation_affine] at hc ⊢
    linarith
  have hmm := Sion.minimax (nonempty_copyCouplings hP) (isCompact_copyCouplings P) hfy hfy'
    convex_univ hfx hfx' (convex_copyCouplings P) copyInfo
    (fun Q hQ => isLUB_expectation_sub_cumulant hP hQ) (rowCopyBound P) hglb
    (dualValue P) (fun g _ => isGLB_expectation_sub_cumulant hP g)
    (sSup (Set.range (dualValue P))) hlub'
  rw [hmm]
  exact hlub

end B0201
