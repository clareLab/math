module

public import SelbergDefinitions.Factorization.Basic
public import SelbergOrthogonality.Products
public import SelbergOrthogonality.Reflection
public import SelbergOrthogonality.Growth

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

def twistI (T : ℝ) (a : Coeff) : Coeff :=
  ⟨fun n => a n * (n : ℂ) ^ ((T : ℂ) * Complex.I), by simp⟩

@[simp] theorem twistI_apply (T : ℝ) (a : Coeff) (n : ℕ) :
    twistI T a n = a n * (n : ℂ) ^ ((T : ℂ) * Complex.I) := rfl

theorem norm_natCast_cpow_I {n : ℕ} (hn : n ≠ 0) (T : ℝ) :
    ‖(n : ℂ) ^ ((T : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

theorem twistI_mult {a : Coeff} (ha : a.IsMultiplicative) (T : ℝ) :
    (twistI T a).IsMultiplicative := by
  refine ⟨by simp [ha.map_one], fun {m n} h => ?_⟩
  simp only [twistI_apply, ha.map_mul_of_coprime h, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

theorem twistI_ramanujan {a : Coeff} (ha : Ramanujan a) (T : ℝ) : Ramanujan (twistI T a) := by
  intro ε hε
  obtain ⟨C, hC⟩ := ha ε hε
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have := hC 0
    simpa using this
  rw [twistI_apply, norm_mul, norm_natCast_cpow_I hn, mul_one]
  exact hC n

theorem twistI_term (T : ℝ) (a : Coeff) (s : ℂ) :
    LSeries.term (twistI T a) s = LSeries.term a (s - (T : ℂ) * Complex.I) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twistI_apply,
    Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
  have h : (n : ℂ) ^ ((T : ℂ) * Complex.I) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  field_simp

theorem twistI_hasSum {T : ℝ} {a : Coeff} {s x : ℂ}
    (h : LSeriesHasSum a (s - (T : ℂ) * Complex.I) x) : LSeriesHasSum (twistI T a) s x := by
  unfold LSeriesHasSum at *
  rw [twistI_term]
  exact h

theorem cpow_I_pow (p j : ℕ) (T : ℝ) :
    ((p ^ j : ℕ) : ℂ) ^ ((T : ℂ) * Complex.I) = ((p : ℂ) ^ ((T : ℂ) * Complex.I)) ^ j := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem twistI_euler {a : Coeff} (ha : Euler a) (T : ℝ) : Euler (twistI T a) := by
  obtain ⟨θ, C, hθ, hC, hp⟩ := ha
  refine ⟨θ, C, hθ, hC, fun p hp' => ?_⟩
  obtain ⟨b, hb1, hb, hs⟩ := hp p hp'
  have hp0 : p ≠ 0 := hp'.ne_zero
  set w := (p : ℂ) ^ ((T : ℂ) * Complex.I) with hw
  have hwn : ‖w‖ = 1 := norm_natCast_cpow_I hp0 T
  refine ⟨fun j => b j * w ^ j, by simp [hb1, hw], fun j hj => ?_, fun z hz => ?_⟩
  · rw [norm_mul, norm_pow, hwn, one_pow, mul_one]
    exact hb j hj
  · have hz' : ‖w * z‖ < (p : ℝ)⁻¹ := by rwa [norm_mul, hwn, one_mul]
    obtain ⟨l, h1, h2⟩ := hs (w * z) hz'
    refine ⟨l, ?_, ?_⟩
    · convert h1 using 1
      funext j
      rw [mul_pow]
      ring
    · convert h2 using 1
      funext j
      rw [twistI_apply, cpow_I_pow, mul_pow]
      ring

theorem cmult_apply {c : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    cmult c n = n.factorization.prod fun p k => c p ^ k := by
  change (if n = 0 then 0 else _) = _
  rw [ite_eq_right hn]

theorem cmult_mul (c : ℕ → ℂ) (m n : ℕ) : cmult c (m * n) = cmult c m * cmult c n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [cmult_apply (mul_ne_zero hm hn), cmult_apply hm, cmult_apply hn,
    Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem cmult_one (c : ℕ → ℂ) : cmult c 1 = 1 := by
  rw [cmult_apply one_ne_zero]
  simp

theorem cmult_mult (c : ℕ → ℂ) : (cmult c).IsMultiplicative :=
  ⟨cmult_one c, fun {m n} _ => cmult_mul c m n⟩

theorem cmult_prime_pow (c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cmult c (p ^ k) = c p ^ k := by
  rw [cmult_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

theorem cmult_prime (c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : cmult c p = c p := by
  simpa using cmult_prime_pow c hp 1

theorem cmult_norm_le {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) (n : ℕ) :
    ‖cmult c n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [cmult_apply hn, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p hp
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hc p (Nat.prime_of_mem_primeFactors
    (by simpa using hp)))

theorem cmult_ramanujan {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) :
    Ramanujan (cmult c) := by
  intro ε hε
  refine ⟨1, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow hε.ne']
  apply (cmult_norm_le hc n).trans
  rw [one_mul]
  exact one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hε.le

theorem cmult_euler {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) : Euler (cmult c) := by
  refine ⟨0, 1, by norm_num, one_pos, fun p hp => ?_⟩
  refine ⟨fun j => c p ^ j / j, by simp [cmult_prime c hp], fun j hj => ?_, fun z hz => ?_⟩
  · rw [norm_div, norm_pow, Complex.norm_natCast, mul_zero, rpow_zero, mul_one]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    calc ‖c p‖ ^ j / (j : ℝ) ≤ 1 / 1 :=
          div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) (hc p hp)) zero_lt_one hj'
      _ = 1 := by norm_num
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hw : ‖c p * z‖ < 1 := by
      rw [norm_mul]
      calc ‖c p‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hc p hp) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hz.trans (inv_lt_one_of_one_lt₀ hp1)
    have hl := Complex.hasSum_taylorSeries_neg_log hw
    refine ⟨-Complex.log (1 - c p * z), ?_, ?_⟩
    · have h0 := (hasSum_nat_add_iff' 1).mpr hl
      simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h0
      convert h0 using 1
      funext j
      push_cast
      rw [mul_pow]
      ring
    · have hne : 1 - c p * z ≠ 0 := by
        intro h
        have : c p * z = 1 := by linear_combination -h
        rw [this, norm_one] at hw
        exact lt_irrefl _ hw
      rw [Complex.exp_neg, Complex.exp_log hne]
      convert hasSum_geometric_of_norm_lt_one hw using 1
      funext j
      rw [cmult_prime_pow c hp, mul_pow]

theorem globalEuler_of_local {a : Coeff} (hm : a.IsMultiplicative) (hr : Ramanujan a)
    (he : Euler a) : GlobalEuler a := by
  classical
  obtain ⟨θ,C,hθ,hC,hp⟩ := he
  choose! b hb using hp
  refine ⟨θ,C,b,hθ,hC,fun p h => (hb p h).2.1,fun s hs => ?_⟩
  have hf := logTerm_summable (a := a) (b := b) hr hθ hC
    (fun p h => ⟨(hb p h).1,(hb p h).2.1⟩) hs
  have hu : Summable (LSeries.term a s) := hr.summable hs
  have hh := hasProd_of_LSeries hm (s := s) hu.hasSum
  refine ⟨hf,hh.unique ((exp_log_product hf).congr_fun ?_)⟩
  intro p
  rw [← localSeries_eval]
  obtain ⟨l,h₁,h₂⟩ := (hb _ p.property).2.2 _ (prime_power_lt p.property hs)
  rw [localSeries,logFactor,localLog,h₁.tsum_eq,h₂.tsum_eq]

def Archimedean.ofFamily {ι : Type} [Fintype ι] (Q : ℝ) (hQ : 0 < Q) (w : ι → ℝ) (μ : ι → ℂ)
    (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ) (hω : ‖ω‖ = 1) : Archimedean where
  Q := Q
  hQ := hQ
  r := Fintype.card ι
  weight := fun j => w ((Fintype.equivFin ι).symm j)
  shift := fun j => μ ((Fintype.equivFin ι).symm j)
  hw := fun _ => hw _
  hs := fun _ => hμ _
  root := ω
  hr := hω

theorem Archimedean.ofFamily_factor {ι : Type} [Fintype ι] (Q : ℝ) (hQ : 0 < Q) (w : ι → ℝ)
    (μ : ι → ℂ) (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ) (hω : ‖ω‖ = 1) (s : ℂ) :
    (Archimedean.ofFamily Q hQ w μ hw hμ ω hω).factor s =
      (Q : ℂ) ^ s * ∏ i, Complex.Gamma (w i * s + μ i) := by
  unfold Archimedean.factor Archimedean.ofFamily
  congr 1
  exact Equiv.prod_comp (Fintype.equivFin ι).symm (fun i => Complex.Gamma (w i * s + μ i))

theorem Archimedean.ofFamily_degree {ι : Type} [Fintype ι] (Q : ℝ) (hQ : 0 < Q) (w : ι → ℝ)
    (μ : ι → ℂ) (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ) (hω : ‖ω‖ = 1) :
    (Archimedean.ofFamily Q hQ w μ hw hμ ω hω).degree = 2 * ∑ i, w i := by
  unfold Archimedean.degree Archimedean.ofFamily
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin ι).symm w

theorem finiteOrder_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (ho : FiniteOrder g) (z : ℂ) :
    FiniteOrder (dslope g z) := by
  obtain ⟨C, hC, d, hd⟩ := ho
  have hc : Continuous (dslope g z) := continuousOn_univ.mp
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
      hg.differentiableOn).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨K, hKd⟩ : ∃ K, K = |M| + ‖g z‖ + 1 := ⟨_, rfl⟩
  have hK : 1 ≤ K := by rw [hKd]; linarith [abs_nonneg M, norm_nonneg (g z)]
  refine ⟨C + Real.log K, by linarith [Real.log_nonneg hK], d, fun s => ?_⟩
  have hs1 : 1 ≤ (1 + ‖s‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg s])
  have hb : ‖dslope g z s‖ ≤ K * exp (C * (1 + ‖s‖) ^ d) := by
    have he1 : 1 ≤ exp (C * (1 + ‖s‖) ^ d) := one_le_exp (by positivity)
    by_cases hs : s ∈ Metric.closedBall z 1
    · calc ‖dslope g z s‖ ≤ M := hM s hs
        _ ≤ K := by rw [hKd]; linarith [le_abs_self M, norm_nonneg (g z)]
        _ ≤ K * exp (C * (1 + ‖s‖) ^ d) := le_mul_of_one_le_right (by linarith) he1
    · have hne : s ≠ z := by rintro rfl; exact hs (Metric.mem_closedBall_self zero_le_one)
      have hd1 : 1 < ‖s - z‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hs
      rw [dslope_of_ne _ hne, slope_def_field, norm_div]
      rw [div_le_iff₀ (by linarith)]
      have hgz : ‖g z‖ ≤ ‖g z‖ * exp (C * (1 + ‖s‖) ^ d) :=
        le_mul_of_one_le_right (norm_nonneg _) he1
      have hK' : 1 + ‖g z‖ ≤ K := by rw [hKd]; linarith [abs_nonneg M]
      calc ‖g s - g z‖ ≤ ‖g s‖ + ‖g z‖ := norm_sub_le _ _
        _ ≤ exp (C * (1 + ‖s‖) ^ d) + ‖g z‖ * exp (C * (1 + ‖s‖) ^ d) := add_le_add (hd s) hgz
        _ ≤ K * exp (C * (1 + ‖s‖) ^ d) * ‖s - z‖ := by
            have hE0 := exp_pos (C * (1 + ‖s‖) ^ d)
            have h1 := mul_le_mul_of_nonneg_right hK' hE0.le
            have h2 : K * exp (C * (1 + ‖s‖) ^ d) ≤ K * exp (C * (1 + ‖s‖) ^ d) * ‖s - z‖ :=
              le_mul_of_one_le_right (by positivity) hd1.le
            linarith
  have hKe : K ≤ exp (Real.log K * (1 + ‖s‖) ^ d) :=
    calc K = exp (Real.log K) := (exp_log (by linarith)).symm
      _ ≤ exp (Real.log K * (1 + ‖s‖) ^ d) :=
          exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg hK) hs1)
  calc ‖dslope g z s‖ ≤ K * exp (C * (1 + ‖s‖) ^ d) := hb
    _ ≤ exp (Real.log K * (1 + ‖s‖) ^ d) * exp (C * (1 + ‖s‖) ^ d) :=
        mul_le_mul_of_nonneg_right hKe (exp_pos _).le
    _ = exp ((C + Real.log K) * (1 + ‖s‖) ^ d) := by rw [← exp_add]; ring_nf

theorem strip_equation {A : Archimedean} {g X : ℂ → ℂ} {c ω : ℂ} (hc : c ≠ 0)
    (he : ∀ s : ℂ, 0 < s.re → s.re < 1 → A.factor s * g s = c * X s)
    (hX : ∀ s : ℂ, 0 < s.re → s.re < 1 → X s = ω * conj (X (1 - conj s)))
    (hroot : A.root = ω * c / conj c) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      A.factor s * g s = A.root * conj (A.factor (1 - conj s) * g (1 - conj s)) := by
  intro s h1 h2
  have h1' : 0 < (1 - conj s).re := by simp; linarith
  have h2' : (1 - conj s).re < 1 := by simp; linarith
  have hcc : conj c ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc
  rw [he s h1 h2, he _ h1' h2', hroot, hX s h1 h2, map_mul]
  field_simp

theorem norm_div_conj {c : ℂ} (hc : c ≠ 0) : ‖c / conj c‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hc)]

structure Polar (e : Coeff) (B : Archimedean) (z : ℂ) (h : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ h
  order : FiniteOrder h
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum e s (h s / (s - z))
  equation : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    B.factor s * h s = B.root * conj (B.factor (1 - conj s) * h (1 - conj s))

theorem Continuation.absorb {a e : Coeff} {A B A' : Archimedean} {m : ℕ} {g h : ℂ → ℂ} {z K : ℂ}
    (hP : Continuation a A m g) (hE : Polar e B z h) (hz : g z = 0) (hzr : z.re ≤ 0)
    (hK : K ≠ 0)
    (hA : ∀ s : ℂ, 0 < s.re → s.re < 1 → A'.factor s = K * (s - z) * A.factor s * B.factor s)
    (hroot : A'.root = A.root * B.root * (K / conj K)) :
    Continuation (a * e) A' m (fun s => dslope g z s * h s) := by
  have hdz : ∀ s, s ≠ z → dslope g z s = g s / (s - z) := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, hz, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ)
      Filter.univ_mem).mpr hP.entire.differentiableOn)).mul hE.entire
  · exact (finiteOrder_dslope hP.entire hP.order z).mul hE.order
  · intro s hs
    have hsz : s ≠ z := by intro h; rw [h] at hs; linarith
    have := ArithmeticFunction.LSeriesHasSum_mul (hP.series s hs) (hE.series s hs)
    convert this using 1
    rw [hdz s hsz]
    ring
  · intro s h1 h2
    have h1' : 0 < (1 - conj s).re := by simp; linarith
    have h2' : (1 - conj s).re < 1 := by simp; linarith
    have hsz : s - z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsz' : (1 - conj s) - z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [hA s h1 h2, hA _ h1' h2', hdz s (sub_ne_zero.mp hsz), hdz _ (sub_ne_zero.mp hsz'), hroot]
    have e1 := hP.equation s h1 h2
    have e2 := hE.equation s h1 h2
    have hKc : conj K ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hK
    set u := 1 - conj s
    have hcz : conj u - conj z ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hsz'
    calc K * (s - z) * A.factor s * B.factor s * (g s / (s - z) * h s / (s - 1) ^ m)
        = K * (A.factor s * (g s / (s - 1) ^ m)) * (B.factor s * h s) := by
          field_simp
      _ = K * (A.root * conj (A.factor u * (g u / (u - 1) ^ m))) *
            (B.root * conj (B.factor u * h u)) := by rw [e1, e2]
      _ = _ := by
          simp only [map_mul, map_div₀, map_sub, map_pow]
          field_simp

theorem qg_const (a : ℂ) : QuadraticGrowth (fun _ => a) := by
  refine ⟨1 + ‖a‖, by positivity, fun z => ?_⟩
  have h : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  exact (by linarith [Real.add_one_le_exp ‖a‖] : ‖a‖ ≤ exp ‖a‖).trans
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr h)]))

theorem qg_add {f g : ℂ → ℂ} (hf : QuadraticGrowth f) (hg : QuadraticGrowth g) :
    QuadraticGrowth (fun z => f z + g z) := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨C + D + 1, by positivity, fun z => ?_⟩
  set X := (1 + ‖z‖) ^ 2
  have hX : 1 ≤ X := by nlinarith [norm_nonneg z]
  have e1 : exp (C * X) ≤ exp ((C + D) * X) := exp_le_exp.mpr (by nlinarith)
  have e2 : exp (D * X) ≤ exp ((C + D) * X) := exp_le_exp.mpr (by nlinarith)
  have e3 : (2 : ℝ) ≤ exp X := by linarith [Real.add_one_le_exp X]
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ 2 * exp ((C + D) * X) := by linarith [h1 z, h2 z]
    _ ≤ exp X * exp ((C + D) * X) := mul_le_mul_of_nonneg_right e3 (exp_pos _).le
    _ = exp ((C + D + 1) * X) := by rw [← exp_add]; ring_nf

theorem qg_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ S, QuadraticGrowth (f i)) :
    QuadraticGrowth (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using qg_const 0
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact qg_add (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem qg_affine {f : ℂ → ℂ} (hf : QuadraticGrowth f) (a b : ℂ) :
    QuadraticGrowth (fun z => f (a * z + b)) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C * (1 + ‖a‖ + ‖b‖) ^ 2, by positivity, fun z => (h _).trans (exp_le_exp.mpr ?_)⟩
  rw [mul_assoc, ← mul_pow]
  have he : 1 + ‖a * z + b‖ ≤ (1 + ‖a‖ + ‖b‖) * (1 + ‖z‖) := by
    have := norm_add_le (a * z) b
    rw [norm_mul] at this
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg z, mul_nonneg (norm_nonneg b) (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hC.le

theorem qg_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) : QuadraticGrowth (fun z => (x : ℂ) ^ (c * z)) := by
  have := qg_affine (cpow_neg_growth hx) (-c) 0
  convert this using 2 with z
  congr 1
  ring

theorem conj_cpow_real {x : ℝ} (hx : 0 ≤ x) (w : ℂ) : conj ((x : ℂ) ^ w) = (x : ℂ) ^ conj w := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_pos.ne),
    Complex.conj_ofReal]

end Selberg
