module

public import SelbergOrthogonality.Prescription.Theorem
public import SelbergOrthogonality.ShortPrimes.Mertens
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate Topology InnerProductSpace

namespace Selberg.Prescription

def primeHarmonic (x : ℝ) : ℝ := ∑ p ∈ primesTo x, 1 / (p : ℝ)

theorem primeHarmonic_asymptotic :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |primeHarmonic x - Real.log (Real.log x)| ≤ C := by
  obtain ⟨B, hB⟩ := Selberg.ShortPrimes.mertens_second
  refine ⟨|B| + 1, ?_⟩
  filter_upwards [hB.eventually (Metric.closedBall_mem_nhds B one_pos)] with x hx
  rw [Real.dist_eq] at hx
  change |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x)| ≤ |B| + 1
  have h := abs_add_le ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
    Real.log (Real.log x) - B) B
  rw [sub_add_cancel] at h
  linarith

section Discrepancy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_nonpos_pairing {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    {M : E} (hM : M ∈ closure (convexHull ℝ S)) (v : E) :
    ∃ z ∈ S, ⟪v, z - M⟫_ℝ ≤ 0 := by
  let f (z : E) : ℝ := ⟪v, z - M⟫_ℝ
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
  let H := {y : E | f z ≤ f y}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change f z ≤ f (a • x + b • y)
    change f z ≤ f x at hx
    change f z ≤ f y at hy
    have he : a • x + b • y - M = a • (x - M) + b • (y - M) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have hf' : f (a • x + b • y) = a * f x + b * f y := by
      simp only [f, he, inner_add_right, real_inner_smul_right]
    rw [hf']
    calc
      f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
      _ ≤ a * f x + b * f y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hc : IsClosed H := isClosed_le continuous_const hf
  have hsub : S ⊆ H := fun y hy => hmin hy
  have hh := closure_minimal (convexHull_min hsub hH) hc hM
  change f z ≤ f M at hh
  exact ⟨z, hz, by simpa [f] using hh⟩

theorem exists_convex_discrepancy {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    {M : E} (hM : M ∈ closure (convexHull ℝ S))
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    ∃ (C : ℝ) (z : ℕ → E), 0 ≤ C ∧ (∀ n, z n ∈ S) ∧
      ∀ n, ‖∑ k ∈ range n, w k • (z k - M)‖ ^ 2 ≤ C * ∑ k ∈ range n, (w k)^2 := by
  classical
  let f (z : E) : ℝ := ‖z - M‖ ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
  choose sel hsel hinner using exists_nonpos_pairing hS hne hM
  let e (n : ℕ) : E := Nat.rec 0 (fun n prev => prev + w n • (sel prev - M)) n
  let z (n : ℕ) := sel (e n)
  have he (n : ℕ) : e n = ∑ k ∈ range n, w k • (z k - M) := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      rw [sum_range_succ, ← ih]
  refine ⟨f y, z, by unfold f; positivity, fun n => hsel (e n), fun n => ?_⟩
  rw [← he]
  induction n with
  | zero => simp [e]
  | succ n ih =>
    change ‖e n + w n • (z n - M)‖ ^ 2 ≤ f y * ∑ k ∈ range (n + 1), (w k)^2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hw n),
      mul_pow, sum_range_succ, mul_add]
    have hp := hinner (e n)
    have hb : f (z n) ≤ f y := hmax (hsel (e n))
    change ‖z n - M‖ ^ 2 ≤ f y at hb
    have hcross : 2 * (w n * ⟪e n, z n - M⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (hw n) hp)
    exact add_le_add (add_le_of_le_of_nonpos ih hcross)
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hb (sq_nonneg (w n)))

end Discrepancy

def rankOne {ι : Type*} (v : ι → ℂ) : ι → ι → ℂ :=
  fun i j => v i * conj (v j)

def box (ι : Type*) (d : ℝ) : Set (ι → ℂ) :=
  {v | ∀ i, ‖v i‖ ≤ d}

def realBox (ι : Type*) (d : ℝ) : Set (ι → ℂ) :=
  {v | v ∈ box ι d ∧ ∀ i, (v i).im = 0}

def hull (ι : Type*) (d : ℝ) : Set (ι → ι → ℂ) :=
  closure (convexHull ℝ (rankOne '' box ι d))

def realHull (ι : Type*) (d : ℝ) : Set (ι → ι → ℂ) :=
  closure (convexHull ℝ (rankOne '' realBox ι d))

theorem pairingMatrix_mem_profile_hull {ι : Type*} {a : ι → Coeff}
    {V : Set (ι → ℂ)} (hb : ∀ p, Nat.Prime p → (fun i => a i p) ∈ V)
    {M : ι → ι → ℂ}
    (hlim : Tendsto (fun x : ℝ => fun i j =>
      (primeHarmonic x)⁻¹ • corr (a i) (a j) x) atTop (𝓝 M)) :
    M ∈ closure (convexHull ℝ (rankOne '' V)) := by
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  apply subset_closure
  let w (p : ℕ) : ℝ := 1 / p
  let z (p : ℕ) (i j : ι) : ℂ := a i p * conj (a j p)
  have hp₂ : 2 ∈ primesTo x := mem_primesTo_aux.mpr ⟨Nat.prime_two, by simpa using hx⟩
  have hpos : 0 < ∑ p ∈ primesTo x, w p :=
    sum_pos' (fun p _ => by unfold w; positivity) ⟨2, hp₂, by norm_num [w]⟩
  let S : Set (ι → ι → ℂ) := rankOne '' V
  have hc := (primesTo x).centerMass_mem_convexHull (s := S) (w := w) (z := z)
    (fun p _ => by unfold w; positivity) hpos
    (fun p hp => show z p ∈ S from ⟨fun i => a i p, hb p (mem_primesTo_aux.mp hp).1, rfl⟩)
  convert hc using 1
  ext i j
  simp only [primeHarmonic, Finset.centerMass, Pi.smul_apply, Finset.sum_apply, corr, w, z,
    Complex.real_smul, div_eq_mul_inv, one_mul, Complex.ofReal_inv]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem pairingMatrix_tendsto
    {ι : Type*} {a : ι → Coeff} {M : ι → ι → ℂ}
    (herror : ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ‖corr (a i) (a j) x - Real.log (Real.log x) • M i j‖ ≤ C) :
    Tendsto (fun x : ℝ => fun i j =>
      (primeHarmonic x)⁻¹ • corr (a i) (a j) x) atTop (𝓝 M) := by
  obtain ⟨B, hB⟩ := primeHarmonic_asymptotic
  have hlog : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdiv : Tendsto primeHarmonic atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right atTop (-B) hlog)
    filter_upwards [hB] with x hx
    linarith [(abs_le.mp hx).1]
  have hinv : Tendsto (fun x => (primeHarmonic x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨C, hC⟩ := herror i j
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' (a := fun x => |(primeHarmonic x)⁻¹| * (C + B * ‖M i j‖)) ?_ ?_
  · filter_upwards [hB, hC, hdiv.eventually_gt_atTop 0] with x hb hc hx
    have he : (primeHarmonic x)⁻¹ • corr (a i) (a j) x - M i j =
      (primeHarmonic x)⁻¹ • (corr (a i) (a j) x - primeHarmonic x • M i j) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
    rw [he, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← sub_add_sub_cancel (corr (a i) (a j) x) (Real.log (Real.log x) • M i j)]
    refine (norm_add_le _ _).trans (add_le_add hc ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · simpa using hinv.abs.mul_const (C + B * ‖M i j‖)

def reciprocalPrime (n : ℕ) : ℝ :=
  if n.Prime then 1 / n else 0

theorem reciprocalPrime_sq_summable :
    Summable (fun n : ℕ => reciprocalPrime n ^ 2) := by
  apply (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).of_nonneg_of_le
    (fun n => sq_nonneg _)
  intro n
  by_cases h : n.Prime
  · simp [reciprocalPrime, h, Real.rpow_neg (Nat.cast_nonneg n)]
  · simp [reciprocalPrime, h]

theorem exists_profile_in {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Set (ι → ℂ)} (hc : IsCompact V)
    (hne : V.Nonempty) {M : ι → ι → ℂ}
    (hM : M ∈ closure (convexHull ℝ (rankOne '' V))) :
    ∃ v : ℕ → ι → ℂ, (∀ p, v p ∈ V) ∧
      ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖(∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
            Real.log (Real.log x) • M i j‖ ≤ C := by
  let E := EuclideanSpace ℂ (ι × ι)
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let pack : (ι → ι → ℂ) →ₗ[ℝ] E :=
    { toFun := fun P => WithLp.toLp 2 (fun ij : ι × ι => P ij.1 ij.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpcont : Continuous pack :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
  let S := rankOne '' V
  have hscomp : IsCompact (pack '' S) := by
    rw [show pack '' S = (pack ∘ rankOne) '' V from (Set.image_comp _ _ _).symm]
    refine hc.image (hpcont.comp ?_)
    unfold rankOne
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))
  have hsne : (pack '' S).Nonempty := (hne.image rankOne).image pack
  have hM' : pack M ∈ closure (convexHull ℝ (pack '' S)) := by
    rw [← pack.image_convexHull]
    exact image_closure_subset_closure_image hpcont ⟨M, hM, rfl⟩
  obtain ⟨A, z, hA, hz, hbound⟩ := exists_convex_discrepancy hscomp hsne hM'
    reciprocalPrime (fun n => by unfold reciprocalPrime; split <;> positivity)
  have hrep (n : ℕ) : ∃ v : ι → ℂ, v ∈ V ∧ pack (rankOne v) = z n := by
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hz n
    exact ⟨v, hv, he⟩
  choose v hv hv' using hrep
  let B := ∑' n : ℕ, reciprocalPrime n ^ 2
  have hB : 0 ≤ B := tsum_nonneg (fun _ => sq_nonneg _)
  have hdis (n : ℕ) (i j : ι) :
      ‖∑ p ∈ range n, reciprocalPrime p • (rankOne (v p) i j - M i j)‖ ≤
        Real.sqrt (A * B) := by
    let D : E := ∑ p ∈ range n, reciprocalPrime p • (z p - pack M)
    have hD : ‖D‖^2 ≤ A * B :=
      (hbound n).trans (mul_le_mul_of_nonneg_left
        (reciprocalPrime_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)) hA)
    have hnorm : ‖D‖ ≤ Real.sqrt (A * B) := by
      nlinarith [Real.sq_sqrt (mul_nonneg hA hB), norm_nonneg D, Real.sqrt_nonneg (A * B)]
    have he : D (i,j) = ∑ p ∈ range n, reciprocalPrime p • (rankOne (v p) i j - M i j) := by
      let ev : E →ₗ[ℂ] ℂ := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : ι × ι => ℂ) (i,j)
      change ev (∑ p ∈ range n, reciprocalPrime p • (z p - pack M)) = _
      rw [map_sum]
      apply sum_congr rfl
      intro p _
      rw [← hv']
      rfl
    rw [← he]
    exact (PiLp.norm_apply_le D (i,j)).trans hnorm
  obtain ⟨C, hC⟩ := primeHarmonic_asymptotic
  refine ⟨v, hv, fun i j => ⟨Real.sqrt (A * B) + C * ‖M i j‖, ?_⟩⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x hx hx'
  have hP : (range (⌊x⌋₊ + 1)).filter Nat.Prime = primesTo x := by
    ext p
    simp only [mem_filter, mem_range, mem_primesTo_aux, Nat.lt_succ_iff]
    exact ⟨fun hp => ⟨hp.2, (Nat.cast_le.mpr hp.1).trans (Nat.floor_le hx')⟩,
      fun hp => ⟨Nat.le_floor hp.2, hp.1⟩⟩
  have hh : ‖(∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
      primeHarmonic x • M i j‖ ≤ Real.sqrt (A * B) := by
    have he : (∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
        primeHarmonic x • M i j =
        ∑ p ∈ range (⌊x⌋₊ + 1), reciprocalPrime p • (rankOne (v p) i j - M i j) := by
      rw [primeHarmonic, sum_smul, ← sum_sub_distrib, ← hP, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime
      · simp [hp, reciprocalPrime, rankOne, Complex.real_smul, div_eq_mul_inv]
        ring
      · simp [hp, reciprocalPrime]
    rw [he]
    exact hdis _ _ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (primeHarmonic x • M i j) _).trans
    (add_le_add hh ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem box_compact {ι : Type*} [Fintype ι] (d : ℝ) :
    IsCompact (box ι d) := by
  convert isCompact_univ_pi (fun _ : ι => isCompact_closedBall (0 : ℂ) d) using 1
  ext v
  simp [box, Metric.mem_closedBall, dist_zero_right]

theorem exists_pairing_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd : 0 ≤ d) {M : ι → ι → ℂ} (hM : M ∈ hull ι d) :
    ∃ v : ℕ → ι → ℂ, (∀ p i, ‖v p i‖ ≤ d) ∧
      ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖(∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
            Real.log (Real.log x) • M i j‖ ≤ C :=
  exists_profile_in (box_compact d) ⟨0, fun _ => by simpa using hd⟩ hM

theorem exists_real_pairing_profile {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℝ} (hd : 0 ≤ d) {M : ι → ι → ℂ} (hM : M ∈ realHull ι d) :
    ∃ v : ℕ → ι → ℂ, (∀ p i, ‖v p i‖ ≤ d) ∧
      (∀ p i, (v p i).im = 0) ∧
      ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖(∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
            Real.log (Real.log x) • M i j‖ ≤ C := by
  have hclosed : IsClosed {v : ι → ℂ | ∀ i, (v i).im = 0} := by
    rw [show {v : ι → ℂ | ∀ i, (v i).im = 0} = ⋂ i, {v : ι → ℂ | (v i).im = 0} by
      ext v; simp]
    exact isClosed_iInter fun i =>
      isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const
  have hc : IsCompact (realBox ι d) :=
    (box_compact d).inter_right hclosed
  obtain ⟨v, hv, hpair⟩ := exists_profile_in hc
    ⟨0, fun _ => by simpa using hd, fun _ => Complex.zero_im⟩ hM
  exact ⟨v, fun p => (hv p).1, fun p => (hv p).2, hpair⟩

theorem rangeSet_eq (d N : ℕ) : rangeSet d N = hull (Fin N) d := by
  rw [rangeSet, closedConvexHull_eq_closure_convexHull, hull]
  congr 2
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, by ext i j; simp [rankOne, Matrix.vecMulVec_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, by ext i j; simp [rankOne, Matrix.vecMulVec_apply]⟩

theorem realRangeSet_eq (d N : ℕ) : realRangeSet d N = realHull (Fin N) d := by
  rw [realRangeSet, closedConvexHull_eq_closure_convexHull, realHull]
  congr 2
  ext M
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun j => (w j : ℂ), ⟨fun j => ?_, fun j => Complex.ofReal_im _⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hw j
    · ext i j; simp [rankOne, Matrix.vecMulVec_apply]
  · rintro ⟨v, ⟨hb, hi⟩, rfl⟩
    have hv : ∀ j, v j = ((v j).re : ℂ) := fun j => Complex.ext rfl (by simp [hi j])
    refine ⟨fun j => (v j).re, fun j => (Complex.abs_re_le_norm _).trans (hb j), ?_⟩
    ext i j
    simp only [rankOne, Matrix.vecMulVec_apply]
    rw [hv i, hv j, Complex.conj_ofReal]
    simp

theorem prime_eq_sum_of_unitEuler {d : ℕ} {a : Coeff} {α : ℕ → Fin d → ℂ}
    (h : UnitEuler d a α) {p : ℕ} (hp : p.Prime) : a p = ∑ j, α p j := by
  obtain ⟨hn, hinj⟩ := h.1 p hp
  obtain ⟨-, h0, h1, -, hr⟩ := prodLinear_data (α p) hinj hn rfl
  have hU : UnitPoly (∏ j, (1 - Polynomial.C (α p j) * Polynomial.X)) := ⟨h0, hr⟩
  obtain ⟨c0, c1⟩ := coeff_inv_unit hU
  rw [coe_prod_linear] at c0 c1
  rw [h.2, eulerCoeff_prime hp c0, unitFactor, c1, h1, neg_neg]

theorem prime_norm_le_of_unitEuler {d : ℕ} {a : Coeff} {α : ℕ → Fin d → ℂ}
    (h : UnitEuler d a α) {p : ℕ} (hp : p.Prime) : ‖a p‖ ≤ d := by
  rw [prime_eq_sum_of_unitEuler h hp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun j _ => (h.1 p hp).1 j]
  simp

theorem herror_of_sumAsymp {N : ℕ} {F : Fin N → Coeff} {M : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i j, SumAsymp (F i) (F j) (M i j) loglog) :
    ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ‖corr (F i) (F j) x - Real.log (Real.log x) • M i j‖ ≤ C := by
  intro i j
  obtain ⟨C, hC⟩ := h i j
  refine ⟨C, hC.mono fun x hx => ?_⟩
  rw [Complex.real_smul, mul_comm]
  exact hx

theorem range_necessary {d N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {F : Fin N → Coeff}
    (hF : Realizes d N M F) : M ∈ rangeSet d N := by
  obtain ⟨-, -, -, hunit, hasymp⟩ := hF
  rw [rangeSet_eq]
  apply pairingMatrix_mem_profile_hull (V := box (Fin N) d)
    (fun p hp i => by
      obtain ⟨α, hα⟩ := hunit i
      exact prime_norm_le_of_unitEuler hα hp)
    (pairingMatrix_tendsto (herror_of_sumAsymp hasymp))

theorem range_necessary_real {d N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {F : Fin N → Coeff}
    (hF : Realizes d N M F) (hR : ∀ j, RealCoeff (F j)) : M ∈ realRangeSet d N := by
  obtain ⟨-, -, -, hunit, hasymp⟩ := hF
  rw [realRangeSet_eq]
  apply pairingMatrix_mem_profile_hull (V := realBox (Fin N) d)
    (fun p hp => ⟨fun i => by
      obtain ⟨α, hα⟩ := hunit i
      exact prime_norm_le_of_unitEuler hα hp, fun i => hR i p⟩)
    (pairingMatrix_tendsto (herror_of_sumAsymp hasymp))

theorem sum_primesTo_le_tsum {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (hs : Summable fun p : Nat.Primes => g p) (x : ℝ) :
    ∑ p ∈ primesTo x, g p ≤ ∑' p : Nat.Primes, g p := by
  have h := Summable.sum_le_tsum (f := fun p : Nat.Primes => g p)
    ((primesTo x).subtype Nat.Prime) (fun p _ => hg p) hs
  calc ∑ p ∈ primesTo x, g p = ∑ i ∈ (primesTo x).subtype Nat.Prime, g i :=
        (Finset.sum_subtype_of_mem g (fun p hp => (mem_primesTo_aux.mp hp).1)).symm
    _ ≤ _ := h

theorem range_construct {extra : Coeff → Prop} (hmain : MainTheorem extra) {d N : ℕ}
    (hd : 5 ≤ d)
    {M : Matrix (Fin N) (Fin N) ℂ} {v : ℕ → Fin N → ℂ} (hv : ∀ p i, ‖v p i‖ ≤ d)
    (hpair : ∀ i j, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ‖(∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
        Real.log (Real.log x) • M i j‖ ≤ C) :
    ∃ F, Realizes d N M F ∧ SameEntireFE d F ∧
      ((∀ p i, (v p i).im = 0) → ∀ j, RealCoeff (F j)) ∧ ∀ j, extra (F j) := by
  obtain ⟨F, ⟨hinj, hprim, hFE', hunit, hsum⟩, hreal, hex⟩ :=
    prescription_core hmain hd (fun j p => v p j) (fun j p _ => hv p j)
  refine ⟨F, ⟨hinj, hprim, fun j => ?_, hunit, fun i j => ?_⟩, hFE',
    fun h j => hreal j (fun p _ => h p j), hex⟩
  · obtain ⟨A, hA, hcont⟩ := hFE'
    obtain ⟨g, hg⟩ := hcont j
    exact ⟨A, 0, g, hg, hA⟩
  · obtain ⟨C, hC⟩ := hpair i j
    let g : ℕ → ℝ := fun p => ‖F i p * conj (F j p) - v p i * conj (v p j)‖ / p
    have hg : ∀ p, 0 ≤ g p := fun p => by positivity
    refine ⟨(∑' p : Nat.Primes, g p) + C, hC.mono fun x hx => ?_⟩
    have hsplit : corr (F i) (F j) x - M i j * ((loglog x : ℝ) : ℂ) =
        (∑ p ∈ primesTo x, (F i p * conj (F j p) - v p i * conj (v p j)) / (p : ℂ)) +
        ((∑ p ∈ primesTo x, v p i * conj (v p j) / (p : ℂ)) -
          Real.log (Real.log x) • M i j) := by
      simp only [corr, Complex.real_smul, sub_div, Finset.sum_sub_distrib, loglog]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ hx)
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (sum_primesTo_le_tsum hg ?_ x)
    · rw [norm_div, Complex.norm_natCast]
    · exact hsum i j

theorem rangeConstruction_of_main {extra : Coeff → Prop} (hmain : MainTheorem extra) :
    RangeConstruction fun _ => extra := by
  intro d N hd _ M _
  constructor
  · intro hMem
    rw [rangeSet_eq] at hMem
    obtain ⟨v, hv, hpair⟩ := exists_pairing_profile (Nat.cast_nonneg d) hMem
    obtain ⟨F, hR, hS, -, hex⟩ := range_construct hmain hd hv hpair
    exact ⟨F, hR, hS, hex⟩
  · intro hMem
    rw [realRangeSet_eq] at hMem
    obtain ⟨v, hv, hvr, hpair⟩ := exists_real_pairing_profile (Nat.cast_nonneg d) hMem
    obtain ⟨F, hR, hS, hreal, hex⟩ := range_construct hmain hd hv hpair
    exact ⟨F, hR, hS, hreal hvr, hex⟩

theorem range_of_main (hmain : MainTheorem fun _ => True) : RangeTheorem :=
  ⟨fun _ _ _ _ _ _ => ⟨fun ⟨_, hF⟩ => range_necessary hF,
    fun ⟨_, hF, hR⟩ => range_necessary_real hF hR⟩, rangeConstruction_of_main hmain⟩

end Selberg.Prescription
