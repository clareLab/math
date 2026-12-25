module

public import SelbergOrthogonality.Boundary.Natural
public import SelbergOrthogonality.Boundary.PrimeSums
public import SelbergOrthogonality.Boundary.Convolution
public import SelbergOrthogonality.Boundary.Growth
public import SelbergOrthogonality.Prescription.Theorem

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Boundary

open Prescription

def bpoint (N : ℕ) (i : Fin N) (p : ℕ) : ℂ :=
  if p = 2 then presWeight N i else ((tval i p : ℝ) : ℂ)

theorem bpoint_ok {d N : ℕ} (hd : 5 ≤ d) (i : Fin N) : PointsOK d (bpoint N i) := by
  intro p hp _
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases h2 : p = 2
  · rw [bpoint, ite_eq_left h2]
    have := presWeight_norm i
    exact ⟨by linarith, fun h => by omega⟩
  · rw [bpoint, ite_eq_right h2, Complex.norm_real, Real.norm_eq_abs]
    have ht := abs_tval_le i p
    refine ⟨by linarith, fun h81 => ?_⟩
    have h4 := four_lt_log h81
    have : 1 / Real.log p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4.le
    linarith

theorem bpoint_conj (N : ℕ) (i : Fin N) (p : ℕ) : conj (bpoint N i p) = bpoint N i p := by
  unfold bpoint
  split_ifs
  · exact Complex.conj_eq_iff_im.mpr (presWeight_im i)
  · exact Complex.conj_ofReal _

theorem pair_bound {e ti tj ci cj : ℂ} {δ : ℝ} (he : e = 1 ∨ e = -1) (hti : ‖ti‖ ≤ 2)
    (htj : ‖tj‖ ≤ 2) (htj' : conj tj = tj) (hci : ‖ci‖ ≤ δ) (hcj : ‖cj‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖(e * ti + ci) * conj (e * tj + cj) - ti * tj‖ ≤ 5 * δ := by
  have hce : conj e = e := by rcases he with rfl | rfl <;> simp
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hci
  rw [map_add, map_mul, hce, htj']
  have hid : (e * ti + ci) * (e * tj + conj cj) - ti * tj =
      e * (ti * conj cj) + e * (ci * tj) + ci * conj cj := by
    linear_combination (ti * tj) * he2
  rw [hid]
  have hen : ‖e‖ = 1 := norm_of_sign he
  calc _ ≤ ‖e * (ti * conj cj)‖ + ‖e * (ci * tj)‖ + ‖ci * conj cj‖ := norm_add₃_le
    _ ≤ 1 * (2 * δ) + 1 * (δ * 2) + δ * δ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hen]
        gcongr
    _ ≤ 5 * δ := by nlinarith

theorem thetaMain_pos {d : ℕ} (hd : 2 ≤ d) : 0 < thetaMain d := by
  unfold thetaMain
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

theorem delta_bounds {d p : ℕ} (hd : 2 ≤ d) (hp : 3 ≤ p) :
    (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) ≤ 1 ∧
      (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) * Real.log p ≤
        (p : ℝ) ^ (-thetaMain d) ∧
      (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) ≤ (p : ℝ) ^ (-thetaMain d) := by
  have hl := one_lt_log hp
  have hl0 : 0 ≤ Real.log p := by linarith
  have hθ := thetaMain_pos hd
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have h1 : (p : ℝ) ^ (-thetaMain d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have h0 : 0 ≤ (p : ℝ) ^ (-thetaMain d) := Real.rpow_nonneg (by linarith) _
  have hr : Real.log p ^ (-3 : ℝ) = (Real.log p ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hl3 : 1 ≤ Real.log p ^ 3 := one_le_pow₀ hl.le
  have h2 : Real.log p ^ (-3 : ℝ) ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ hl3
  have h3 : Real.log p ^ (-3 : ℝ) * Real.log p ≤ 1 := by
    rw [hr, inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_self_pow₀ hl.le (by norm_num)
  have h20 : 0 ≤ Real.log p ^ (-3 : ℝ) := Real.rpow_nonneg hl0 _
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h20 zero_le_one
      _ = 1 := one_mul 1
  · rw [mul_assoc]
    calc _ ≤ (p : ℝ) ^ (-thetaMain d) * 1 := mul_le_mul_of_nonneg_left h3 h0
      _ = _ := mul_one _
  · calc _ ≤ (p : ℝ) ^ (-thetaMain d) * 1 := mul_le_mul_of_nonneg_left h2 h0
      _ = _ := mul_one _

theorem summable_tail {f : ℕ → ℝ} {L : ℕ} {θ : ℝ} (hθ : 0 < θ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, L ≤ n → f n ≤ 5 * (n : ℝ) ^ (-θ - 1)) : Summable f := by
  refine (summable_nat_add_iff L).mp ?_
  refine Summable.of_nonneg_of_le (fun n => hf0 _) (fun n => hf (n + L) (by omega)) ?_
  exact (summable_nat_add_iff L).mpr ((Real.summable_nat_rpow.mpr (by linarith)).mul_left 5)

theorem naturalBoundary_of_trace {P : ℕ → PowerSeries ℂ} {K : ℕ}
    (hg : ∀ p : ℕ, p.Prime → CoeffGrowth K (fun e => PowerSeries.coeff e (P p))) {i j : ℕ}
    (hb : Summable fun n : ℕ => if n.Prime then
      ‖PowerSeries.coeff 1 (P n) - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n / n else 0) :
    NaturalBoundary (eulerCoeff P) :=
  naturalBoundary_of_euler hg (fun _ hs => lseriesSummable_of_growth hg hs) heights_dense
    (fun _ hh => trace_tendsto hb hh)

theorem boundary_of_main {extra : ℕ → Coeff → Prop} (hmain : ∀ d, MainTheorem (extra d)) :
    BoundaryConstruction extra := by
  intro d N hd _
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let z : Fin N → ℕ → ℂ := fun i => bpoint N i
  have hz : ∀ i, PointsOK d (z i) := fun i => bpoint_ok hd i
  let S : Fin N → LocalData := fun i => pointData d (z i)
  obtain ⟨L₁, hL₁⟩ := hmain d d hd N S (presC d) 81 (fun i => pointData_isLocal hd (hz i))
  let L := max L₁ 81
  have hL81 : 81 ≤ L := le_max_right _ _
  obtain ⟨ε, c, hc⟩ := hL₁ L (le_max_left _ _)
  let F : Fin N → Coeff := fun i => localCoeff (S i) L ε (c i)
  let e : ℕ → ℂ := fun p => ((ε p : ℤ) : ℂ)
  have he : ∀ p, e p = 1 ∨ e p = -1 := fun p => unit_cast (ε p)
  have hen : ∀ p, ‖e p‖ = 1 := fun p => norm_of_sign (he p)
  have hadm : ∀ i p, p.Prime → L ≤ p → Admissible p (c i p) := fun i p hp hLp =>
    small_le_inv_log hd2 (by omega) ((hc i).1 p hp hLp)
  have hpt := fun i => pointData_coeff hd3 (hz i) hL81 ε (c i) (hadm i)
  have hcoef : ∀ i p, p.Prime → F i p = e p * z i p + if p < L then 0 else c i p :=
    fun i => (hpt i).2
  choose α hα using fun i => (hpt i).1
  have hθ := thetaMain_pos hd2
  have htv : ∀ (i : Fin N) (p : ℕ), ‖((tval i p : ℝ) : ℂ)‖ ≤ 2 := fun i p => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_tval_le i p
  have hkey : ∀ i j : Fin N, ∀ p, p.Prime → L ≤ p →
      ‖F i p * conj (F j p) - ((tval i p * tval j p : ℝ) : ℂ)‖ ≤
        5 * ((p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) := by
    intro i j p hp hLp
    have hp2 : p ≠ 2 := by omega
    rw [hcoef i p hp, hcoef j p hp, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [z, bpoint, ite_eq_right hp2]
    rw [Complex.ofReal_mul]
    exact pair_bound (he p) (htv i p) (htv j p) (Complex.conj_ofReal _) ((hc i).1 p hp hLp)
      ((hc j).1 p hp hLp) (delta_bounds hd2 (by omega)).1
  have hlogsum : ∀ i j : Fin N, Summable fun n : ℕ => if n.Prime then
      ‖F i n * conj (F j n) - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n / n else 0 := by
    intro i j
    refine summable_tail (L := L) hθ (fun n => ?_) (fun n hn => ?_)
    · split_ifs
      · exact div_nonneg (mul_nonneg (norm_nonneg _) (Real.log_natCast_nonneg n))
          (Nat.cast_nonneg n)
      · exact le_rfl
    · split_ifs with hp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hb := (delta_bounds hd2 (show 3 ≤ n by omega)).2.1
        rw [Real.rpow_sub_one hn0.ne', ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        calc ‖F i n * conj (F j n) - ((tval i n * tval j n : ℝ) : ℂ)‖ * Real.log n ≤
              5 * ((n : ℝ) ^ (-thetaMain d) * Real.log n ^ (-3 : ℝ)) * Real.log n :=
              mul_le_mul_of_nonneg_right (hkey i j n hp (hn)) (Real.log_natCast_nonneg n)
          _ ≤ 5 * (n : ℝ) ^ (-thetaMain d) := by rw [mul_assoc]; linarith
      · positivity
  have hdivsum : ∀ i j : Fin N, Summable fun n : ℕ => if n.Prime then
      ‖F i n * conj (F j n) - ((tval i n * tval j n : ℝ) : ℂ)‖ / n else 0 := by
    intro i j
    refine summable_tail (L := L) hθ (fun n => ?_) (fun n hn => ?_)
    · split_ifs
      · exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
      · exact le_rfl
    · split_ifs with hp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hb := (delta_bounds hd2 (show 3 ≤ n by omega)).2.2
        rw [Real.rpow_sub_one hn0.ne', ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        linarith [hkey i j n hp hn]
      · positivity
  have hcoeff1 : ∀ i j : Fin N, ∀ n, n.Prime →
      (∑ k, α i n k) * conj (∑ k, α j n k) = F i n * conj (F j n) := by
    intro i j n hn
    rw [unitEuler_prime (hα i) hn, unitEuler_prime (hα j) hn]
  refine ⟨F, α, ?_, fun i => (hc i).2.1.1, sameEntireFE_of_base (fun i => (hc i).2.1),
    fun i => (hc i).2.2.1 (pointData_real hd (hz i) (fun p _ => bpoint_conj N i p)), hα, ?_, ?_,
    fun i => (hc i).2.2.2⟩
  · intro i j hij
    have h2 : F i 2 = F j 2 := by rw [hij]
    rw [hcoef i 2 Nat.prime_two, hcoef j 2 Nat.prime_two, ite_eq_left (show 2 < L by omega),
      ite_eq_left (show 2 < L by omega), add_zero, add_zero] at h2
    have hne : e 2 ≠ 0 := by
      intro h0
      have := hen 2
      rw [h0, norm_zero] at this
      norm_num at this
    have h3 := mul_left_cancel₀ hne h2
    simp only [z, bpoint] at h3
    exact presWeight_injective h3
  · intro i j
    obtain ⟨c0, hc0⟩ := corr_tendsto (F := F i) (G := F j) i j (hdivsum i j)
    refine ⟨c0, hc0.congr fun x => ?_⟩
    by_cases h : i = j
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]
  · intro i j
    constructor
    · rw [rankinSelberg_eq]
      refine naturalBoundary_of_trace (K := d * d) (i := i) (j := j)
        (fun p hp => rankinFactor_growth ((hα i).1 p hp).1 ((hα j).1 p hp).1) ?_
      refine (hlogsum i j).congr fun n => ?_
      split_ifs with hn
      · rw [rankinFactor_coeff_one, hcoeff1 i j n hn]
      · rfl
    · have hFi : F i = eulerCoeff fun p => unitFactor (α i p) := (hα i).2
      have hFj : F j = eulerCoeff fun p => unitFactor (α j p) := (hα j).2
      rw [hFi, hFj, pointwise_eulerCoeff]
      refine naturalBoundary_of_trace (K := d + d) (i := i) (j := j)
        (fun p hp => pwFactor_growth (unitFactor_growth ((hα i).1 p hp).1)
          (unitFactor_growth ((hα j).1 p hp).1)) ?_
      refine (hlogsum i j).congr fun n => ?_
      split_ifs with hn
      · rw [pwFactor_coeff_one, unitFactor_coeff_one, unitFactor_coeff_one, hcoeff1 i j n hn]
      · rfl

end Selberg.Boundary
