module

public import SelbergOrthogonality.GapTwo.PhaseFun
public import SelbergOrthogonality.GapTwo.Asymp

@[expose] public section

noncomputable section
open Real Filter Asymptotics Topology

namespace Selberg.GapTwo

theorem rpow_le_add_rpow {a y Y c : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyY : y ≤ Y) :
    y ^ c ≤ a ^ c + Y ^ c := by
  rcases le_total 0 c with hc | hc
  · have h1 := rpow_le_rpow (by linarith) hyY hc
    have h2 := rpow_nonneg ha.le c
    linarith
  · have h1 := rpow_le_rpow_of_nonpos ha hay hc
    have h2 := rpow_nonneg (by linarith : (0:ℝ) ≤ Y) c
    linarith

namespace Phase

def low (f : Phase) : Finset ℝ := f.support.erase f.lexp

variable {d : ℝ} {f : Phase}

theorem Good.lexp_mem (hf : f.Good d) : f.lexp ∈ f.support := by
  simp only [lexp, dite_eq_left hf.1]
  exact f.support.max'_mem hf.1

theorem Good.le_lexp (hf : f.Good d) {e : ℝ} (he : e ∈ f.support) : e ≤ f.lexp := by
  simp only [lexp, dite_eq_left hf.1]
  exact f.support.le_max' e he

theorem Good.lead_pos (hf : f.Good d) : 0 < f.lead := hf.2.2.1

theorem Good.lexp_pos (hf : f.Good d) : 0 < f.lexp := hf.2.2.2 _ hf.lexp_mem

theorem Good.mem_low (hf : f.Good d) {e : ℝ} (he : e ∈ f.low) : 0 < e ∧ e < f.lexp := by
  rw [low, Finset.mem_erase] at he
  exact ⟨hf.2.2.2 e he.2, lt_of_le_of_ne (hf.le_lexp he.2) he.1⟩

theorem sum_split (hf : f.lexp ∈ f.support) (F : ℝ → ℝ) :
    ∑ e ∈ f.support, F e = F f.lexp + ∑ e ∈ f.low, F e :=
  (Finset.add_sum_erase _ _ hf).symm

end Phase

def scV (d q : ℝ) (f : Phase) (ε y : ℝ) : ℝ :=
  y ^ (1 / d) - 2 * π * (f.lead * q ^ f.lexp * y ^ f.lexp +
    ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * y ^ e)

def scR (d q : ℝ) (f : Phase) (ε y : ℝ) : ℝ :=
  1 / d - 2 * π * (f.lead * q ^ f.lexp * f.lexp * y ^ (f.lexp - 1 / d) +
    ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d))

variable {d q : ℝ} {f : Phase}

theorem hasDerivAt_scV (ε : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (scV d q f ε) (y ^ (1 / d - 1) * scR d q f ε y) y := by
  have hp : ∀ c : ℝ, HasDerivAt (fun y : ℝ => y ^ c) (c * y ^ (c - 1)) y :=
    fun c => hasDerivAt_rpow_const (Or.inl hy.ne')
  have hyy : ∀ c : ℝ, y ^ (1 / d - 1) * y ^ (c - 1 / d) = y ^ (c - 1) := by
    intro c
    rw [← rpow_add hy]
    ring_nf
  have hA := (hp f.lexp).const_mul (f.lead * q ^ f.lexp)
  have hB : HasDerivAt (fun y => ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * y ^ e)
      (∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * (e * y ^ (e - 1))) y :=
    HasDerivAt.fun_sum fun e _ => (hp e).const_mul (f e * q ^ e * ε ^ (f.lexp - e))
  have h := (hp (1 / d)).sub ((hA.add hB).const_mul (2 * π))
  convert h using 1
  · funext y
    simp [scV]
  · have e1 : y ^ (1 / d - 1) * (f.lead * q ^ f.lexp * f.lexp * y ^ (f.lexp - 1 / d)) =
        f.lead * q ^ f.lexp * (f.lexp * y ^ (f.lexp - 1)) := by
      rw [← hyy f.lexp]
      ring
    have e2 : y ^ (1 / d - 1) * (∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)) =
        ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * (e * y ^ (e - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [← hyy e]; ring
    simp only [scR]
    linear_combination (-(2 * π)) * e1 + (-(2 * π)) * e2

theorem scR_continuousOn (ε : ℝ) : ContinuousOn (scR d q f ε) (Set.Ioi 0) := by
  have hc : ∀ c : ℝ, ContinuousOn (fun y : ℝ => y ^ c) (Set.Ioi 0) :=
    fun c => continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  unfold scR
  refine continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.mul (hc _)).add ?_))
  exact continuousOn_finsetSum _ fun e _ => continuousOn_const.mul (hc _)

theorem hasDerivAt_scR (ε : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (scR d q f ε) (-(2 * π * (f.lead * q ^ f.lexp * f.lexp *
      ((f.lexp - 1 / d) * y ^ (f.lexp - 1 / d - 1)) + ∑ e ∈ f.low, f e * q ^ e *
        ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1))))) y := by
  have hp : ∀ c : ℝ, HasDerivAt (fun y : ℝ => y ^ c) (c * y ^ (c - 1)) y :=
    fun c => hasDerivAt_rpow_const (Or.inl hy.ne')
  have hA := (hp (f.lexp - 1 / d)).const_mul (f.lead * q ^ f.lexp * f.lexp)
  have hB : HasDerivAt (fun y => ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d))
      (∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1))) y :=
    HasDerivAt.fun_sum fun e _ => (hp (e - 1 / d)).const_mul (f e * q ^ e * ε ^ (f.lexp - e) * e)
  have h := (hasDerivAt_const y (1 / d)).sub ((hA.add hB).const_mul (2 * π))
  convert h using 1
  · funext y
    simp [scR]
  · ring

theorem realPhi_scale (hd : d ≠ 0) (hq : 0 < q) (hf : f.lexp ∈ f.support) {ε y : ℝ}
    (hε : 0 < ε) (hy : 0 < y) :
    realPhi d q f (ε ^ (1 - d * f.lexp)) (ε ^ (-(d * f.lexp)) * y) =
      ε ^ (-f.lexp) * scV d q f ε y := by
  have key : ∀ e : ℝ, (q * y * ε ^ (-1 : ℝ)) ^ e =
      ε ^ (-f.lexp) * (q ^ e * ε ^ (f.lexp - e) * y ^ e) := by
    intro e
    rw [mul_rpow (mul_pos hq hy).le (rpow_pos_of_pos hε _).le, mul_rpow hq.le hy.le,
      ← rpow_mul hε.le]
    have : ε ^ (-f.lexp) * ε ^ (f.lexp - e) = ε ^ (-1 * e) := by
      rw [← rpow_add hε]
      ring_nf
    rw [← this]
    ring
  have harg : q * (ε ^ (-(d * f.lexp)) * y) / ε ^ (1 - d * f.lexp) = q * y * ε ^ (-1 : ℝ) := by
    rw [div_eq_mul_inv, ← rpow_neg hε.le, show q * (ε ^ (-(d * f.lexp)) * y) *
      ε ^ (-(1 - d * f.lexp)) = q * y * (ε ^ (-(d * f.lexp)) * ε ^ (-(1 - d * f.lexp))) by ring,
      ← rpow_add hε]
    ring_nf
  have hpow : (ε ^ (-(d * f.lexp)) * y) ^ (1 / d) = ε ^ (-f.lexp) * y ^ (1 / d) := by
    rw [mul_rpow (rpow_pos_of_pos hε _).le hy.le, ← rpow_mul hε.le]
    congr 2
    field_simp
  unfold realPhi scV
  rw [harg, hpow, Phase.eval_eq_sum, Phase.sum_split hf (fun e => f e * (q * y * ε ^ (-1 : ℝ)) ^ e)]
  simp only [key, Phase.lead]
  rw [show ∑ e ∈ f.low, f e * (ε ^ (-f.lexp) * (q ^ e * ε ^ (f.lexp - e) * y ^ e)) =
      ε ^ (-f.lexp) * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * y ^ e by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring]
  rw [sub_self, rpow_zero]
  ring

theorem eps_pow (hdk : 1 < d * f.lexp) {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (1 - d * f.lexp) = ξ := by
  rw [← rpow_mul hξ.le]
  have : -(1 / (d * f.lexp - 1)) * (1 - d * f.lexp) = 1 := by
    field_simp
    ring
  rw [this, rpow_one]

theorem hasDerivAt_realPhi (hd : d ≠ 0) (hq : 0 < q) (hf : f.lexp ∈ f.support) {ε x : ℝ}
    (hε : 0 < ε) (hx : 0 < x) :
    HasDerivAt (realPhi d q f (ε ^ (1 - d * f.lexp)))
      (ε ^ (-f.lexp) * ((x * ε ^ (d * f.lexp)) ^ (1 / d - 1) *
        scR d q f ε (x * ε ^ (d * f.lexp)) * ε ^ (d * f.lexp))) x := by
  have hc : 0 < ε ^ (d * f.lexp) := rpow_pos_of_pos hε _
  have hy : 0 < x * ε ^ (d * f.lexp) := mul_pos hx hc
  have h1 := ((hasDerivAt_scV (d := d) (q := q) (f := f) ε hy).comp x
    ((hasDerivAt_id x).mul_const (ε ^ (d * f.lexp)))).const_mul (ε ^ (-f.lexp))
  simp only [id, one_mul] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with x' hx'
  have hx'' : x' = ε ^ (-(d * f.lexp)) * (x' * ε ^ (d * f.lexp)) := by
    rw [← mul_assoc, mul_comm (ε ^ _) x', mul_assoc, ← rpow_add hε, neg_add_cancel, rpow_zero,
      mul_one]
  simp only [Function.comp]
  conv_lhs => rw [hx'']
  exact realPhi_scale hd hq hf hε (mul_pos hx' hc)

def scP (q : ℝ) (f : Phase) (d ε y : ℝ) : ℝ :=
  2 * π * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)

theorem C₀_pos (hq : 0 < q) (hd : 0 < d) (hf : f.Good d) : 0 < C₀ d q f := by
  unfold C₀
  exact rpow_pos_of_pos (by have := hf.lexp_pos; have := hf.lead_pos; positivity) _

theorem A_mul_C₀ (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    2 * π * f.lead * q ^ f.lexp * f.lexp * C₀ d q f ^ (f.lexp - 1 / d) = 1 / d := by
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  have hdk : 1 < d * f.lexp := hf.2.1
  have hb : 0 < 2 * π * d * f.lexp * q ^ f.lexp * f.lead := by positivity
  unfold C₀
  rw [← rpow_mul hb.le]
  have : -(d / (d * f.lexp - 1)) * (f.lexp - 1 / d) = -1 := by
    have : d * f.lexp - 1 ≠ 0 := by linarith
    field_simp
  rw [this, rpow_neg_one]
  have : (0:ℝ) < d := by linarith
  field_simp

theorem scR_eq (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) (ε : ℝ) {y : ℝ} (hy : 0 < y) :
    scR d q f ε y = 1 / d * (1 - (y / C₀ d q f) ^ (f.lexp - 1 / d)) - scP q f d ε y := by
  have hC := C₀_pos hq (by linarith) hf
  have hAC := A_mul_C₀ hq hd hf
  have hCb : 0 < C₀ d q f ^ (f.lexp - 1 / d) := rpow_pos_of_pos hC _
  have key : 2 * π * (f.lead * q ^ f.lexp * f.lexp * y ^ (f.lexp - 1 / d)) =
      1 / d * (y / C₀ d q f) ^ (f.lexp - 1 / d) := by
    rw [div_rpow hy.le hC.le]
    calc 2 * π * (f.lead * q ^ f.lexp * f.lexp * y ^ (f.lexp - 1 / d))
        = (2 * π * f.lead * q ^ f.lexp * f.lexp * C₀ d q f ^ (f.lexp - 1 / d)) *
          (y ^ (f.lexp - 1 / d) / C₀ d q f ^ (f.lexp - 1 / d)) := by field_simp
      _ = 1 / d * (y ^ (f.lexp - 1 / d) / C₀ d q f ^ (f.lexp - 1 / d)) := by rw [hAC]
  unfold scR scP
  rw [mul_add, key]
  ring

theorem exists_delta (hf : f.Good d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ f.low, δ ≤ e * (d * f.lexp - 1) ∧ δ ≤ f.lexp - e := by
  have hdk : 1 < d * f.lexp := hf.2.1
  by_cases hne : f.low.Nonempty
  · obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image f.low
      (fun e => min (e * (d * f.lexp - 1)) (f.lexp - e)) hne
    obtain ⟨h1, h2⟩ := hf.mem_low he₀
    refine ⟨min (e₀ * (d * f.lexp - 1)) (f.lexp - e₀), lt_min (by nlinarith) (by linarith),
      fun e he => ⟨(hmin e he).trans (min_le_left _ _), (hmin e he).trans (min_le_right _ _)⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, by simp [hne]⟩

theorem scP_bound1 (hq : 0 < q) (hd : 0 < d) (hf : f.Good d) {δ : ℝ}
    (hδ : ∀ e ∈ f.low, δ ≤ e * (d * f.lexp - 1) ∧ δ ≤ f.lexp - e) {ε y Y : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hy1 : ε ^ (d * f.lexp) ≤ y) (hy2 : y ≤ Y) :
    |scP q f d ε y| ≤ ε ^ δ * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * (1 + Y ^ (e - 1 / d))) := by
  have ha : 0 < ε ^ (d * f.lexp) := rpow_pos_of_pos hε0 _
  have hy0 : 0 < y := lt_of_lt_of_le ha hy1
  have hterm : ∀ e ∈ f.low, |f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| ≤
      ε ^ δ * (|f e| * q ^ e * e * (1 + Y ^ (e - 1 / d))) := by
    intro e he
    obtain ⟨he0, he1⟩ := hf.mem_low he
    obtain ⟨hδ1, hδ2⟩ := hδ e he
    have hqe : 0 < q ^ e := rpow_pos_of_pos hq e
    have hye : y ^ (e - 1 / d) ≤ (ε ^ (d * f.lexp)) ^ (e - 1 / d) + Y ^ (e - 1 / d) :=
      rpow_le_add_rpow ha hy1 hy2
    have hcomb : ε ^ (f.lexp - e) * (ε ^ (d * f.lexp)) ^ (e - 1 / d) =
        ε ^ (e * (d * f.lexp - 1)) := by
      rw [← rpow_mul hε0.le, ← rpow_add hε0]
      congr 1
      field_simp
      ring
    have h1 : ε ^ (e * (d * f.lexp - 1)) ≤ ε ^ δ := rpow_le_rpow_of_exponent_ge hε0 hε1 hδ1
    have h2 : ε ^ (f.lexp - e) ≤ ε ^ δ := rpow_le_rpow_of_exponent_ge hε0 hε1 hδ2
    have hYn : 0 ≤ Y ^ (e - 1 / d) := rpow_nonneg (by linarith) _
    have hεe : 0 < ε ^ (f.lexp - e) := rpow_pos_of_pos hε0 _
    have hyp : 0 < y ^ (e - 1 / d) := rpow_pos_of_pos hy0 _
    have hmain : ε ^ (f.lexp - e) * y ^ (e - 1 / d) ≤ ε ^ δ * (1 + Y ^ (e - 1 / d)) := by
      calc ε ^ (f.lexp - e) * y ^ (e - 1 / d)
          ≤ ε ^ (f.lexp - e) * ((ε ^ (d * f.lexp)) ^ (e - 1 / d) + Y ^ (e - 1 / d)) :=
            mul_le_mul_of_nonneg_left hye hεe.le
        _ = ε ^ (e * (d * f.lexp - 1)) + ε ^ (f.lexp - e) * Y ^ (e - 1 / d) := by
            rw [mul_add, hcomb]
        _ ≤ ε ^ δ + ε ^ δ * Y ^ (e - 1 / d) := add_le_add h1 (mul_le_mul_of_nonneg_right h2 hYn)
        _ = ε ^ δ * (1 + Y ^ (e - 1 / d)) := by ring
    have heq : |f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| =
        |f e| * (q ^ e * e) * (ε ^ (f.lexp - e) * y ^ (e - 1 / d)) := by
      rw [show f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d) =
        f e * (q ^ e * e) * (ε ^ (f.lexp - e) * y ^ (e - 1 / d)) by ring, abs_mul, abs_mul,
        abs_of_pos (mul_pos hqe he0), abs_of_pos (mul_pos hεe hyp)]
    rw [heq]
    calc |f e| * (q ^ e * e) * (ε ^ (f.lexp - e) * y ^ (e - 1 / d))
        ≤ |f e| * (q ^ e * e) * (ε ^ δ * (1 + Y ^ (e - 1 / d))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = ε ^ δ * (|f e| * q ^ e * e * (1 + Y ^ (e - 1 / d))) := by ring
  unfold scP
  calc |2 * π * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)|
      = 2 * π * |∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    _ ≤ 2 * π * ∑ e ∈ f.low, ε ^ δ * (|f e| * q ^ e * e * (1 + Y ^ (e - 1 / d))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) (by positivity)
    _ = ε ^ δ * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * (1 + Y ^ (e - 1 / d))) := by
        rw [← Finset.mul_sum]
        ring

theorem scP_bound2 (hq : 0 < q) (hf : f.Good d) {δ : ℝ}
    (hδ : ∀ e ∈ f.low, δ ≤ e * (d * f.lexp - 1) ∧ δ ≤ f.lexp - e) {ε y Y : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hY : 0 < Y) (hy : Y ≤ y) :
    |scP q f d ε y| ≤
      ε ^ δ * y ^ (f.lexp - 1 / d) * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * Y ^ (e - f.lexp)) := by
  have hy0 : 0 < y := lt_of_lt_of_le hY hy
  have hyb : 0 < y ^ (f.lexp - 1 / d) := rpow_pos_of_pos hy0 _
  have hterm : ∀ e ∈ f.low, |f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| ≤
      ε ^ δ * y ^ (f.lexp - 1 / d) * (|f e| * q ^ e * e * Y ^ (e - f.lexp)) := by
    intro e he
    obtain ⟨he0, he1⟩ := hf.mem_low he
    obtain ⟨_, hδ2⟩ := hδ e he
    have hqe : 0 < q ^ e := rpow_pos_of_pos hq e
    have h2 : ε ^ (f.lexp - e) ≤ ε ^ δ := rpow_le_rpow_of_exponent_ge hε0 hε1 hδ2
    have hsplit : y ^ (e - 1 / d) = y ^ (f.lexp - 1 / d) * y ^ (e - f.lexp) := by
      rw [← rpow_add hy0]
      ring_nf
    have hye : y ^ (e - f.lexp) ≤ Y ^ (e - f.lexp) := rpow_le_rpow_of_nonpos hY hy (by linarith)
    have hεe : 0 < ε ^ (f.lexp - e) := rpow_pos_of_pos hε0 _
    have hyc : 0 < y ^ (e - f.lexp) := rpow_pos_of_pos hy0 _
    have hmain : ε ^ (f.lexp - e) * y ^ (e - f.lexp) ≤ ε ^ δ * Y ^ (e - f.lexp) :=
      mul_le_mul h2 hye hyc.le (rpow_pos_of_pos hε0 _).le
    have heq : |f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| =
        |f e| * (q ^ e * e * y ^ (f.lexp - 1 / d)) * (ε ^ (f.lexp - e) * y ^ (e - f.lexp)) := by
      rw [hsplit, show f e * q ^ e * ε ^ (f.lexp - e) * e * (y ^ (f.lexp - 1 / d) * y ^ (e - f.lexp))
        = f e * (q ^ e * e * y ^ (f.lexp - 1 / d)) * (ε ^ (f.lexp - e) * y ^ (e - f.lexp)) by ring,
        abs_mul, abs_mul, abs_of_pos (mul_pos (mul_pos hqe he0) hyb), abs_of_pos (mul_pos hεe hyc)]
    rw [heq]
    calc |f e| * (q ^ e * e * y ^ (f.lexp - 1 / d)) * (ε ^ (f.lexp - e) * y ^ (e - f.lexp))
        ≤ |f e| * (q ^ e * e * y ^ (f.lexp - 1 / d)) * (ε ^ δ * Y ^ (e - f.lexp)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = ε ^ δ * y ^ (f.lexp - 1 / d) * (|f e| * q ^ e * e * Y ^ (e - f.lexp)) := by ring
  unfold scP
  calc |2 * π * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)|
      = 2 * π * |∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * y ^ (e - 1 / d)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    _ ≤ 2 * π * ∑ e ∈ f.low, ε ^ δ * y ^ (f.lexp - 1 / d) * (|f e| * q ^ e * e * Y ^ (e - f.lexp)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) (by positivity)
    _ = ε ^ δ * y ^ (f.lexp - 1 / d) * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * Y ^ (e - f.lexp)) := by
        rw [← Finset.mul_sum]
        ring

theorem scR_deriv_le (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) {δ : ℝ}
    (hδ : ∀ e ∈ f.low, δ ≤ e * (d * f.lexp - 1) ∧ δ ≤ f.lexp - e) {ε y a b : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    deriv (scR d q f ε) y ≤
      -(2 * π * f.lead * q ^ f.lexp * f.lexp * (f.lexp - 1 / d)) /
          (a ^ (1 - (f.lexp - 1 / d)) + b ^ (1 - (f.lexp - 1 / d))) +
        ε ^ δ * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * |e - 1 / d| *
          (a ^ (e - 1 / d - 1) + b ^ (e - 1 / d - 1))) := by
  have hy : 0 < y := lt_of_lt_of_le ha hay
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  have hdk : 1 < d * f.lexp := hf.2.1
  have hβ : 0 < f.lexp - 1 / d := by
    have : 0 < d := by linarith
    rw [sub_pos, div_lt_iff₀ this]
    linarith
  rw [(hasDerivAt_scR ε hy).deriv]
  have hA : 0 < 2 * π * f.lead * q ^ f.lexp * f.lexp * (f.lexp - 1 / d) := by positivity
  have hS : 0 < a ^ (1 - (f.lexp - 1 / d)) + b ^ (1 - (f.lexp - 1 / d)) :=
    add_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos (by linarith) _)
  have hpow : 1 / (a ^ (1 - (f.lexp - 1 / d)) + b ^ (1 - (f.lexp - 1 / d))) ≤
      y ^ (f.lexp - 1 / d - 1) := by
    rw [show f.lexp - 1 / d - 1 = -(1 - (f.lexp - 1 / d)) by ring, rpow_neg hy.le, ← one_div]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hy _) (rpow_le_add_rpow ha hay hyb)
  have hterm : ∀ e ∈ f.low, |f e * q ^ e * ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1))|
      ≤ ε ^ δ * (|f e| * q ^ e * e * |e - 1 / d| * (a ^ (e - 1 / d - 1) + b ^ (e - 1 / d - 1))) := by
    intro e he
    obtain ⟨he0, he1⟩ := hf.mem_low he
    obtain ⟨_, hδ2⟩ := hδ e he
    have hqe : 0 < q ^ e := rpow_pos_of_pos hq e
    have h2 : ε ^ (f.lexp - e) ≤ ε ^ δ := rpow_le_rpow_of_exponent_ge hε0 hε1 hδ2
    have hye := rpow_le_add_rpow (c := e - 1 / d - 1) ha hay hyb
    have hεe : 0 < ε ^ (f.lexp - e) := rpow_pos_of_pos hε0 _
    have hyp : 0 < y ^ (e - 1 / d - 1) := rpow_pos_of_pos hy _
    rw [show f e * q ^ e * ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1)) =
      (f e * (e - 1 / d)) * (q ^ e * e) * (ε ^ (f.lexp - e) * y ^ (e - 1 / d - 1)) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos hqe he0), abs_of_pos (mul_pos hεe hyp)]
    calc |f e| * |e - 1 / d| * (q ^ e * e) * (ε ^ (f.lexp - e) * y ^ (e - 1 / d - 1))
        ≤ |f e| * |e - 1 / d| * (q ^ e * e) * (ε ^ δ * (a ^ (e - 1 / d - 1) + b ^ (e - 1 / d - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 hye hyp.le (rpow_pos_of_pos hε0 _).le)
            (by positivity)
      _ = ε ^ δ * (|f e| * q ^ e * e * |e - 1 / d| * (a ^ (e - 1 / d - 1) + b ^ (e - 1 / d - 1))) := by
          ring
  have hsum : -(2 * π * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e *
      ((e - 1 / d) * y ^ (e - 1 / d - 1))) ≤ ε ^ δ * (2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e *
        |e - 1 / d| * (a ^ (e - 1 / d - 1) + b ^ (e - 1 / d - 1))) := by
    have h1 := Finset.abs_sum_le_sum_abs (fun e => f e * q ^ e * ε ^ (f.lexp - e) * e *
      ((e - 1 / d) * y ^ (e - 1 / d - 1))) f.low
    have h2 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at h2
    have h3 := neg_abs_le (∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e *
      ((e - 1 / d) * y ^ (e - 1 / d - 1)))
    have hπ : (0:ℝ) < 2 * π := by positivity
    nlinarith
  have hmain : -(2 * π * f.lead * q ^ f.lexp * f.lexp * (f.lexp - 1 / d)) * y ^ (f.lexp - 1 / d - 1) ≤
      -(2 * π * f.lead * q ^ f.lexp * f.lexp * (f.lexp - 1 / d)) /
        (a ^ (1 - (f.lexp - 1 / d)) + b ^ (1 - (f.lexp - 1 / d))) := by
    rw [neg_div, neg_mul, neg_le_neg_iff, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hpow hA.le
  have : -(2 * π * (f.lead * q ^ f.lexp * f.lexp * ((f.lexp - 1 / d) * y ^ (f.lexp - 1 / d - 1)) +
      ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1)))) =
      -(2 * π * f.lead * q ^ f.lexp * f.lexp * (f.lexp - 1 / d)) * y ^ (f.lexp - 1 / d - 1) +
      -(2 * π * ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * e * ((e - 1 / d) * y ^ (e - 1 / d - 1))) := by
    ring
  rw [this]
  exact add_le_add hmain hsum

theorem scR_structure (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ∃ M : ℝ, ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ y₀ : ℝ,
      C₀ d q f / 2 < y₀ ∧ y₀ < 2 * C₀ d q f ∧ scR d q f ε y₀ = 0 ∧
      |y₀ - C₀ d q f| ≤ M * ε ^ δ ∧
      (∀ y, ε ^ (d * f.lexp) ≤ y → y < y₀ → 0 < scR d q f ε y) ∧
      (∀ y, y₀ < y → scR d q f ε y < 0) := by
  have hd0 : 0 < d := by linarith
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  have hdk : 1 < d * f.lexp := hf.2.1
  have hβ : 0 < f.lexp - 1 / d := by
    rw [sub_pos, div_lt_iff₀ hd0]
    linarith
  have hC : 0 < C₀ d q f := C₀_pos hq hd0 hf
  obtain ⟨δ, hδ, hδe⟩ := exists_delta hf
  have hnn : ∀ (X : ℝ → ℝ), (∀ e ∈ f.low, 0 ≤ X e) →
      0 ≤ 2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * X e := fun X hX =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e he => mul_nonneg (mul_nonneg (mul_nonneg
      (abs_nonneg _) (rpow_pos_of_pos hq e).le) (hf.mem_low he).1.le) (hX e he))
  set C := C₀ d q f with hCdef
  set β := f.lexp - 1 / d with hβdef
  set K1 := 2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * (1 + (2 * C) ^ (e - 1 / d)) with hK1def
  set K2 := 2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * (2 * C) ^ (e - f.lexp) with hK2def
  set K3 := 2 * π * ∑ e ∈ f.low, |f e| * q ^ e * e * |e - 1 / d| *
    ((C / 2) ^ (e - 1 / d - 1) + (2 * C) ^ (e - 1 / d - 1)) with hK3def
  have hK1 : 0 ≤ K1 := hnn _ fun e _ => by have := rpow_nonneg (by linarith : (0:ℝ) ≤ 2 * C) (e - 1 / d); linarith
  have hK2 : 0 ≤ K2 := hnn _ fun e _ => rpow_nonneg (by linarith) _
  have hK3 : 0 ≤ K3 := by
    have := hnn (fun e => |e - 1 / d| * ((C / 2) ^ (e - 1 / d - 1) + (2 * C) ^ (e - 1 / d - 1)))
      fun e _ => mul_nonneg (abs_nonneg _) (add_nonneg (rpow_nonneg (by linarith) _)
        (rpow_nonneg (by linarith) _))
    simpa [hK3def, mul_assoc] using this
  have hhalf : (1 / 2 : ℝ) ^ β < 1 := rpow_lt_one (by norm_num) (by norm_num) hβ
  have htwo : (2 : ℝ) ^ β * (1 / 2) ^ β = 1 := by
    rw [← mul_rpow (by norm_num) (by norm_num)]
    norm_num
  set m1 := 1 / d * (1 - (1 / 2 : ℝ) ^ β) with hm1def
  have hm1 : 0 < m1 := mul_pos (by positivity) (by linarith)
  have hm1d : m1 < 1 / d := by
    have := rpow_pos_of_pos (by norm_num : (0:ℝ) < 1 / 2) β
    have hdinv : 0 < 1 / d := by positivity
    nlinarith
  set A := 2 * π * f.lead * q ^ f.lexp * f.lexp * β with hAdef
  have hA : 0 < A := by
    have := rpow_pos_of_pos hq f.lexp
    positivity
  set S := (C / 2) ^ (1 - β) + (2 * C) ^ (1 - β) with hSdef
  have hS : 0 < S := add_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)
  set c4 := A / S / 2 with hc4def
  have hc4 : 0 < c4 := by positivity
  set CB := C ^ β with hCBdef
  have hCB : 0 < CB := rpow_pos_of_pos hC _
  set τ := min (m1 / (2 * (K1 + 1))) (min (m1 / (2 * (K2 * CB + 1))) (c4 / (K3 + 1))) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτ1 : τ * (2 * (K1 + 1)) ≤ m1 := by
    have := min_le_left (m1 / (2 * (K1 + 1))) (min (m1 / (2 * (K2 * CB + 1))) (c4 / (K3 + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  have hτ2 : τ * (2 * (K2 * CB + 1)) ≤ m1 := by
    have := (min_le_right (m1 / (2 * (K1 + 1))) (min (m1 / (2 * (K2 * CB + 1))) (c4 / (K3 + 1)))).trans
      (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hτ3 : τ * (K3 + 1) ≤ c4 := by
    have := (min_le_right (m1 / (2 * (K1 + 1))) (min (m1 / (2 * (K2 * CB + 1))) (c4 / (K3 + 1)))).trans
      (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  set ε₁ := min 1 (min (τ ^ (1 / δ)) ((C / 2) ^ (1 / (d * f.lexp)))) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min one_pos (lt_min (rpow_pos_of_pos hτ _) (rpow_pos_of_pos (by linarith) _))
  refine ⟨δ, hδ, ε₁, hε₁, min_le_left _ _, K1 / c4, fun ε hε0 hε => ?_⟩
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hετ : ε ^ δ ≤ τ := by
    have h := rpow_le_rpow hε0.le (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hδ.le
    rwa [← rpow_mul hτ.le, one_div_mul_cancel hδ.ne', rpow_one] at h
  have hεC : ε ^ (d * f.lexp) ≤ C / 2 := by
    have h := rpow_le_rpow hε0.le (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith : (0:ℝ) ≤ d * f.lexp)
    rwa [← rpow_mul (by linarith), one_div_mul_cancel (by linarith), rpow_one] at h
  have hεδ : 0 < ε ^ δ := rpow_pos_of_pos hε0 _
  have hb1 : ε ^ δ * K1 < m1 / 2 := by
    have := mul_le_mul_of_nonneg_right hετ hK1
    linarith
  have hb2 : ε ^ δ * K2 * CB < m1 / 2 := by
    have := mul_le_mul_of_nonneg_right hετ (mul_nonneg hK2 hCB.le)
    linarith
  have hb3 : ε ^ δ * K3 < c4 := by
    have := mul_le_mul_of_nonneg_right hετ hK3
    linarith
  have hsc : ∀ y, 0 < y → scR d q f ε y = 1 / d * (1 - (y / C) ^ β) - scP q f d ε y :=
    fun y hy => scR_eq hq hd hf ε hy
  have hcont : ContinuousOn (scR d q f ε) (Set.Icc (C / 2) (2 * C)) :=
    (scR_continuousOn ε).mono fun y hy => show 0 < y by linarith [hy.1]
  have hreg1 : ∀ y, ε ^ (d * f.lexp) ≤ y → y ≤ C / 2 → 0 < scR d q f ε y := by
    intro y hy1 hy2
    have hy0 : 0 < y := lt_of_lt_of_le (rpow_pos_of_pos hε0 _) hy1
    rw [hsc y hy0]
    have hP : |scP q f d ε y| ≤ ε ^ δ * K1 :=
      scP_bound1 hq hd0 hf hδe hε0 hε1 hy1 (by linarith : y ≤ 2 * C)
    have ht : (y / C) ^ β ≤ (1 / 2) ^ β :=
      rpow_le_rpow (div_nonneg hy0.le hC.le) (by rw [div_le_iff₀ hC]; linarith) hβ.le
    have := le_abs_self (scP q f d ε y)
    have hdinv : 0 < 1 / d := by positivity
    have := mul_le_mul_of_nonneg_left ht hdinv.le
    linarith
  have hreg2 : ∀ y, 2 * C ≤ y → scR d q f ε y < 0 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    rw [hsc y hy0]
    have hP : |scP q f d ε y| ≤ ε ^ δ * y ^ β * K2 :=
      scP_bound2 hq hf hδe hε0 hε1 (by linarith : 0 < 2 * C) hy
    have ht : (2 : ℝ) ^ β ≤ (y / C) ^ β :=
      rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ hC]; linarith) hβ.le
    have hyb : y ^ β = CB * (y / C) ^ β := by
      rw [div_rpow hy0.le hC.le, hCBdef]
      field_simp
    rw [hyb] at hP
    have := le_abs_self (scP q f d ε y)
    have hT : 1 < (2 : ℝ) ^ β := one_lt_rpow (by norm_num) hβ
    set t := (y / C) ^ β
    have hu0 : 0 ≤ ε ^ δ * K2 * CB := by positivity
    have hm : (2 : ℝ) ^ β * m1 = 1 / d * ((2 : ℝ) ^ β - 1) := by
      rw [hm1def]
      linear_combination (-(1 / d)) * htwo
    have h1 : -scP q f d ε y ≤ ε ^ δ * K2 * CB * t := by
      have := neg_le_abs (scP q f d ε y)
      linarith
    have hdinv : 0 < 1 / d := by positivity
    have hp1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht)
      (by linarith : ε ^ δ * K2 * CB - 1 / d ≤ 0)
    have hp2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ (2:ℝ) ^ β)
      (by linarith : ε ^ δ * K2 * CB - m1 / 2 ≤ 0)
    have hp3 := mul_pos hdinv (by linarith : (0:ℝ) < (2:ℝ) ^ β - 1)
    linarith
  have hder : ∀ y ∈ Set.Ioo (C / 2) (2 * C), deriv (scR d q f ε) y ≤ -(A / S) / 2 := by
    intro y hy
    have := scR_deriv_le hq hd hf hδe hε0 hε1 (by linarith : 0 < C / 2) hy.1.le hy.2.le
    rw [← hAdef, ← hSdef, ← hK3def] at this
    have : -A / S + ε ^ δ * K3 ≤ -(A / S) / 2 := by
      rw [hc4def] at hb3
      rw [neg_div]
      linarith
    linarith
  have hanti : StrictAntiOn (scR d q f ε) (Set.Icc (C / 2) (2 * C)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun y hy => by
      rw [interior_Icc] at hy
      have := hder y hy
      have : 0 < A / S := by positivity
      linarith
  have hleft : 0 < scR d q f ε (C / 2) := hreg1 _ hεC le_rfl
  have hright : scR d q f ε (2 * C) < 0 := hreg2 _ le_rfl
  obtain ⟨y₀, hy₀, hy₀z⟩ := intermediate_value_Icc' (by linarith : C / 2 ≤ 2 * C) hcont
    ⟨hright.le, hleft.le⟩
  have hy₀1 : C / 2 < y₀ := lt_of_le_of_ne hy₀.1 fun h => by rw [← h] at hy₀z; linarith
  have hy₀2 : y₀ < 2 * C := lt_of_le_of_ne hy₀.2 fun h => by rw [h] at hy₀z; linarith
  have hdiff : ∀ y ∈ interior (Set.Icc (C / 2) (2 * C)),
      HasDerivAt (fun y => -scR d q f ε y) (-deriv (scR d q f ε) y) y := by
    intro y hy
    rw [interior_Icc] at hy
    have h := hasDerivAt_scR (d := d) (q := q) (f := f) ε (by linarith [hy.1] : 0 < y)
    rw [h.deriv]
    exact h.neg
  have hmvt := (convex_Icc (C / 2) (2 * C)).mul_sub_le_image_sub_of_le_deriv
    (f := fun y => -scR d q f ε y) hcont.neg
    (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
    (C := c4) (fun y hy => by
      rw [(hdiff y hy).deriv]
      have := hder y (by rwa [interior_Icc] at hy)
      rw [hc4def]
      linarith)
  have hCmem : C ∈ Set.Icc (C / 2) (2 * C) := ⟨by linarith, by linarith⟩
  have hsC : scR d q f ε C = -scP q f d ε C := by
    rw [hsc C hC, div_self hC.ne', one_rpow]
    ring
  have hPC : |scP q f d ε C| ≤ ε ^ δ * K1 :=
    scP_bound1 hq hd0 hf hδe hε0 hε1 (hεC.trans (by linarith)) (by linarith : C ≤ 2 * C)
  have habs1 := le_abs_self (scP q f d ε C)
  have habs2 := neg_abs_le (scP q f d ε C)
  have hdist : c4 * |y₀ - C| ≤ ε ^ δ * K1 := by
    rcases le_total C y₀ with h | h
    · have := hmvt C hCmem y₀ hy₀ h
      simp only [hy₀z, neg_zero, hsC, neg_neg] at this
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have := hmvt y₀ hy₀ C hCmem h
      simp only [hy₀z, neg_zero, hsC, neg_neg, sub_zero] at this
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine ⟨y₀, hy₀1, hy₀2, hy₀z, ?_, ?_, ?_⟩
  · calc |y₀ - C| = c4 * |y₀ - C| / c4 := by field_simp
      _ ≤ ε ^ δ * K1 / c4 := div_le_div_of_nonneg_right hdist hc4.le
      _ = K1 / c4 * ε ^ δ := by ring
  · intro y hy1 hy2
    by_cases h : y ≤ C / 2
    · exact hreg1 y hy1 h
    · push Not at h
      have := hanti ⟨h.le, by linarith⟩ hy₀ hy2
      rwa [hy₀z] at this
  · intro y hy
    by_cases h : 2 * C ≤ y
    · exact hreg2 y h
    · push Not at h
      have := hanti hy₀ ⟨by linarith, h.le⟩ hy
      rwa [hy₀z] at this

theorem critPt_props (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ᶠ ξ in atTop,
      1 ≤ critPt d q f ξ ∧ HasDerivAt (realPhi d q f ξ) 0 (critPt d q f ξ) ∧
      (∀ x, 1 ≤ x → realPhi d q f ξ x ≤ realPhi d q f ξ (critPt d q f ξ)) ∧
      C₀ d q f / 2 < critPt d q f ξ * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp) ∧
      critPt d q f ξ * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp) < 2 * C₀ d q f ∧
      scR d q f (ξ ^ (-(1 / (d * f.lexp - 1))))
        (critPt d q f ξ * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp)) = 0 ∧
      |critPt d q f ξ * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp) - C₀ d q f| ≤
        M * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ δ ∧
      (∀ x, 1 ≤ x → HasDerivAt (realPhi d q f ξ) 0 x → x = critPt d q f ξ) := by
  obtain ⟨δ, hδ, ε₁, hε₁, -, M, hS⟩ := scR_structure hq hd hf
  refine ⟨δ, hδ, M, ?_⟩
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  have hk : 0 < 1 / (d * f.lexp - 1) := by
    have : 0 < d * f.lexp - 1 := by linarith
    positivity
  have hlim : Tendsto (fun ξ : ℝ => ξ ^ (-(1 / (d * f.lexp - 1)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hk
  have hlim2 : Tendsto (fun ξ : ℝ => (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp)) atTop (𝓝 0) := by
    have := hlim.rpow_const (p := d * f.lexp) (Or.inr (by linarith))
    rwa [zero_rpow (by linarith)] at this
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hε₁),
    hlim2.eventually (gt_mem_nhds (by linarith : (0:ℝ) < C₀ d q f / 2))] with ξ hξ h1 h2
  set ε := ξ ^ (-(1 / (d * f.lexp - 1))) with hεdef
  have hε : 0 < ε := rpow_pos_of_pos hξ _
  obtain ⟨y₀, hy1, hy2, hz, hloc, hpos, hneg⟩ := hS ε hε h1.le
  have hξε : ξ = ε ^ (1 - d * f.lexp) := (eps_pow hdk hξ).symm
  have hc : 0 < ε ^ (d * f.lexp) := rpow_pos_of_pos hε _
  have hinv : ε ^ (-(d * f.lexp)) * ε ^ (d * f.lexp) = 1 := by
    rw [← rpow_add hε, neg_add_cancel, rpow_zero]
  set x₀ := ε ^ (-(d * f.lexp)) * y₀ with hx₀def
  have hx0y : x₀ * ε ^ (d * f.lexp) = y₀ := by
    rw [hx₀def, mul_comm (ε ^ _) y₀, mul_assoc, hinv, mul_one]
  have hxy : ∀ x, x * ε ^ (d * f.lexp) = y₀ ↔ x = x₀ := by
    intro x
    constructor
    · intro h
      rw [hx₀def, ← h, mul_comm x, ← mul_assoc, hinv, one_mul]
    · rintro rfl
      exact hx0y
  have hx01 : 1 ≤ x₀ := by
    have : ε ^ (d * f.lexp) ≤ x₀ * ε ^ (d * f.lexp) := by rw [hx0y]; linarith
    nlinarith
  have hD : ∀ x, 0 < x → HasDerivAt (realPhi d q f ξ)
      ((ε ^ (-f.lexp) * (x * ε ^ (d * f.lexp)) ^ (1 / d - 1) * ε ^ (d * f.lexp)) *
        scR d q f ε (x * ε ^ (d * f.lexp))) x := by
    intro x hx
    have h := hasDerivAt_realPhi (d := d) (q := q) (f := f) (by linarith) hq hf.lexp_mem hε hx
    rw [← hξε] at h
    convert h using 1
    ring
  have hfac : ∀ x, 0 < x →
      0 < ε ^ (-f.lexp) * (x * ε ^ (d * f.lexp)) ^ (1 / d - 1) * ε ^ (d * f.lexp) := by
    intro x hx
    have := rpow_pos_of_pos (mul_pos hx hc) (1 / d - 1)
    have := rpow_pos_of_pos hε (-f.lexp)
    positivity
  have hsign_pos : ∀ x, 1 ≤ x → x < x₀ → 0 < scR d q f ε (x * ε ^ (d * f.lexp)) := by
    intro x hx1 hx2
    refine hpos _ (by nlinarith) ?_
    rw [← hx0y]
    exact mul_lt_mul_of_pos_right hx2 hc
  have hsign_neg : ∀ x, x₀ < x → scR d q f ε (x * ε ^ (d * f.lexp)) < 0 := by
    intro x hx
    refine hneg _ ?_
    rw [← hx0y]
    exact mul_lt_mul_of_pos_right hx hc
  have hderiv0 : HasDerivAt (realPhi d q f ξ) 0 x₀ := by
    have := hD x₀ (by linarith)
    rwa [hx0y, hz, mul_zero] at this
  have hu : ∃! x : ℝ, 1 ≤ x ∧ deriv (realPhi d q f ξ) x = 0 := by
    refine ⟨x₀, ⟨hx01, hderiv0.deriv⟩, fun x ⟨hx1, hx⟩ => ?_⟩
    rw [(hD x (by linarith)).deriv] at hx
    have hne := (hfac x (by linarith)).ne'
    rcases lt_trichotomy x x₀ with h | h | h
    · have := hsign_pos x hx1 h
      exact absurd hx (mul_ne_zero hne this.ne')
    · exact h
    · have := hsign_neg x h
      exact absurd hx (mul_ne_zero hne this.ne)
  have hcrit : critPt d q f ξ = x₀ := by
    unfold critPt
    rw [dite_eq_left hu]
    exact hu.unique hu.exists.choose_spec ⟨hx01, hderiv0.deriv⟩
  have huniq : ∀ x, 1 ≤ x → HasDerivAt (realPhi d q f ξ) 0 x → x = critPt d q f ξ := by
    intro x hx1 hx
    rw [hcrit]
    exact hu.unique ⟨hx1, hx.deriv⟩ ⟨hx01, hderiv0.deriv⟩
  rw [hcrit, hx0y] at *
  refine ⟨hx01, hderiv0, ?_, hy1, hy2, hz, hloc, huniq⟩
  have hdiff : ∀ x, 0 < x → DifferentiableAt ℝ (realPhi d q f ξ) x :=
    fun x hx => (hD x hx).differentiableAt
  have hcont : ContinuousOn (realPhi d q f ξ) (Set.Ici 1) :=
    fun x hx => (hdiff x (by linarith [show (1:ℝ) ≤ x from hx])).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (realPhi d q f ξ) (Set.Icc 1 x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.mono Set.Icc_subset_Ici_self)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hdiff x (by linarith [hx.1])).differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hD x (by linarith [hx.1])).deriv]
        exact (mul_pos (hfac x (by linarith [hx.1])) (hsign_pos x hx.1.le hx.2)).le)
  have hanti : AntitoneOn (realPhi d q f ξ) (Set.Ici x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) (hcont.mono (Set.Ici_subset_Ici.2 hx01))
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hdiff x (by linarith [show x₀ < x from hx])).differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx' : x₀ < x := hx
        rw [(hD x (by linarith)).deriv]
        exact (mul_neg_of_pos_of_neg (hfac x (by linarith)) (hsign_neg x hx')).le)
  intro x hx
  rcases le_total x x₀ with h | h
  · exact hmono ⟨hx, h⟩ ⟨hx01, le_rfl⟩ h
  · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h

end Selberg.GapTwo
