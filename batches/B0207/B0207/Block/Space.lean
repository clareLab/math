module

public import B0207.Kernel.Mollifier
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Metric Set Filter Asymptotics
open scoped RealInnerProductSpace

abbrev LTwo : Type := Lp ℝ 2 (volume : Measure (ℝ × ℝ × ℝ))

open Classical in
def toLTwo (f : ℝ × ℝ × ℝ → ℝ) : LTwo :=
  if h : MemLp f 2 volume then h.toLp f else 0

theorem toLTwo_of_memLp {f : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) :
    toLTwo f = hf.toLp f :=
  by simp [toLTwo, hf]

theorem toLTwo_sub {f g : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    toLTwo (f - g) = toLTwo f - toLTwo g := by
  rw [toLTwo_of_memLp hf, toLTwo_of_memLp hg, toLTwo_of_memLp (hf.sub hg)]
  rfl

theorem toLTwo_smul {f : ℝ × ℝ × ℝ → ℝ} (c : ℝ) (hf : MemLp f 2 volume) :
    toLTwo (c • f) = c • toLTwo f := by
  rw [toLTwo_of_memLp hf, toLTwo_of_memLp (hf.const_smul c), MemLp.toLp_const_smul c hf]

theorem inner_toLTwo {f g : ℝ × ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪toLTwo f, toLTwo g⟫ = ∫ w, f w * g w := by
  rw [toLTwo_of_memLp hf, toLTwo_of_memLp hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w h1 h2
  rw [h1, h2, Real.inner_apply]

theorem memLp_scaledTranslate {r : ℝ} (hr : r ≠ 0) (x : ℝ × ℝ × ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) : MemLp (scaledTranslate r x φ) 2 volume :=
  (continuous_scaledTranslate r x hφ.continuous).memLp_of_hasCompactSupport
    (hasCompactSupport_scaledTranslate hr x hφ.hasCompactSupport)

theorem norm_toLTwo_scaledTranslate_sq {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ)
    {φ : ℝ × ℝ × ℝ → ℝ} (h : MemLp (scaledTranslate r x φ) 2 volume) :
    ‖toLTwo (scaledTranslate r x φ)‖ ^ 2 = ∫ w, φ w * φ w := by
  rw [← real_inner_self_eq_norm_sq, inner_toLTwo h h, integral_scaledTranslate_mul hr]

theorem scaledTranslate_sub_sub_smul (r : ℝ) (x : ℝ × ℝ × ℝ) (φ χ ρ : ℝ × ℝ × ℝ → ℝ)
    (c : ℝ) : scaledTranslate r x (fun w => φ w - χ w - c * ρ w) =
      scaledTranslate r x φ - scaledTranslate r x χ - c • scaledTranslate r x ρ := by
  funext z
  simp only [scaledTranslate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_of_norm_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, |t| ≤ δ → ‖f (s + t) - f s - t • f'‖ ≤ c * t ^ 2) : HasDerivAt f f' s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound c ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Real.norm_eq_abs (t ^ 2), abs_of_nonneg (sq_nonneg t)]
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  exact h t ht.le

theorem le_mul_sqrt_of_sq_le {a b V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2 * V) :
    a ≤ b * Real.sqrt V := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

theorem ballVolume_nonneg : 0 ≤ ballVolume := measureReal_nonneg

theorem hasDerivAt_toLTwo_scaledTranslate {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ) (i : Fin 2)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) (s : ℝ) :
    HasDerivAt (fun t => r • toLTwo (scaledTranslate r (heisenbergMul x (horizontalStep i t)) φ))
      (toLTwo (scaledTranslate r (heisenbergMul x (horizontalStep i s))
        (horizontalDerivative i φ))) s := by
  set x' := heisenbergMul x (horizontalStep i s)
  obtain ⟨M, hM⟩ := ((hφ.horizontalDerivative i).horizontalDerivative i).exists_abs_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hY := hφ.horizontalDerivative i
  refine hasDerivAt_of_norm_le_sq (δ := r) hr (c := M * Real.sqrt ballVolume / r)
    fun t ht => ?_
  have hx : heisenbergMul x (horizontalStep i (s + t)) =
      heisenbergMul x' (horizontalStep i t) := by
    rw [horizontalStep_add, heisenbergMul_assoc]
  have htr : |t / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact ht
  have m1 := memLp_scaledTranslate hr.ne' (heisenbergMul x' (horizontalStep i t)) hφ
  have m2 := memLp_scaledTranslate hr.ne' x' hφ
  have m3 := memLp_scaledTranslate hr.ne' x' hY
  rw [scaledTranslate_heisenbergMul_horizontalStep] at m1
  set R : ℝ × ℝ × ℝ → ℝ := fun w => φ (heisenbergMul (horizontalStep i (-(t / r))) w) - φ w -
    (t / r) * horizontalDerivative i φ w with hR
  have hRe : scaledTranslate r x' R = scaledTranslate r x'
      (fun w => φ (heisenbergMul (horizontalStep i (-(t / r))) w)) -
      scaledTranslate r x' φ - (t / r) • scaledTranslate r x' (horizontalDerivative i φ) :=
    scaledTranslate_sub_sub_smul r x' _ φ _ (t / r)
  have mR : MemLp (scaledTranslate r x' R) 2 volume := by
    rw [hRe]
    exact (m1.sub m2).sub (m3.const_smul _)
  have key : r • toLTwo (scaledTranslate r (heisenbergMul x (horizontalStep i (s + t))) φ) -
      r • toLTwo (scaledTranslate r x' φ) -
      t • toLTwo (scaledTranslate r x' (horizontalDerivative i φ)) =
      r • toLTwo (scaledTranslate r x' R) := by
    rw [hRe, hx, scaledTranslate_heisenbergMul_horizontalStep, toLTwo_sub (m1.sub m2)
      (m3.const_smul _), toLTwo_sub m1 m2, toLTwo_smul _ m3, smul_sub, smul_sub, smul_smul,
      mul_div_cancel₀ _ hr.ne']
  rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hsq : ‖toLTwo (scaledTranslate r x' R)‖ ^ 2 ≤ (M * (t / r) ^ 2) ^ 2 * ballVolume := by
    rw [norm_toLTwo_scaledTranslate_sq hr x' mR]
    have := integral_horizontal_taylor_sq_le hφ i hM htr
    simpa only [hR, sq] using this
  have hle := le_mul_sqrt_of_sq_le (norm_nonneg _) (by positivity) hsq
  calc r * ‖toLTwo (scaledTranslate r x' R)‖ ≤ r * (M * (t / r) ^ 2 * Real.sqrt ballVolume) :=
        mul_le_mul_of_nonneg_left hle hr.le
    _ = M * Real.sqrt ballVolume / r * t ^ 2 := by
        field_simp

abbrev BlockHilbert (K : ℕ) : Type := PiLp 2 fun _ : Fin (K + 1) => LTwo

def blockPoint (K : ℕ) (x : ℝ × ℝ × ℝ) : BlockHilbert K :=
  WithLp.toLp 2 fun e => ((2 : ℝ) ^ (e : ℕ)) • toLTwo (scaledTranslate (2 ^ (e : ℕ)) x mollifier)

def blockVector (K : ℕ) (x : ℝ × ℝ × ℝ) (i : Fin 2) : BlockHilbert K :=
  WithLp.toLp 2 fun e =>
    toLTwo (scaledTranslate (2 ^ (e : ℕ)) x (horizontalDerivative i mollifier))

theorem hasDerivAt_inner_blockPoint (K : ℕ) (a : BlockHilbert K) (x : ℝ × ℝ × ℝ) (i : Fin 2)
    (s : ℝ) : HasDerivAt (fun t => ⟪a, blockPoint K (heisenbergMul x (horizontalStep i t))⟫)
      ⟪a, blockVector K (heisenbergMul x (horizontalStep i s)) i⟫ s := by
  simp only [PiLp.inner_apply, blockPoint, blockVector]
  refine HasDerivAt.fun_sum fun e _ => ?_
  have h := (hasDerivAt_const s (a e)).inner ℝ (hasDerivAt_toLTwo_scaledTranslate
    (r := 2 ^ (e : ℕ)) (by positivity) x i isTestFunction_mollifier s)
  simpa using h

def mollifierEnergy : ℝ :=
  ∑ i : Fin 2, ∫ w, horizontalDerivative i mollifier w ^ 2

theorem mollifierEnergy_nonneg : 0 ≤ mollifierEnergy :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem norm_blockVector_sq (K : ℕ) (x : ℝ × ℝ × ℝ) (i : Fin 2) :
    ‖blockVector K x i‖ ^ 2 = ((K : ℝ) + 1) * ∫ w, horizontalDerivative i mollifier w ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ e : Fin (K + 1), ‖blockVector K x i e‖ ^ 2 =
      ∫ w, horizontalDerivative i mollifier w ^ 2 := by
    intro e
    simp only [blockVector, PiLp.toLp_apply]
    rw [norm_toLTwo_scaledTranslate_sq (by positivity) x
      (memLp_scaledTranslate (by positivity) x (isTestFunction_mollifier.horizontalDerivative i))]
    simp only [sq]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem inner_blockVector_sq_le (K : ℕ) (a : BlockHilbert K) (x : ℝ × ℝ × ℝ) (i : Fin 2) :
    ⟪a, blockVector K x i⟫ ^ 2 ≤
      ‖a‖ ^ 2 * (((K : ℝ) + 1) * ∫ w, horizontalDerivative i mollifier w ^ 2) := by
  rw [← norm_blockVector_sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

def IsNormingFunctional (K : ℕ) (D : ℝ) (a : BlockHilbert K) : Prop :=
  ∀ y, ‖a‖ ^ 2 + ∑ i : Fin 2, (⟪a, blockVector K y i⟫ / D) ^ 2 ≤ 1

theorem isNormingFunctional_zero (K : ℕ) (D : ℝ) : IsNormingFunctional K D 0 := by
  intro y
  simp

theorem IsNormingFunctional.neg {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) : IsNormingFunctional K D (-a) := by
  intro y
  simpa [inner_neg_left, neg_div] using ha y

theorem IsNormingFunctional.norm_le_one {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) : ‖a‖ ≤ 1 := by
  have h := ha 0
  have hs : 0 ≤ ∑ i : Fin 2, (⟪a, blockVector K 0 i⟫ / D) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg a]

theorem IsNormingFunctional.abs_inner_le {K : ℕ} {D : ℝ} (hD : 0 < D) {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (y : ℝ × ℝ × ℝ) (i : Fin 2) :
    |⟪a, blockVector K y i⟫| ≤ D := by
  have h := ha y
  have hs : (⟪a, blockVector K y i⟫ / D) ^ 2 ≤ ∑ j : Fin 2, (⟪a, blockVector K y j⟫ / D) ^ 2 :=
    Finset.single_le_sum (f := fun j => (⟪a, blockVector K y j⟫ / D) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : (⟪a, blockVector K y i⟫ / D) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
  have h2 : |⟪a, blockVector K y i⟫ / D| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact h1
  rw [abs_div, abs_of_pos hD, div_le_one hD] at h2
  exact h2

theorem isNormingFunctional_of_norm_le {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (h : ‖a‖ ^ 2 * (1 + ((K : ℝ) + 1) * mollifierEnergy / D ^ 2) ≤ 1) :
    IsNormingFunctional K D a := by
  intro y
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hb : ∀ i : Fin 2, (⟪a, blockVector K y i⟫ / D) ^ 2 ≤
      ‖a‖ ^ 2 * (((K : ℝ) + 1) * ∫ w, horizontalDerivative i mollifier w ^ 2) / D ^ 2 := by
    intro i
    rw [div_pow]
    exact div_le_div_of_nonneg_right (inner_blockVector_sq_le K a y i) hD2
  have expand : ‖a‖ ^ 2 * (1 + ((K : ℝ) + 1) * mollifierEnergy / D ^ 2) = ‖a‖ ^ 2 +
      ‖a‖ ^ 2 * (((K : ℝ) + 1) * ∫ w, horizontalDerivative 0 mollifier w ^ 2) / D ^ 2 +
      ‖a‖ ^ 2 * (((K : ℝ) + 1) * ∫ w, horizontalDerivative 1 mollifier w ^ 2) / D ^ 2 := by
    simp only [mollifierEnergy, Fin.sum_univ_two]
    ring
  rw [Fin.sum_univ_two]
  linarith [hb 0, hb 1]

def blockNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) : ℝ :=
  sSup ((fun a => ⟪a, u⟫) '' {a | IsNormingFunctional K D a})

theorem bddAbove_blockNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    BddAbove ((fun a => ⟪a, u⟫) '' {a | IsNormingFunctional K D a}) := by
  refine ⟨‖u‖, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  calc ⟪a, u⟫ ≤ ‖a‖ * ‖u‖ := real_inner_le_norm a u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ha.norm_le_one (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem inner_le_blockNorm {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (u : BlockHilbert K) : ⟪a, u⟫ ≤ blockNorm K D u :=
  le_csSup (bddAbove_blockNorm K D u) ⟨a, ha, rfl⟩

theorem blockNorm_le {K : ℕ} {D c : ℝ} {u : BlockHilbert K}
    (h : ∀ a, IsNormingFunctional K D a → ⟪a, u⟫ ≤ c) : blockNorm K D u ≤ c := by
  refine csSup_le ⟨_, 0, isNormingFunctional_zero K D, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem blockNorm_nonneg (K : ℕ) (D : ℝ) (u : BlockHilbert K) : 0 ≤ blockNorm K D u := by
  have h := inner_le_blockNorm (isNormingFunctional_zero K D) u
  simpa using h

theorem blockNorm_le_norm (K : ℕ) (D : ℝ) (u : BlockHilbert K) : blockNorm K D u ≤ ‖u‖ :=
  blockNorm_le fun a ha =>
    (real_inner_le_norm a u).trans
      ((mul_le_mul_of_nonneg_right ha.norm_le_one (norm_nonneg u)).trans (one_mul _).le)

theorem blockNorm_add_le (K : ℕ) (D : ℝ) (u v : BlockHilbert K) :
    blockNorm K D (u + v) ≤ blockNorm K D u + blockNorm K D v :=
  blockNorm_le fun a ha => by
    rw [inner_add_right]
    exact add_le_add (inner_le_blockNorm ha u) (inner_le_blockNorm ha v)

theorem blockNorm_neg (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    blockNorm K D (-u) = blockNorm K D u := by
  refine le_antisymm (blockNorm_le fun a ha => ?_) (blockNorm_le fun a ha => ?_)
  · rw [inner_neg_right, ← inner_neg_left]
    exact inner_le_blockNorm ha.neg u
  · rw [← neg_neg u, inner_neg_right, ← inner_neg_left, neg_neg]
    exact inner_le_blockNorm ha.neg (-u)

theorem blockNorm_smul (K : ℕ) (D c : ℝ) (u : BlockHilbert K) :
    blockNorm K D (c • u) = |c| * blockNorm K D u := by
  have hpos : ∀ c : ℝ, 0 ≤ c → ∀ u, blockNorm K D (c • u) = c * blockNorm K D u := by
    intro c hc u
    refine le_antisymm (blockNorm_le fun a ha => ?_) ?_
    · rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left (inner_le_blockNorm ha u) hc
    · rcases hc.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
        exact blockNorm_nonneg K D _
      · rw [← le_div_iff₀' h0]
        refine blockNorm_le fun a ha => ?_
        rw [le_div_iff₀' h0, ← inner_smul_right]
        exact inner_le_blockNorm ha _
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, hpos c hc]
  · rw [abs_of_neg hc, ← blockNorm_neg, ← neg_smul, hpos (-c) (by linarith)]

def blockNormConstant (K : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt (1 + ((K : ℝ) + 1) * mollifierEnergy / D ^ 2)

theorem blockNormConstant_sq (K : ℕ) (D : ℝ) :
    blockNormConstant K D ^ 2 = 1 + ((K : ℝ) + 1) * mollifierEnergy / D ^ 2 :=
  Real.sq_sqrt (by have := mollifierEnergy_nonneg; positivity)

theorem one_le_blockNormConstant (K : ℕ) (D : ℝ) : 1 ≤ blockNormConstant K D := by
  rw [blockNormConstant, Real.one_le_sqrt]
  have := mollifierEnergy_nonneg
  have : 0 ≤ ((K : ℝ) + 1) * mollifierEnergy / D ^ 2 := by positivity
  linarith

theorem norm_le_blockNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    ‖u‖ ≤ blockNormConstant K D * blockNorm K D u := by
  set β := blockNormConstant K D
  have hβ : 0 < β := lt_of_lt_of_le one_pos (one_le_blockNormConstant K D)
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu, norm_zero]
    exact mul_nonneg hβ.le (blockNorm_nonneg K D _)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set a := (β * ‖u‖)⁻¹ • u
  have hna : ‖a‖ = β⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have ha : IsNormingFunctional K D a := by
    refine isNormingFunctional_of_norm_le ?_
    rw [hna, ← blockNormConstant_sq, inv_pow, inv_mul_cancel₀ (by positivity)]
  have h := inner_le_blockNorm ha u
  rw [inner_smul_left, real_inner_self_eq_norm_sq] at h
  simp only [conj_trivial] at h
  have : ‖u‖ = β * ((β * ‖u‖)⁻¹ * ‖u‖ ^ 2) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h hβ.le

theorem blockNorm_eq_zero {K : ℕ} {D : ℝ} {u : BlockHilbert K} (h : blockNorm K D u = 0) :
    u = 0 := by
  have := norm_le_blockNorm K D u
  rw [h, mul_zero] at this
  exact norm_le_zero_iff.mp this

def BlockSpace (K : ℕ) (_ : ℝ) : Type := BlockHilbert K

instance (K : ℕ) (D : ℝ) : AddCommGroup (BlockSpace K D) :=
  inferInstanceAs (AddCommGroup (BlockHilbert K))

instance (K : ℕ) (D : ℝ) : Module ℝ (BlockSpace K D) :=
  inferInstanceAs (Module ℝ (BlockHilbert K))

def blockNormGroupNorm (K : ℕ) (D : ℝ) : AddGroupNorm (BlockSpace K D) where
  toFun u := blockNorm K D u
  map_zero' := by
    refine le_antisymm ?_ (blockNorm_nonneg K D _)
    exact (blockNorm_le_norm K D 0).trans (by simp)
  add_le' u v := blockNorm_add_le K D u v
  neg' u := blockNorm_neg K D u
  eq_zero_of_map_eq_zero' _ h := blockNorm_eq_zero h

instance (K : ℕ) (D : ℝ) : NormedAddCommGroup (BlockSpace K D) :=
  (blockNormGroupNorm K D).toNormedAddCommGroup

theorem norm_blockSpace {K : ℕ} {D : ℝ} (u : BlockSpace K D) : ‖u‖ = blockNorm K D u := rfl

instance (K : ℕ) (D : ℝ) : NormedSpace ℝ (BlockSpace K D) where
  norm_smul_le c u := by
    rw [norm_blockSpace, norm_blockSpace, Real.norm_eq_abs]
    exact (blockNorm_smul K D c u).le

def toBlockSpace (K : ℕ) (D : ℝ) : BlockHilbert K ≃ₗ[ℝ] BlockSpace K D :=
  LinearEquiv.refl ℝ (BlockHilbert K)

theorem norm_toBlockSpace (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    ‖toBlockSpace K D u‖ = blockNorm K D u := rfl

end

end B0207
