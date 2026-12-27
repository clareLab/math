module

public import SelbergOrthogonality.TwistPrimitive.MovingCore
public import SelbergOrthogonality.TwistPrimitive.Moment

@[expose] public section

noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Topology ENNReal

namespace Selberg.Explicit

lemma famR_continuous {T : ℕ} (hT : 0 < T) : Continuous (famR T) :=
  continuous_iff_continuousAt.2 fun t => (famR_hasDerivAt hT t).continuousAt

lemma measurableSet_cube (ι : Type*) [Countable ι] : MeasurableSet (cube ι) := by
  have : cube ι = ⋂ i, {y : ι → ℝ | |y i| ≤ 1} := by
    ext y; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const

namespace Moving

variable {ι : Type*} (H : Moving ι)

def τT (T : ℕ) : ℝ := (1 - 1 / 1000 : ℝ) ^ (2 * T)

def Yg (T k : ℕ) : ℝ := T + k / T

def V (T : ℕ) (P : Finset ℤ) (y : ι → ℝ) (Y : ℝ) : ℝ :=
  ∑ n ∈ H.IT T, (if n ∈ P then (1 : ℝ) else 0) * famR T (H.γ y n - Y)

def Adm (T : ℕ) (P : Finset ℤ) (nn : Fin (MT T) → ℤ) (kk : Fin (MT T) → ℕ) : Prop :=
  (∀ k, kk k ≤ T ^ 2) ∧ (∀ k k', k ≠ k' → (T : ℝ) ≤ (Yg T (kk k) - Yg T (kk k')) ^ 2) ∧
    ∀ k, (nn k ∈ P ↔ nn k + 1 ∉ P)

def Ev (B : ℝ → ℝ) (T : ℕ) (P : Finset ℤ) (nn : Fin (MT T) → ℤ)
    (kk : Fin (MT T) → ℕ) : Set (ι → ℝ) :=
  {y | Adm T P nn kk ∧ y ∈ cube ι ∧ ∀ k, |H.V T P y (Yg T (kk k)) -
    B (Yg T (kk k))| ≤ τT T ∧ |H.γ y (nn k) - Yg T (kk k)| ≤ 1 / T}

lemma Yg_mem {T k : ℕ} (hT : 0 < T) (hk : k ≤ T ^ 2) : Yg T k ∈ Icc (T : ℝ) (2 * T) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : (k : ℝ) / T ≤ T := by
    rw [div_le_iff₀ hT0]
    have : (k : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hk
    nlinarith
  constructor
  · unfold Yg; have : 0 ≤ (k : ℝ) / T := by positivity
    linarith
  · unfold Yg; linarith

lemma V_measurable {T : ℕ} (hT : 0 < T) (P : Finset ℤ) (Y : ℝ) :
    Measurable fun y => H.V T P y Y := by
  unfold V
  exact Finset.measurable_sum _ fun n _ =>
    measurable_const.mul ((famR_continuous hT).measurable.comp ((H.meas n).sub_const _))

lemma Ev_meas [Countable ι] {T : ℕ} (hT : 0 < T) (B : ℝ → ℝ) (P : Finset ℤ)
    (nn : Fin (MT T) → ℤ) (kk : Fin (MT T) → ℕ) : MeasurableSet (H.Ev B T P nn kk) := by
  by_cases hA : Adm T P nn kk
  · have e : H.Ev B T P nn kk = cube ι ∩ ⋂ k, ({y | |H.V T P y (Yg T (kk k)) -
        B (Yg T (kk k))| ≤ τT T} ∩ {y | |H.γ y (nn k) - Yg T (kk k)| ≤ 1 / T}) := by
      ext y
      simp [Ev, hA]
    rw [e]
    refine (measurableSet_cube ι).inter (MeasurableSet.iInter fun k => ?_)
    refine (measurableSet_le ?_ measurable_const).inter (measurableSet_le ?_ measurable_const)
    · exact continuous_abs.measurable.comp ((H.V_measurable hT P _).sub_const _)
    · exact continuous_abs.measurable.comp ((H.meas _).sub_const _)
  · have e : H.Ev B T P nn kk = ∅ := by
      ext y
      simp [Ev, hA]
    rw [e]
    exact MeasurableSet.empty

variable {H}

theorem Good.Ev_le [Countable ι] [DecidableEq ι] {T : ℕ} (hg : H.Good T)
    (B : ℝ → ℝ) (P : Finset ℤ) (nn : Fin (MT T) → ℤ) (kk : Fin (MT T) → ℕ) :
    Measure.infinitePi (fun _ : ι => unif) (H.Ev B T P nn kk) ≤
      ENNReal.ofReal ((8 * H.m * Real.log T * τT T / H.hh T) ^ MT T *
        (1 + MT T * H.hh T * (T : ℝ) ^ H.K) ^ (H.S T).card) := by
  have hT := hg.T_pos
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hL := hg.log_ge
  have hm := H.m_pos
  by_cases hA : Adm T P nn kk
  swap
  · have e : H.Ev B T P nn kk = ∅ := by
      ext y
      simp [Ev, hA]
    rw [e, measure_empty]
    exact bot_le
  have hh0 : 0 < H.hh T := by unfold hh; positivity
  have hτ0 : 0 ≤ τT T := by unfold τT; positivity
  have hY : ∀ k, Yg T (kk k) ∈ Icc (T : ℝ) (2 * T) := fun k => Yg_mem hT (hA.1 k)
  have key := infinitePi_le_of_diam (M := Fin (MT T)) (H.S T) (H.Ev B T P nn kk)
    (H.Ev_meas hT B P nn kk) (fun y hy i => hy.2.1 i) (fun k => H.v T (Yg T (kk k)))
    (fun k i hi => H.supp T _ i hi) (h := H.hh T) (ε := 8 * H.m * Real.log T * τT T)
    (δ := MT T * H.hh T * (T : ℝ) ^ H.K) hh0 (by positivity) (by positivity)
    (fun s hs i => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k, |s k * H.v T (Yg T (kk k)) i| ≤ ∑ _k : Fin (MT T), H.hh T * (T : ℝ) ^ H.K := by
            refine sum_le_sum fun k _ => ?_
            rw [abs_mul]
            have h1 : |s k| ≤ H.hh T := (norm_le_pi_norm s k).trans hs
            exact mul_le_mul h1 (H.v_le T _ i) (abs_nonneg _) hh0.le
        _ = MT T * H.hh T * (T : ℝ) ^ H.K := by simp; ring)
    (fun y s s' hs hs' h1 h2 => by
      obtain ⟨-, hy₁, hE₁⟩ := h1
      obtain ⟨-, hy₂, hE₂⟩ := h2
      set σ : Fin (MT T) → ℝ := s' - s with hσdef
      have he : (y + fun i => ∑ j, s' j * H.v T (Yg T (kk j)) i) =
          (y + fun i => ∑ j, s j * H.v T (Yg T (kk j)) i) +
            dirSum (fun k => H.v T (Yg T (kk k))) σ := by
        funext i
        simp only [Pi.add_apply, dirSum, hσdef, Pi.sub_apply, sub_mul, sum_sub_distrib]
        ring
      have hσ : ∀ k, |σ k| ≤ 2 * H.hh T := by
        intro k
        have h3 : ‖σ‖ ≤ ‖s'‖ + ‖s‖ := norm_sub_le _ _
        have h4 : |σ k| ≤ ‖σ‖ := norm_le_pi_norm σ k
        linarith
      have hMpos : 0 < MT T := by have := hg.M_pos; omega
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image (univ : Finset (Fin (MT T))) (fun k => |σ k|)
        ⟨⟨0, hMpos⟩, mem_univ _⟩
      have hj' : ∀ k, |σ k| ≤ |σ j| := fun k => hj k (mem_univ k)
      have hcore := hg.core hy₁ hy₂ he hY (fun k k' hkk => hA.2.1 k k' hkk) hσ P nn
        hA.2.2 (fun k => (hE₁ k).2) j hj'
      have hdiff : ∑ n ∈ H.IT T, (if n ∈ P then (1 : ℝ) else 0) *
          (famR T (H.γ (y + fun i => ∑ j, s' j * H.v T (Yg T (kk j)) i) n - Yg T (kk j)) -
            famR T (H.γ (y + fun i => ∑ j, s j * H.v T (Yg T (kk j)) i) n - Yg T (kk j))) =
          H.V T P (y + fun i => ∑ j, s' j * H.v T (Yg T (kk j)) i) (Yg T (kk j)) -
            H.V T P (y + fun i => ∑ j, s j * H.v T (Yg T (kk j)) i) (Yg T (kk j)) := by
        unfold V
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun n _ => by ring
      rw [hdiff] at hcore
      have hb1 := (hE₁ j).1
      have hb2 := (hE₂ j).1
      have htri : |H.V T P (y + fun i => ∑ j, s' j * H.v T (Yg T (kk j)) i) (Yg T (kk j)) -
          H.V T P (y + fun i => ∑ j, s j * H.v T (Yg T (kk j)) i) (Yg T (kk j))| ≤ 2 * τT T := by
        have := abs_sub_le (H.V T P (y + fun i => ∑ j, s' j * H.v T (Yg T (kk j)) i) (Yg T (kk j)))
          (B (Yg T (kk j)))
          (H.V T P (y + fun i => ∑ j, s j * H.v T (Yg T (kk j)) i) (Yg T (kk j)))
        rw [abs_sub_comm (B (Yg T (kk j)))] at this
        linarith
      have hmL : 0 < 4 * H.m * Real.log T := by positivity
      have h5 : |σ j| ≤ 8 * H.m * Real.log T * τT T := by
        have := hcore.trans htri
        rw [div_le_iff₀ hmL] at this
        linarith
      rw [norm_sub_rev]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs]
      exact (hj' k).trans h5)
  rw [Fintype.card_fin] at key
  exact key

end Moving

end Selberg.Explicit
