module

public import B0039.Hadamard.Basic
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]

theorem quadrilateral (x₁ x₂ x₃ x₄ : X) :
    dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2 ≤
      dist x₁ x₂ ^ 2 + dist x₂ x₃ ^ 2 + dist x₃ x₄ ^ 2 + dist x₄ x₁ ^ 2 := by
  have h2 := cn x₁ x₃ x₂
  have h4 := cn x₁ x₃ x₄
  have ht := dist_triangle x₂ (mid x₁ x₃) x₄
  have h0 := dist_nonneg (x := x₂) (y := x₄)
  have hsq : dist x₂ x₄ ^ 2 ≤ 2 * dist x₂ (mid x₁ x₃) ^ 2 + 2 * dist x₄ (mid x₁ x₃) ^ 2 := by
    rw [dist_comm (mid x₁ x₃) x₄] at ht
    nlinarith [sq_nonneg (dist x₂ (mid x₁ x₃) - dist x₄ (mid x₁ x₃))]
  rw [dist_comm x₂ x₁, dist_comm x₄ x₃] at *
  nlinarith

variable {ι : Type*} [Fintype ι]

def wvar (w : ι → ℝ) (x : ι → X) (z : X) : ℝ := ∑ j, w j * dist z (x j) ^ 2

omit [CompleteSpace X] [IsHadamard X] in
theorem wvar_nonneg {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (x : ι → X) (z : X) : 0 ≤ wvar w x z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

omit [CompleteSpace X] [IsHadamard X] in
theorem continuous_wvar (w : ι → ℝ) (x : ι → X) : Continuous (wvar w x) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_id.dist continuous_const).pow 2)

theorem wvar_mid {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (x : ι → X) (z z' : X) :
    wvar w x (mid z z') ≤ wvar w x z / 2 + wvar w x z' / 2 - dist z z' ^ 2 / 4 := by
  unfold wvar
  have h : ∀ j, w j * dist (mid z z') (x j) ^ 2 ≤
      w j * dist z (x j) ^ 2 / 2 + w j * dist z' (x j) ^ 2 / 2 - w j * dist z z' ^ 2 / 4 := by
    intro j
    have h1 := cn z z' (x j)
    rw [dist_comm (x j) (mid z z'), dist_comm (x j) z, dist_comm (x j) z'] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (hw j)]
  calc ∑ j, w j * dist (mid z z') (x j) ^ 2
      ≤ ∑ j, (w j * dist z (x j) ^ 2 / 2 + w j * dist z' (x j) ^ 2 / 2 -
          w j * dist z z' ^ 2 / 4) := Finset.sum_le_sum fun j _ => h j
    _ = (∑ j, w j * dist z (x j) ^ 2) / 2 + (∑ j, w j * dist z' (x j) ^ 2) / 2 -
          (∑ j, w j) * dist z z' ^ 2 / 4 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
          Finset.sum_mul, Finset.sum_div]
    _ = _ := by rw [hsum, one_mul]

theorem exists_min_wvar [Nonempty X] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (x : ι → X) : ∃ b, ∀ z, wvar w x b ≤ wvar w x z := by
  set M := sInf (Set.range (wvar w x)) with hMdef
  have hbdd : BddBelow (Set.range (wvar w x)) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact wvar_nonneg hw x z⟩
  have hM : ∀ z, M ≤ wvar w x z := fun z => csInf_le hbdd ⟨z, rfl⟩
  have hne : (Set.range (wvar w x)).Nonempty := Set.range_nonempty _
  have hseq : ∀ k : ℕ, ∃ z, wvar w x z < M + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right M (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨z, hz⟩
  choose z hz using hseq
  have hdist : ∀ k l, dist (z k) (z l) ^ 2 ≤ 2 / ((k : ℝ) + 1) + 2 / ((l : ℝ) + 1) := by
    intro k l
    have h1 := wvar_mid hw hsum x (z k) (z l)
    have h2 := hM (mid (z k) (z l))
    have h3 := hz k
    have h4 := hz l
    have e1 : 2 * (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) := by ring
    have e2 : 2 * (1 / ((l : ℝ) + 1)) = 2 / ((l : ℝ) + 1) := by ring
    nlinarith
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (N : ℝ) ≤ l := by exact_mod_cast hl
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have h6 : ε ^ 2 / 2 * (4 / ε ^ 2) = 2 := by
      field_simp
      ring
    have h1 : 2 / ((k : ℝ) + 1) < ε ^ 2 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h5 : 4 / ε ^ 2 < (k : ℝ) + 1 := by linarith
      nlinarith [mul_lt_mul_of_pos_left h5 (by positivity : (0 : ℝ) < ε ^ 2 / 2)]
    have h2 : 2 / ((l : ℝ) + 1) < ε ^ 2 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h5 : 4 / ε ^ 2 < (l : ℝ) + 1 := by linarith
      nlinarith [mul_lt_mul_of_pos_left h5 (by positivity : (0 : ℝ) < ε ^ 2 / 2)]
    have h3 := hdist k l
    have h4 : dist (z k) (z l) ^ 2 < ε ^ 2 := by linarith
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 h4
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨b, fun y => (le_of_tendsto_of_tendsto ((continuous_wvar w x).tendsto b |>.comp hb)
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    (Eventually.of_forall fun k => (hz k).le)).trans ?_⟩
  rw [add_zero]
  exact hM y

theorem variance_ineq {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (x : ι → X)
    {b : X} (hb : ∀ z, wvar w x b ≤ wvar w x z) (z : X) :
    wvar w x b + dist z b ^ 2 ≤ wvar w x z := by
  have hk : ∀ k : ℕ, ∀ y, wvar w x b + (1 - (1 / 2 : ℝ) ^ k) * dist y b ^ 2 ≤ wvar w x y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp only [pow_zero, sub_self, zero_mul, add_zero]
      exact hb y
    | succ k ih =>
      intro y
      have h1 := wvar_mid hw hsum x b y
      have h2 := ih (mid b y)
      rw [dist_mid_left] at h2
      rw [dist_comm y b, pow_succ]
      have h3 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      nlinarith [sq_nonneg (dist b y)]
  have hlim : Tendsto (fun k : ℕ => wvar w x b + (1 - (1 / 2 : ℝ) ^ k) * dist z b ^ 2) atTop
      (𝓝 (wvar w x b + (1 - 0) * dist z b ^ 2)) :=
    tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_sub 1).mul_const _)
  rw [sub_zero, one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun k => hk k z)

end

end B0039
