module

public import B0167.Permanent.Influence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

def pathMatrix (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (C t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j * exp (t * u i j / C)

def linearStatistic (u : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, u i (σ i)

def marginalMean (u : Fin n → Fin n → ℝ) (ν : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ k, ∑ x, rowMarginal ν k x * u k x

theorem sum_mul_linearStatistic (u : Fin n → Fin n → ℝ) (ν : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ, ν σ * linearStatistic u σ = marginalMean u ν := by
  unfold linearStatistic marginalMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_mul_comp_eq_sum_rowMarginal ν k (u k)]

theorem permWeight_pathMatrix (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ)
    (C t : ℝ) (σ : Equiv.Perm (Fin n)) :
    permWeight (pathMatrix A u C t) σ = permWeight A σ * exp (t * linearStatistic u σ / C) := by
  unfold permWeight pathMatrix linearStatistic
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]

theorem pathMatrix_zero (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (C : ℝ) :
    pathMatrix A u C 0 = A := by
  funext i j
  simp [pathMatrix]

theorem restrictRow_pathMatrix (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ)
    (C t : ℝ) (r c : Fin n) :
    restrictRow (pathMatrix A u C t) r c = pathMatrix (restrictRow A r c) u C t := by
  funext i j
  simp only [restrictRow, pathMatrix]
  split_ifs <;> simp

def pathMass (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (C s : ℝ) : ℝ :=
  ∑ σ, permWeight (pathMatrix M u C s) σ

theorem hasDerivAt_pathMass (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin n → ℝ) (C t : ℝ) :
    HasDerivAt (pathMass M u C)
      ((∑ σ, permWeight (pathMatrix M u C t) σ * linearStatistic u σ) / C) t := by
  have h := HasDerivAt.fun_sum (u := univ) (x := t) fun σ (_ : σ ∈ univ) =>
    ((((hasDerivAt_id' t).mul_const (linearStatistic u σ)).div_const C).exp).const_mul
      (permWeight M σ)
  have e1 : pathMass M u C = fun s => ∑ σ, permWeight M σ * exp (s * linearStatistic u σ / C) := by
    funext s
    exact Finset.sum_congr rfl fun σ _ => permWeight_pathMatrix M u C s σ
  rw [e1]
  convert h using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [permWeight_pathMatrix]
  ring

theorem permWeight_pathMatrix_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (u : Fin n → Fin n → ℝ) (C t : ℝ) (τ : Equiv.Perm (Fin n)) :
    0 ≤ permWeight (pathMatrix M u C t) τ := by
  rw [permWeight_pathMatrix]
  exact mul_nonneg (permWeight_nonneg hM τ) (exp_pos _).le

theorem pathMass_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hZ : 0 < ∑ σ, permWeight M σ) (u : Fin n → Fin n → ℝ) (C t : ℝ) :
    0 < pathMass M u C t := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun σ => permWeight M σ) (by simpa using hZ)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun τ => permWeight (pathMatrix M u C t) τ)
    (fun τ _ => permWeight_pathMatrix_nonneg hM u C t τ) (mem_univ σ))
  rw [permWeight_pathMatrix]
  exact mul_pos hσ (exp_pos _)

theorem div_sum_permWeight_eq_marginalMean (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Fin n → ℝ) :
    (∑ σ, permWeight M σ * linearStatistic u σ) / ∑ σ, permWeight M σ =
      marginalMean u (permanentLaw M) := by
  rw [← sum_mul_linearStatistic, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold permanentLaw
  rw [show (∏ i, M i (σ i)) = permWeight M σ from rfl,
    show (∑ τ : Equiv.Perm (Fin n), ∏ i, M i (τ i)) = ∑ τ, permWeight M τ from rfl]
  ring

theorem rowMarginal_eq_div_sum_restrictRow (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowMarginal (permanentLaw M) i j =
      (∑ σ, permWeight (restrictRow M i j) σ) / ∑ σ, permWeight M σ := by
  rw [rowMarginal_permanentLaw]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => (permWeight_restrictRow M i j σ).symm

theorem isRatioBounded_pathMatrix {A : Matrix (Fin n) (Fin n) ℝ} {K C D : ℝ}
    (hA : IsRatioBounded A K) (hC : 0 < C) (hD0 : 0 ≤ D) {u : Fin n → Fin n → ℝ}
    (hD : ∀ i j, |u i j| ≤ D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsRatioBounded (pathMatrix A u C t) (K * exp (2 * D / C)) := by
  refine ⟨fun i j => mul_pos (hA.1 i j) (exp_pos _), fun i j k l => ?_⟩
  simp only [pathMatrix]
  have hK := hA.2 i j k l
  have he : exp (t * u i j / C) ≤ exp (2 * D / C) * exp (t * u k l / C) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    rw [← add_div, div_le_div_iff_of_pos_right hC]
    have h1 := abs_le.1 (hD i j)
    have h2 := abs_le.1 (hD k l)
    nlinarith
  have hpos := hA.1 k l
  have hk0 : 0 ≤ K := le_trans zero_le_one (hA.one_le i)
  calc A i j * exp (t * u i j / C) ≤ (K * A k l) * (exp (2 * D / C) * exp (t * u k l / C)) :=
        mul_le_mul hK he (exp_pos _).le (mul_nonneg hk0 hpos.le)
    _ = K * exp (2 * D / C) * (A k l * exp (t * u k l / C)) := by ring

theorem abs_marginalMean_sub_le {ν ν' : Equiv.Perm (Fin n) → ℝ} {u : Fin n → Fin n → ℝ} {D : ℝ}
    (hD : ∀ i j, |u i j| ≤ D) :
    |marginalMean u ν - marginalMean u ν'| ≤
      D * ∑ k, ∑ x, |rowMarginal ν k x - rowMarginal ν' k x| := by
  unfold marginalMean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD k x) (abs_nonneg _)

theorem abs_log_rowMarginal_pathMatrix_sub_le {A : Matrix (Fin n) (Fin n) ℝ} {K C D : ℝ}
    (hA : IsRatioBounded A K) (hC : 0 < C) (hD0 : 0 ≤ D) {u : Fin n → Fin n → ℝ}
    (hD : ∀ i j, |u i j| ≤ D) (i j : Fin n) :
    |log (rowMarginal (permanentLaw (pathMatrix A u C 1)) i j) -
      log (rowMarginal (permanentLaw A) i j)| ≤ D * (2 + 2 * (K * exp (2 * D / C)) ^ 2) / C := by
  have hApos := hA.1
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j => (hApos i j).le
  have hBnn : ∀ s, ∀ a b, 0 ≤ pathMatrix A u C s a b := fun s a b =>
    (mul_pos (hApos a b) (exp_pos _)).le
  have hcard : (univ : Finset (Fin n)).card = (univ : Finset (Fin n)).card := rfl
  have hZA : 0 < ∑ σ, permWeight A σ := by
    have := sum_permWeight_blockMatrix_pos hApos hcard
    rwa [blockMatrix_univ] at this
  have hZr : ∀ l, 0 < ∑ σ, permWeight (restrictRow A i l) σ := by
    intro l
    have h := sum_permWeight_restrictRow_blockMatrix_ne_zero hApos hcard (mem_univ i)
      (mem_univ l)
    rw [blockMatrix_univ] at h
    exact lt_of_le_of_ne (Finset.sum_nonneg fun τ _ =>
      permWeight_nonneg (restrictRow_nonneg hAnn i l) τ) (Ne.symm h)
  have hgpos : ∀ l s, 0 < pathMass (restrictRow A i l) u C s := fun l s =>
    pathMass_pos (restrictRow_nonneg hAnn i l) (hZr l) u C s
  have hGpos : ∀ s, 0 < pathMass A u C s := fun s => pathMass_pos hAnn hZA u C s
  have hmarg : ∀ s l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l =
      pathMass (restrictRow A i l) u C s / pathMass A u C s := by
    intro s l
    rw [rowMarginal_eq_div_sum_restrictRow, restrictRow_pathMatrix]
    rfl
  have hderiv : ∀ s, HasDerivAt
      (fun s => log (pathMass (restrictRow A i j) u C s) - log (pathMass A u C s))
      ((marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s)) -
        marginalMean u (permanentLaw (pathMatrix A u C s))) / C) s := by
    intro s
    have h1 := (hasDerivAt_pathMass (restrictRow A i j) u C s).log (hgpos j s).ne'
    have h2 := (hasDerivAt_pathMass A u C s).log (hGpos s).ne'
    refine (h1.sub h2).congr_deriv ?_
    rw [← div_sum_permWeight_eq_marginalMean, ← div_sum_permWeight_eq_marginalMean]
    unfold pathMass
    ring
  have hmix : ∀ s, marginalMean u (permanentLaw (pathMatrix A u C s)) =
      ∑ l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
        marginalMean u (permanentLaw (pathMatrix (restrictRow A i l) u C s)) := by
    intro s
    have hdec : ∀ k x, rowMarginal (permanentLaw (pathMatrix A u C s)) k x =
        ∑ l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
          rowMarginal (permanentLaw (restrictRow (pathMatrix A u C s) i l)) k x :=
      fun k x => rowMarginal_eq_sum_restrictRow (hBnn s) univ (fun _ => i) id
        (fun σ _ => by simp) k x
    calc marginalMean u (permanentLaw (pathMatrix A u C s))
        = ∑ k, ∑ x, ∑ l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
            (rowMarginal (permanentLaw (restrictRow (pathMatrix A u C s) i l)) k x * u k x) := by
          unfold marginalMean
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hdec k x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
      _ = ∑ k, ∑ l, ∑ x, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
            (rowMarginal (permanentLaw (restrictRow (pathMatrix A u C s) i l)) k x * u k x) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ x, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
            (rowMarginal (permanentLaw (restrictRow (pathMatrix A u C s) i l)) k x * u k x) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold marginalMean
          rw [restrictRow_pathMatrix]
          simp only [Finset.mul_sum]
  have hbound : ∀ s, 0 ≤ s → s ≤ 1 →
      |(marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s)) -
        marginalMean u (permanentLaw (pathMatrix A u C s))) / C| ≤
        D * (2 + 2 * (K * exp (2 * D / C)) ^ 2) / C := by
    intro s hs0 hs1
    have hR := isRatioBounded_pathMatrix hA hC hD0 hD hs0 hs1
    have hρ0 : ∀ l, 0 ≤ rowMarginal (permanentLaw (pathMatrix A u C s)) i l := fun l => by
      rw [hmarg]
      exact (div_pos (hgpos l s) (hGpos s)).le
    have hρ1 : ∑ l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l = 1 := by
      rw [sum_rowMarginal]
      exact (isLaw_permanentLaw_of_ne (hBnn s) (hGpos s).ne').2
    have hEl : ∀ l, |marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s)) -
        marginalMean u (permanentLaw (pathMatrix (restrictRow A i l) u C s))| ≤
          D * (2 + 2 * (K * exp (2 * D / C)) ^ 2) := by
      intro l
      by_cases hjl : j = l
      · rw [hjl, sub_self, abs_zero]
        exact mul_nonneg hD0 (by positivity)
      · refine (abs_marginalMean_sub_le hD).trans (mul_le_mul_of_nonneg_left ?_ hD0)
        have h := sum_abs_rowMarginal_restrictRow_sub_le hR i hjl
        simpa only [restrictRow_pathMatrix] using h
    rw [hmix, abs_div, abs_of_pos hC]
    refine div_le_div_of_nonneg_right ?_ hC.le
    rw [← one_mul (marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s))),
      ← hρ1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
          marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s)) -
          rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
          marginalMean u (permanentLaw (pathMatrix (restrictRow A i l) u C s))|
        ≤ ∑ l, rowMarginal (permanentLaw (pathMatrix A u C s)) i l *
            (D * (2 + 2 * (K * exp (2 * D / C)) ^ 2)) :=
          Finset.sum_le_sum fun l _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hρ0 l)]
            exact mul_le_mul_of_nonneg_left (hEl l) (hρ0 l)
      _ = D * (2 + 2 * (K * exp (2 * D / C)) ^ 2) := by rw [← Finset.sum_mul, hρ1, one_mul]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
    (fun s => log (pathMass (restrictRow A i j) u C s) - log (pathMass A u C s))
    (fun s => (marginalMean u (permanentLaw (pathMatrix (restrictRow A i j) u C s)) -
        marginalMean u (permanentLaw (pathMatrix A u C s))) / C)
    (zero_lt_one' ℝ) (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => hderiv s)
  have h1 := hmarg 1 j
  have h0 := hmarg 0 j
  rw [pathMatrix_zero] at h0
  rw [h1, h0, log_div (hgpos j 1).ne' (hGpos 1).ne', log_div (hgpos j 0).ne' (hGpos 0).ne']
  have := hbound ξ hξ.1.le hξ.2.le
  rw [hξeq, sub_zero, div_one] at this
  exact this

end

end B0167
