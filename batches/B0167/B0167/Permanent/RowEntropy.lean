module

public import B0167.Permanent.Extremal
public import B0167.Permanent.MarginalBound

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

theorem extremalTerm_eq_div {A X : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hpos : ∀ a b, 0 < X a b)
    (σ : Equiv.Perm (Fin n)) :
    extremalTerm A X C σ =
      permWeight (pathMatrix A (fun a b => log (X a b)) C 1) σ / ∑ τ, permWeight A τ := by
  unfold extremalTerm permanentLaw
  rw [permWeight_pathMatrix, one_mul, linearStatistic, Finset.sum_div, Real.exp_sum]
  have h : ∏ i, X i (σ i) ^ (1 / C) = ∏ i, exp (log (X i (σ i)) / C) :=
    Finset.prod_congr rfl fun i _ => by
      rw [rpow_def_of_pos (hpos i (σ i)), mul_one_div]
  rw [h]
  unfold permWeight
  ring

theorem rowMarginal_extremalTerm_div {A X : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hA : ∀ i j, 0 < A i j) (hpos : ∀ a b, 0 < X a b) (i b : Fin n) :
    rowMarginal (extremalTerm A X C) i b / extremalValue A X C =
      rowMarginal (permanentLaw (pathMatrix A (fun a b => log (X a b)) C 1)) i b := by
  have hZ : (∑ τ, permWeight A τ) ≠ 0 :=
    (Finset.sum_pos (fun τ _ => prod_pos_of_pos hA τ) ⟨1, mem_univ _⟩).ne'
  have h1 : rowMarginal (extremalTerm A X C) i b =
      (∑ σ, if σ i = b then permWeight (pathMatrix A (fun a b => log (X a b)) C 1) σ else 0) /
        ∑ τ, permWeight A τ := by
    unfold rowMarginal
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · exact extremalTerm_eq_div hpos σ
    · rw [zero_div]
  have h2 : extremalValue A X C =
      (∑ σ, permWeight (pathMatrix A (fun a b => log (X a b)) C 1) σ) / ∑ τ, permWeight A τ := by
    rw [extremalValue_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => extremalTerm_eq_div hpos σ
  rw [h1, h2, rowMarginal_permanentLaw, div_div_eq_mul_div, div_mul_cancel₀ _ hZ]

theorem eq_mul_of_ratio_eq {N m X : Fin n → ℝ} {F : ℝ} (hm : ∀ b, 0 < m b) (hX : ∀ b, 0 < X b)
    (hratio : ∀ j l, N j * (1 / m j / X j) = N l * (1 / m l / X l)) (hN : ∑ b, N b = F)
    (hmX : ∑ b, m b * X b = 1) (b : Fin n) : N b = F * (m b * X b) := by
  have hq : ∀ c, N c = N b * (1 / m b / X b) * (m c * X c) := by
    intro c
    rw [← hratio c b]
    field_simp [(hm c).ne', (hX c).ne']
  have hqF : N b * (1 / m b / X b) = F := by
    have : ∑ c, N c = N b * (1 / m b / X b) * ∑ c, m c * X c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => hq c
    rw [hmX, mul_one, hN] at this
    exact this.symm
  rw [hq b, hqF]

theorem mul_eq_rowMarginal_pathMatrix_of_isMax {A X : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hA : ∀ i j, 0 < A i j) (hC : 4 < C) (hX : IsRowFeasible A X)
    (hmax : ∀ Y : Fin n → Fin n → ℝ, IsRowFeasible A Y →
      extremalValue A Y C ≤ extremalValue A X C) (i b : Fin n) :
    rowMarginal (permanentLaw A) i b * X i b =
      rowMarginal (permanentLaw (pathMatrix A (fun a b => log (X a b)) C 1)) i b := by
  have hCpos : 0 < C := by linarith
  have hpos := pos_of_isMax hA hC hX hmax
  have hmpos : ∀ j, 0 < rowMarginal (permanentLaw A) i j := rowMarginal_permanentLaw_pos hA i
  have hF1 : 1 ≤ extremalValue A X C := by
    have := hmax _ (isRowFeasible_one hA)
    rwa [extremalValue_one hA] at this
  have hratio : ∀ j l, rowMarginal (extremalTerm A X C) i j *
      (1 / rowMarginal (permanentLaw A) i j / X i j) =
        rowMarginal (extremalTerm A X C) i l * (1 / rowMarginal (permanentLaw A) i l / X i l) := by
    intro j l
    by_cases hjl : j = l
    · rw [hjl]
    set v : Fin n → ℝ := fun b => (if b = j then 1 / rowMarginal (permanentLaw A) i j else 0) -
      (if b = l then 1 / rowMarginal (permanentLaw A) i l else 0) with hv
    have hsum : ∑ b, rowMarginal (permanentLaw A) i b * v b = 0 := by
      simp only [hv, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        mem_univ, ite_true]
      rw [mul_one_div_cancel (hmpos j).ne', mul_one_div_cancel (hmpos l).ne', sub_self]
    have h := sum_rowMarginal_extremalTerm_div_eq_zero hA hCpos hX hpos hmax i v hsum
    have e : ∀ c : Fin n, ∀ w : ℝ, ∑ b, rowMarginal (extremalTerm A X C) i b *
        ((if b = c then w else 0) / X i b) =
          rowMarginal (extremalTerm A X C) i c * (w / X i c) := by
      intro c w
      rw [Finset.sum_eq_single_of_mem c (mem_univ c) fun b _ hb => by
        rw [ite_eq_right hb, zero_div, mul_zero], ite_eq_left rfl]
    simp only [hv, sub_div, mul_sub, Finset.sum_sub_distrib] at h
    rw [e j, e l] at h
    linarith
  have hsumN : ∑ c, rowMarginal (extremalTerm A X C) i c = extremalValue A X C := by
    rw [sum_rowMarginal]
    rfl
  have hNb := eq_mul_of_ratio_eq (N := fun c => rowMarginal (extremalTerm A X C) i c)
    (m := fun c => rowMarginal (permanentLaw A) i c) (X := fun c => X i c) hmpos
    (fun c => hpos i c) hratio hsumN (hX.2 i) b
  have hdiv := rowMarginal_extremalTerm_div (C := C) hA hpos i b
  beta_reduce at hNb
  rw [hNb, mul_div_cancel_left₀ _ (by linarith : extremalValue A X C ≠ 0)] at hdiv
  exact hdiv

theorem extremalValue_le_one {A : Matrix (Fin n) (Fin n) ℝ} {K C : ℝ} (hA : IsRatioBounded A K)
    (hC : 4 < C) (hΛ : 2 * (1 + (K * exp (8 * log K / (C - 4))) ^ 2) < C)
    (Y : Fin n → Fin n → ℝ) (hY : IsRowFeasible A Y) : extremalValue A Y C ≤ 1 := by
  have hCpos : 0 < C := by linarith
  have hApos := hA.1
  obtain ⟨X, hX, hmax⟩ := exists_isMax_extremalValue hApos hCpos
  have hpos := pos_of_isMax hApos hC hX hmax
  obtain ⟨u, hu⟩ : ∃ u : Fin n → Fin n → ℝ, u = fun a b => log (X a b) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin n → Fin n → ℝ, m = rowMarginal (permanentLaw A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n → Fin n → ℝ,
    ρ = rowMarginal (permanentLaw (pathMatrix A u C 1)) := ⟨_, rfl⟩
  have hmpos : ∀ i j, 0 < m i j := by
    rw [hm]
    exact rowMarginal_permanentLaw_pos hApos
  have hmX : ∀ i, ∑ j, m i j * X i j = 1 := by
    rw [hm]
    exact hX.2
  have hm1 : ∀ i, ∑ j, m i j = 1 := by
    intro i
    rw [hm, sum_rowMarginal]
    exact (isLaw_permanentLaw hApos).2
  have hstat : ∀ i b, m i b * X i b = ρ i b := by
    intro i b
    rw [hm, hρ, hu]
    exact mul_eq_rowMarginal_pathMatrix_of_isMax hApos hC hX hmax i b
  have hρpos : ∀ i b, 0 < ρ i b := fun i b => by
    rw [← hstat]
    exact mul_pos (hmpos i b) (hpos i b)
  have hulog : ∀ i b, u i b = log (ρ i b) - log (m i b) := by
    intro i b
    rw [← hstat, log_mul (hmpos i b).ne' (hpos i b).ne']
    simp only [hu]
    ring
  have hone : ∀ i b, X i b = 1 := by
    intro i₀ b₀
    have hne : Nonempty (Fin n × Fin n) := ⟨(i₀, b₀)⟩
    obtain ⟨p, hp⟩ := Finite.exists_max fun q : Fin n × Fin n => |u q.1 q.2|
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = |u p.1 p.2| := ⟨_, rfl⟩
    have hD : ∀ i j, |u i j| ≤ D := fun i j => by rw [hDdef]; exact hp (i, j)
    have hD0 : 0 ≤ D := by rw [hDdef]; exact abs_nonneg _
    have hK1 : 1 ≤ K := hA.one_le i₀
    have hK0 : 0 < K := by linarith
    have hR1 := isRatioBounded_pathMatrix hA hCpos hD0 hD zero_le_one le_rfl
    have hL1 : 0 < K * exp (2 * D / C) := mul_pos hK0 (exp_pos _)
    have hcol : ∀ {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}, IsRatioBounded W L → ∀ i b l,
        rowMarginal (permanentLaw W) i b ≤ L ^ 2 * rowMarginal (permanentLaw W) i l := by
      intro W L hW i b l
      have h := rowMarginal_block_le_column hW (R := univ) (mem_univ l) (mem_univ b) i
      rwa [blockMatrix_univ] at h
    have hdiff : ∀ i b l, u i b - u i l ≤ 4 * log K + 4 * D / C := by
      intro i b l
      rw [hulog, hulog]
      have h1 : log (ρ i b) ≤ 2 * log (K * exp (2 * D / C)) + log (ρ i l) := by
        have h := hcol hR1 i b l
        rw [← hρ] at h
        have := log_le_log (hρpos i b) h
        rw [log_mul (pow_pos hL1 2).ne' (hρpos i l).ne', log_pow] at this
        push_cast at this
        linarith
      have h2 : log (m i l) ≤ 2 * log K + log (m i b) := by
        have h := hcol hA i l b
        rw [← hm] at h
        have := log_le_log (hmpos i l) h
        rw [log_mul (pow_pos hK0 2).ne' (hmpos i b).ne', log_pow] at this
        push_cast at this
        linarith
      rw [log_mul hK0.ne' (exp_pos _).ne', log_exp] at h1
      have e : 2 * (2 * D / C) = 4 * D / C := by ring
      linarith
    have hbelow : ∀ i, ∃ l, u i l ≤ 0 := by
      intro i
      obtain ⟨l, -, hl⟩ := Finset.exists_le_of_sum_le (s := univ) ⟨i, mem_univ _⟩
        (f := fun l => m i l * X i l) (g := fun l => m i l)
        (by show ∑ l, m i l * X i l ≤ ∑ l, m i l; rw [hmX i, hm1 i])
      refine ⟨l, ?_⟩
      have : X i l ≤ 1 := (mul_le_iff_le_one_right (hmpos i l)).1 hl
      rw [hu]
      exact log_nonpos (hpos i l).le this
    have habove : ∀ i, ∃ l, 0 ≤ u i l := by
      intro i
      obtain ⟨l, -, hl⟩ := Finset.exists_le_of_sum_le (s := univ) ⟨i, mem_univ _⟩
        (f := fun l => m i l) (g := fun l => m i l * X i l)
        (by show ∑ l, m i l ≤ ∑ l, m i l * X i l; rw [hmX i, hm1 i])
      refine ⟨l, ?_⟩
      have : 1 ≤ X i l := (le_mul_iff_one_le_right (hmpos i l)).1 hl
      rw [hu]
      exact log_nonneg this
    have habs : ∀ i b, |u i b| ≤ 4 * log K + 4 * D / C := by
      intro i b
      obtain ⟨l, hl⟩ := hbelow i
      obtain ⟨l', hl'⟩ := habove i
      rw [abs_le]
      have h1 := hdiff i b l
      have h2 := hdiff i l' b
      constructor <;> linarith
    have hDle : 2 * D / C ≤ 8 * log K / (C - 4) := by
      have h := habs p.1 p.2
      rw [← hDdef] at h
      have hC4 : 0 < C - 4 := by linarith
      rw [div_le_div_iff₀ hCpos hC4]
      have : D * C ≤ 4 * log K * C + 4 * D := by
        have := mul_le_mul_of_nonneg_right h hCpos.le
        rwa [add_mul, div_mul_cancel₀ _ hCpos.ne'] at this
      linarith
    have hLΛ : K * exp (2 * D / C) ≤ K * exp (8 * log K / (C - 4)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 hDle) hK0.le
    have hpath : ∀ i b, |u i b| ≤ D * (2 + 2 * (K * exp (8 * log K / (C - 4))) ^ 2) / C := by
      intro i b
      have h := abs_log_rowMarginal_pathMatrix_sub_le hA hCpos hD0 hD i b
      rw [← hρ, ← hm, ← hulog] at h
      refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hD0) hCpos.le)
      have : (K * exp (2 * D / C)) ^ 2 ≤ (K * exp (8 * log K / (C - 4))) ^ 2 :=
        pow_le_pow_left₀ hL1.le hLΛ 2
      linarith
    have hDz : D = 0 := by
      have h := hpath p.1 p.2
      rw [← hDdef] at h
      have hθ : (2 + 2 * (K * exp (8 * log K / (C - 4))) ^ 2) / C < 1 := by
        rw [div_lt_one hCpos]
        linarith
      have : D ≤ D * ((2 + 2 * (K * exp (8 * log K / (C - 4))) ^ 2) / C) := by
        rwa [mul_div_assoc] at h
      have hD1 : D ≤ 0 := by
        by_contra hneg
        push Not at hneg
        have := mul_lt_mul_of_pos_left hθ hneg
        linarith
      linarith
    have hu0 : u i₀ b₀ = 0 := by
      have h := hD i₀ b₀
      rw [hDz] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    have : X i₀ b₀ = exp (u i₀ b₀) := by simp only [hu]; rw [exp_log (hpos i₀ b₀)]
    rw [this, hu0, exp_zero]
  have hX1 : X = fun _ _ => 1 := funext fun a => funext fun b => hone a b
  calc extremalValue A Y C ≤ extremalValue A X C := hmax Y hY
    _ = 1 := by rw [hX1]; exact extremalValue_one hApos C

theorem row_entropy_constant {K : ℝ} (hK : 1 ≤ K) :
    4 < 2 * K ^ 2 + 16 * log K + 4 ∧
      2 * (1 + (K * exp (8 * log K / (2 * K ^ 2 + 16 * log K + 4 - 4))) ^ 2) <
        2 * K ^ 2 + 16 * log K + 4 := by
  have hκ : 0 ≤ log K := log_nonneg hK
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hD : 0 < 2 * K ^ 2 + 16 * log K := by linarith
  have hsub : 2 * K ^ 2 + 16 * log K + 4 - 4 = 2 * K ^ 2 + 16 * log K := by ring
  refine ⟨by linarith, ?_⟩
  rw [hsub]
  obtain ⟨x, hx⟩ : ∃ x, x = 16 * log K / (2 * K ^ 2 + 16 * log K) := ⟨_, rfl⟩
  have h2 : ((2 : ℕ) : ℝ) * (8 * log K / (2 * K ^ 2 + 16 * log K)) = x := by
    rw [hx]
    push_cast
    ring
  have e : (K * exp (8 * log K / (2 * K ^ 2 + 16 * log K))) ^ 2 = K ^ 2 * exp x := by
    rw [mul_pow, ← exp_nat_mul, h2]
  have hx1 : 1 - x = 2 * K ^ 2 / (2 * K ^ 2 + 16 * log K) := by
    rw [hx, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
    ring
  have hkey : exp x * (1 - x) ≤ 1 := by
    have h1 := add_one_le_exp (-x)
    have h3 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos x]
  rw [hx1, mul_div_assoc', div_le_one hD] at hkey
  rw [e]
  nlinarith

theorem entropyConstant_le_min {K : ℝ} (hK : 1 ≤ K) :
    2 * K ^ 2 + 16 * log K + 4 ≤ min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) := by
  have hlog : log K ≤ K - 1 := log_le_sub_one_of_pos (by linarith)
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ K = 1 + t := ⟨K - 1, by linarith, by ring⟩
  refine le_min ?_ ?_
  · nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5,
      pow_nonneg ht 6]
  · nlinarith [sq_nonneg (t - 3 / 5), pow_nonneg ht 3, pow_nonneg ht 4]

theorem row_entropy_permanent : RowEntropyPermanent := by
  intro K hK n A hA ν hν
  have hApos : ∀ i j, 0 < A i j := fun i j => lt_of_lt_of_le one_pos (hA i j).1
  have hK0 : 0 ≤ K := by linarith
  have hAK : IsRatioBounded A K := ⟨hApos, fun i j k l =>
    (hA i j).2.trans (le_mul_of_one_le_right hK0 (hA k l).1)⟩
  obtain ⟨hC4, hΛ⟩ := row_entropy_constant hK
  exact sum_rowMarginal_relEntropy_le hApos (by linarith)
    (fun X hX => extremalValue_le_one hAK hC4 hΛ X hX) hν

end

end B0167
