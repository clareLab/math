module

public import B0077.Spectral.Hellinger
public import B0077.States.Complement
public import B0122.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

namespace B0122

open B0077
open Matrix
open scoped ComplexOrder

section Scalar

theorem negMulLog_add_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Real.negMulLog (x + t) ≤ Real.negMulLog x + Real.negMulLog t := by
  have h1 : x * Real.log x ≤ x * Real.log (x + t) := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hx
  have h2 : t * Real.log t ≤ t * Real.log (x + t) := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ht
  have e1 : Real.negMulLog (x + t) = -(x * Real.log (x + t)) - t * Real.log (x + t) := by
    rw [Real.negMulLog]
    ring
  have e2 : Real.negMulLog x = -(x * Real.log x) := by
    rw [Real.negMulLog]
    ring
  have e3 : Real.negMulLog t = -(t * Real.log t) := by
    rw [Real.negMulLog]
    ring
  rw [e1, e2, e3]
  linarith

theorem negMulLog_sub_negMulLog_add_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h1 : x + t ≤ 1) :
    Real.negMulLog x - Real.negMulLog (x + t) ≤ t := by
  rcases hx.eq_or_lt with h | h
  · subst h
    have hl : Real.log t ≤ 0 := Real.log_nonpos ht (by linarith)
    have h4 : t * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hl
    have e : Real.negMulLog 0 - Real.negMulLog (0 + t) = t * Real.log t := by
      rw [zero_add, Real.negMulLog_zero, Real.negMulLog]
      ring
    linarith
  · have hx0 : x ≠ 0 := h.ne'
    have hxt : 0 < x + t := by linarith
    have hl : Real.log (x + t) ≤ 0 := Real.log_nonpos hxt.le h1
    have key := Real.log_le_sub_one_of_pos (div_pos hxt h)
    have e2 : (x + t) / x - 1 = t / x := by
      rw [add_div, div_self hx0]
      ring
    have h2 : Real.log (x + t) - Real.log x ≤ t / x := by
      rw [← Real.log_div hxt.ne' hx0]
      linarith
    have h3 : x * (Real.log (x + t) - Real.log x) ≤ t := by
      calc x * (Real.log (x + t) - Real.log x) ≤ x * (t / x) :=
            mul_le_mul_of_nonneg_left h2 hx
        _ = t := by field_simp
    have h4 : t * Real.log (x + t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hl
    have e : Real.negMulLog x - Real.negMulLog (x + t) =
        x * (Real.log (x + t) - Real.log x) + t * Real.log (x + t) := by
      rw [Real.negMulLog, Real.negMulLog]
      ring
    linarith

theorem abs_negMulLog_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    |Real.negMulLog x - Real.negMulLog y| ≤ Real.negMulLog |x - y| + |x - y| := by
  rcases le_total x y with h | h
  · have ht : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hy' : y = x + (y - x) := by ring
    have hn : 0 ≤ Real.negMulLog (y - x) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have a1 := negMulLog_add_le hx (by linarith : 0 ≤ y - x)
    have a2 := negMulLog_sub_negMulLog_add_le hx (by linarith : 0 ≤ y - x) (by linarith)
    rw [← hy'] at a1 a2
    rw [ht, abs_le]
    constructor <;> linarith
  · have ht : |x - y| = x - y := abs_of_nonneg (by linarith)
    have hx' : x = y + (x - y) := by ring
    have hn : 0 ≤ Real.negMulLog (x - y) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have a1 := negMulLog_add_le hy (by linarith : 0 ≤ x - y)
    have a2 := negMulLog_sub_negMulLog_add_le hy (by linarith : 0 ≤ x - y) (by linarith)
    rw [← hx'] at a1 a2
    rw [ht, abs_le]
    constructor <;> linarith

theorem negMulLog_le_negMulLog {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.exp (-1)) :
    Real.negMulLog x ≤ Real.negMulLog y := by
  have h := Real.mul_log_strictAntiOn.antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  rw [Real.negMulLog, Real.negMulLog, neg_mul, neg_mul]
  exact neg_le_neg h

theorem negMulLog_mul_of_pos {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p) :
    Real.negMulLog (T * p) = p * Real.negMulLog T + T * Real.negMulLog p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, mul_zero, Real.negMulLog_zero, zero_mul, mul_zero, add_zero]
  · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_mul hT.ne' h.ne']
    ring

theorem sum_negMulLog_le {κ : Type*} [Fintype κ] (t : κ → ℝ) (ht : ∀ k, 0 ≤ t k) {s : ℝ}
    (hts : ∑ k, t k ≤ s) (hs : s ≤ Real.exp (-1)) :
    ∑ k, Real.negMulLog (t k) ≤ s * Real.log (Fintype.card κ) + Real.negMulLog s := by
  have hT0 : 0 ≤ ∑ k, t k := Finset.sum_nonneg fun k _ => ht k
  have hs0 : 0 ≤ s := hT0.trans hts
  have hlog : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hns : 0 ≤ Real.negMulLog s := Real.negMulLog_nonneg hs0 (hs.trans he1)
  rcases hT0.eq_or_lt with h | h
  · have hz : ∀ k, t k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ht k).mp h.symm k (Finset.mem_univ k)
    simp only [hz, Real.negMulLog_zero, Finset.sum_const_zero]
    positivity
  · set T := ∑ k, t k with hTdef
    have hp : ∀ k, 0 ≤ t k / T := fun k => div_nonneg (ht k) h.le
    have hp1 : ∑ k, t k / T = 1 := by
      rw [← Finset.sum_div, div_self h.ne']
    have hH := sum_negMulLog_le_log_card (fun k => t k / T) hp hp1
      (N := Fintype.card κ) (Finset.card_le_univ _)
    have hsplit : ∑ k, Real.negMulLog (t k) =
        Real.negMulLog T + T * ∑ k, Real.negMulLog (t k / T) := by
      have e : ∀ k, t k = T * (t k / T) := fun k => by field_simp
      calc ∑ k, Real.negMulLog (t k) = ∑ k, Real.negMulLog (T * (t k / T)) :=
            Finset.sum_congr rfl fun k _ => by rw [← e k]
        _ = ∑ k, (t k / T * Real.negMulLog T + T * Real.negMulLog (t k / T)) :=
            Finset.sum_congr rfl fun k _ => negMulLog_mul_of_pos h (hp k)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.mul_sum]
    rw [hsplit]
    have hmono := negMulLog_le_negMulLog h.le hts hs
    have hTH : T * ∑ k, Real.negMulLog (t k / T) ≤ s * Real.log (Fintype.card κ) :=
      (mul_le_mul_of_nonneg_left hH h.le).trans (mul_le_mul_of_nonneg_right hts hlog)
    linarith

end Scalar

section Matrices

variable {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]

omit [Fintype κ] [DecidableEq κ] in
theorem re_mul_conjTranspose_apply_self (X : Matrix κ μ ℂ) (l : κ) :
    ((X * Xᴴ) l l).re = ∑ z, ‖X l z‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conjTranspose_apply, mul_comm, star_mul_self_eq, Complex.ofReal_re]

theorem frobeniusNorm_mul_of_conjTranspose_mul_eq_one {W : Matrix κ κ ℂ} (hW : Wᴴ * W = 1)
    (Z : Matrix κ μ ℂ) : frobeniusNorm (W * Z) = frobeniusNorm Z := by
  have h : frobeniusNorm (W * Z) ^ 2 = frobeniusNorm Z ^ 2 := by
    rw [frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  exact (pow_left_inj₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _) two_ne_zero).mp h

omit [DecidableEq κ] in
theorem sum_abs_sub_le_frobeniusNorm (X Y : Matrix κ μ ℂ) :
    ∑ l, |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2| ≤
      frobeniusNorm (X - Y) * Real.sqrt (2 * frobeniusNorm X ^ 2 + 2 * frobeniusNorm Y ^ 2) := by
  have h1 : ∀ l, |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2| ≤
      ∑ z, ‖(X - Y) l z‖ * (‖X l z‖ + ‖Y l z‖) := by
    intro l
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    have e : ‖X l z‖ ^ 2 - ‖Y l z‖ ^ 2 = (‖X l z‖ - ‖Y l z‖) * (‖X l z‖ + ‖Y l z‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X l z‖ + ‖Y l z‖), Matrix.sub_apply]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have h2 : (∑ l, ∑ z, ‖(X - Y) l z‖ * (‖X l z‖ + ‖Y l z‖)) ^ 2 ≤
      (∑ l, ∑ z, ‖(X - Y) l z‖ ^ 2) * ∑ l, ∑ z, (‖X l z‖ + ‖Y l z‖) ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ l, ∑ z, (‖X l z‖ + ‖Y l z‖) ^ 2 ≤
      2 * frobeniusNorm X ^ 2 + 2 * frobeniusNorm Y ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    nlinarith [sq_nonneg (‖X l z‖ - ‖Y l z‖)]
  have hnn : 0 ≤ ∑ l, ∑ z, ‖(X - Y) l z‖ * (‖X l z‖ + ‖Y l z‖) := by positivity
  have h4 : ∑ l, ∑ z, ‖(X - Y) l z‖ * (‖X l z‖ + ‖Y l z‖) ≤
      frobeniusNorm (X - Y) * Real.sqrt (2 * frobeniusNorm X ^ 2 + 2 * frobeniusNorm Y ^ 2) := by
    rw [frobeniusNorm, ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  exact (Finset.sum_le_sum fun l _ => h1 l).trans h4

theorem sum_negMulLog_eigenvalues_le {ρ σ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.IsHermitian) :
    ∑ j, Real.negMulLog (hρ.1.eigenvalues j) ≤
      ∑ l, Real.negMulLog (((hσ.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * ρ *
        (hσ.eigenvectorUnitary : Matrix κ κ ℂ)) l l).re := by
  have hdiag : ∀ l, (((hσ.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * ρ *
      (hσ.eigenvectorUnitary : Matrix κ κ ℂ)) l l).re =
        ∑ j, eigenOverlap hρ.1 hσ j l * hρ.1.eigenvalues j := by
    intro l
    rw [conj_apply_eq_sum hρ.1 hσ l, Complex.re_sum]
    simp only [Complex.ofReal_re]
  calc ∑ j, Real.negMulLog (hρ.1.eigenvalues j)
      = ∑ j, ∑ l, eigenOverlap hρ.1 hσ j l * Real.negMulLog (hρ.1.eigenvalues j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, sum_eigenOverlap_right, one_mul]
    _ = ∑ l, ∑ j, eigenOverlap hρ.1 hσ j l * Real.negMulLog (hρ.1.eigenvalues j) :=
        Finset.sum_comm
    _ ≤ ∑ l, Real.negMulLog (∑ j, eigenOverlap hρ.1 hσ j l * hρ.1.eigenvalues j) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := fun j => eigenOverlap hρ.1 hσ j l) (p := hρ.1.eigenvalues)
          (fun j _ => eigenOverlap_nonneg hρ.1 hσ j l) (sum_eigenOverlap_left hρ.1 hσ l)
          (fun j _ => Set.mem_Ici.mpr (hρ.eigenvalues_nonneg j))
        simpa only [smul_eq_mul] using hJ
    _ = _ := Finset.sum_congr rfl fun l _ => by rw [hdiag l]

theorem sum_negMulLog_mul_conjTranspose_sub_le (M M' : Matrix κ μ ℂ)
    (hM : frobeniusNorm M ≤ 1) (hM' : frobeniusNorm M' ≤ 1) {s : ℝ}
    (hs : 2 * frobeniusNorm (M - M') ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    ∑ j, Real.negMulLog ((posSemidef_self_mul_conjTranspose M).1.eigenvalues j) -
        ∑ l, Real.negMulLog ((posSemidef_self_mul_conjTranspose M').1.eigenvalues l) ≤
      s * Real.log (Fintype.card κ) + Real.negMulLog s + s := by
  obtain ⟨V, hV⟩ : ∃ V, V = ((posSemidef_self_mul_conjTranspose M').1.eigenvectorUnitary :
      Matrix κ κ ℂ) := ⟨_, rfl⟩
  have hVV : V * Vᴴ = 1 := by
    rw [hV]
    exact eigenvectorUnitary_mul_conjTranspose _
  have hW : Vᴴᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose, hVV]
  have hconj : ∀ N : Matrix κ μ ℂ, Vᴴ * (N * Nᴴ) * V = (Vᴴ * N) * (Vᴴ * N)ᴴ := by
    intro N
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hschur := sum_negMulLog_eigenvalues_le (posSemidef_self_mul_conjTranspose M)
    (posSemidef_self_mul_conjTranspose M').1
  rw [← hV] at hschur
  simp only [hconj, re_mul_conjTranspose_apply_self] at hschur
  have hqdiag : ∀ l, (posSemidef_self_mul_conjTranspose M').1.eigenvalues l =
      ∑ z, ‖(Vᴴ * M') l z‖ ^ 2 := by
    intro l
    have h := conj_self_apply (posSemidef_self_mul_conjTranspose M').1 l
    rw [← hV, hconj] at h
    have h' := congrArg Complex.re h
    rw [re_mul_conjTranspose_apply_self, Complex.ofReal_re] at h'
    exact h'.symm
  obtain ⟨X, hX⟩ : ∃ X, X = Vᴴ * M := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Vᴴ * M' := ⟨_, rfl⟩
  rw [← hX] at hschur
  simp only [← hY] at hqdiag
  have hXn : frobeniusNorm X = frobeniusNorm M := by
    rw [hX]
    exact frobeniusNorm_mul_of_conjTranspose_mul_eq_one hW M
  have hYn : frobeniusNorm Y = frobeniusNorm M' := by
    rw [hY]
    exact frobeniusNorm_mul_of_conjTranspose_mul_eq_one hW M'
  have hXY : frobeniusNorm (X - Y) = frobeniusNorm (M - M') := by
    rw [hX, hY, ← Matrix.mul_sub]
    exact frobeniusNorm_mul_of_conjTranspose_mul_eq_one hW _
  have hrow : ∀ (Z : Matrix κ μ ℂ) (l : κ), ∑ z, ‖Z l z‖ ^ 2 ≤ frobeniusNorm Z ^ 2 := by
    intro Z l
    rw [frobeniusNorm_sq]
    exact Finset.single_le_sum (f := fun l => ∑ z, ‖Z l z‖ ^ 2)
      (fun l _ => Finset.sum_nonneg fun z _ => sq_nonneg _) (Finset.mem_univ l)
  have hp0 : ∀ l, 0 ≤ ∑ z, ‖X l z‖ ^ 2 := fun l => Finset.sum_nonneg fun z _ => sq_nonneg _
  have hq0 : ∀ l, 0 ≤ ∑ z, ‖Y l z‖ ^ 2 := fun l => Finset.sum_nonneg fun z _ => sq_nonneg _
  have hX1 : frobeniusNorm X ^ 2 ≤ 1 := by
    rw [hXn]
    nlinarith [frobeniusNorm_nonneg M]
  have hY1 : frobeniusNorm Y ^ 2 ≤ 1 := by
    rw [hYn]
    nlinarith [frobeniusNorm_nonneg M']
  have hp1 : ∀ l, ∑ z, ‖X l z‖ ^ 2 ≤ 1 := fun l => (hrow X l).trans hX1
  have hq1 : ∀ l, ∑ z, ‖Y l z‖ ^ 2 ≤ 1 := fun l => (hrow Y l).trans hY1
  have ht : ∑ l, |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2| ≤ s := by
    have hsq : Real.sqrt (2 * frobeniusNorm X ^ 2 + 2 * frobeniusNorm Y ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    calc ∑ l, |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2| ≤ frobeniusNorm (X - Y) *
          Real.sqrt (2 * frobeniusNorm X ^ 2 + 2 * frobeniusNorm Y ^ 2) :=
          sum_abs_sub_le_frobeniusNorm X Y
      _ ≤ frobeniusNorm (X - Y) * 2 := mul_le_mul_of_nonneg_left hsq (frobeniusNorm_nonneg _)
      _ ≤ s := by rw [hXY]; linarith
  have hη := sum_negMulLog_le (fun l => |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2|)
    (fun l => abs_nonneg _) ht hs1
  have hdiff : ∑ l, Real.negMulLog (∑ z, ‖X l z‖ ^ 2) -
      ∑ l, Real.negMulLog (∑ z, ‖Y l z‖ ^ 2) ≤
      ∑ l, (Real.negMulLog |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2| +
        |∑ z, ‖X l z‖ ^ 2 - ∑ z, ‖Y l z‖ ^ 2|) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun l _ =>
      (le_abs_self _).trans (abs_negMulLog_sub_le (hp0 l) (hq0 l) (hp1 l) (hq1 l))
  rw [Finset.sum_add_distrib] at hdiff
  have hq' : ∑ l, Real.negMulLog ((posSemidef_self_mul_conjTranspose M').1.eigenvalues l) =
      ∑ l, Real.negMulLog (∑ z, ‖Y l z‖ ^ 2) :=
    Finset.sum_congr rfl fun l _ => by rw [hqdiag l]
  rw [hq']
  linarith

theorem vonNeumannEntropy_mul_conjTranspose_sub_le (M M' : Matrix κ μ ℂ)
    (hM : frobeniusNorm M ≤ 1) (hM' : frobeniusNorm M' ≤ 1) {s : ℝ}
    (hs : 2 * frobeniusNorm (M - M') ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    |vonNeumannEntropy (M * Mᴴ) - vonNeumannEntropy (M' * M'ᴴ)| ≤
      (s * Real.log (Fintype.card κ) + Real.negMulLog s + s) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropy_eq (posSemidef_self_mul_conjTranspose M).1,
    vonNeumannEntropy_eq (posSemidef_self_mul_conjTranspose M').1, ← Finset.sum_div,
    ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  rw [abs_le]
  constructor
  · have h := sum_negMulLog_mul_conjTranspose_sub_le M' M hM' hM
      (by rw [frobeniusNorm_sub_comm]; exact hs) hs1
    linarith
  · exact sum_negMulLog_mul_conjTranspose_sub_le M M' hM hM' hs hs1

end Matrices

section Reduced

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

omit [Fintype ι] in
theorem matricization_sub (ψ φ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    matricization (ψ - φ) A = matricization ψ A - matricization φ A := rfl

theorem frobeniusNorm_matricization_sq (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    frobeniusNorm (matricization ψ A) ^ 2 = ∑ c, ‖ψ c‖ ^ 2 := by
  rw [frobeniusNorm_sq, ← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem abs_vonNeumannEntropy_reducedState_sub_le (ψ φ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι)
    (hψ : ∑ c, ‖ψ c‖ ^ 2 ≤ 1) (hφ : ∑ c, ‖φ c‖ ^ 2 ≤ 1) {s : ℝ}
    (hs : 2 * Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    |vonNeumannEntropy (reducedState ψ A) - vonNeumannEntropy (reducedState φ A)| ≤
      (s * Real.log (Fintype.card (∀ i : {i // i ∈ A}, Fin (D i))) + Real.negMulLog s + s) /
        Real.log 2 := by
  have hn : ∀ χ : (∀ i, Fin (D i)) → ℂ, ∑ c, ‖χ c‖ ^ 2 ≤ 1 →
      frobeniusNorm (matricization χ A) ≤ 1 := by
    intro χ hχ
    have h := frobeniusNorm_matricization_sq χ A
    nlinarith [frobeniusNorm_nonneg (matricization χ A)]
  have hd : frobeniusNorm (matricization ψ A - matricization φ A) =
      Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) := by
    rw [← matricization_sub, ← Real.sqrt_sq (frobeniusNorm_nonneg _),
      frobeniusNorm_matricization_sq]
    rfl
  rw [reducedState_eq_mul_conjTranspose, reducedState_eq_mul_conjTranspose]
  exact vonNeumannEntropy_mul_conjTranspose_sub_le _ _ (hn ψ hψ) (hn φ hφ) (by rw [hd]; exact hs)
    hs1

end Reduced

end B0122
