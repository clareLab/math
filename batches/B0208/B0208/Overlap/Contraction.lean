module

public import B0208.UnitaryOverlap.Main

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208
open scoped ComplexOrder

theorem star_mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec (star v) Aᴴ, ← star_mulVec]

theorem re_star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem sum_norm_sq_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : (1 - Gᴴ * G).PosSemidef) (v : ι → ℂ) :
    ∑ i, ‖(G *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have h := hG.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← star_mulVec_dotProduct_mulVec] at h
  have h2 := (Complex.le_def.mp h).1
  rw [Complex.zero_re, Complex.sub_re, re_star_dotProduct_self, re_star_dotProduct_self] at h2
  linarith

theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ i, ‖(P *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h : Pᴴ * P = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hP
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, star_mulVec_dotProduct_mulVec, h,
    one_mulVec]

theorem sum_norm_sq_col_le_of_posSemidef {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : (1 - Gᴴ * G).PosSemidef) (b : Fin 2) : ∑ c, ‖G c b‖ ^ 2 ≤ 1 := by
  have h := sum_norm_sq_mulVec_le hG (Pi.single b 1)
  have e : G *ᵥ Pi.single b 1 = fun c => G c b := by
    funext c
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

theorem sum_norm_sq_row_le_of_posSemidef {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : (1 - Gᴴ * G).PosSemidef) (a : Fin 2) : ∑ c, ‖G a c‖ ^ 2 ≤ 1 := by
  set s := ∑ c, ‖G a c‖ ^ 2 with hs
  set v : Fin 2 → ℂ := fun c => star (G a c)
  have hv : (G *ᵥ v) a = (s : ℂ) := by
    simp only [mulVec, dotProduct, v, hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := sum_norm_sq_mulVec_le hG v
  have h2 : ‖(G *ᵥ v) a‖ ^ 2 ≤ ∑ i, ‖(G *ᵥ v) i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖(G *ᵥ v) i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ a)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hv, Complex.norm_real, Real.norm_of_nonneg hs0] at h2
  have h3 : ∑ i, ‖v i‖ ^ 2 = s := by simp only [v, norm_star, hs]
  rw [h3] at h1
  nlinarith

theorem sum_norm_sq_row_mul_conjTranspose_le {P G : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P ∈ unitaryGroup (Fin 2) ℂ) (hG : (1 - Gᴴ * G).PosSemidef) (a : Fin 2) :
    ∑ c, ‖(P * Gᴴ) a c‖ ^ 2 ≤ 1 := by
  have e : ∀ c, ‖(P * Gᴴ) a c‖ = ‖(G *ᵥ fun d => star (P a d)) c‖ := by
    intro c
    rw [← norm_star]
    congr 1
    simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, star_sum, star_mul,
      star_star]
  simp only [e]
  refine (sum_norm_sq_mulVec_le hG _).trans (le_of_eq ?_)
  simp only [norm_star]
  exact sum_norm_sq_row_of_mem_unitaryGroup hP a

theorem sum_norm_sq_col_mul_conjTranspose_le {P G : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P ∈ unitaryGroup (Fin 2) ℂ) (hG : (1 - Gᴴ * G).PosSemidef) (b : Fin 2) :
    ∑ c, ‖(P * Gᴴ) c b‖ ^ 2 ≤ 1 := by
  have e : ∀ c, (P * Gᴴ) c b = (P *ᵥ fun d => star (G b d)) c := by
    intro c
    simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct]
  simp only [e]
  rw [sum_norm_sq_mulVec_of_mem_unitaryGroup hP]
  simp only [norm_star]
  exact sum_norm_sq_row_le_of_posSemidef hG b

theorem norm_apply_le_one_of_sum_norm_sq_row_le {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ a, ∑ c, ‖H a c‖ ^ 2 ≤ 1) (a b : Fin 2) : ‖H a b‖ ≤ 1 := by
  have h := hrow a
  have h1 : ‖H a b‖ ^ 2 ≤ ∑ c, ‖H a c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖H a c‖ ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ b)
  nlinarith [norm_nonneg (H a b)]

theorem exists_norm_sq_apply_le {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ a, ∑ c, ‖H a c‖ ^ 2 ≤ 1) (hcol : ∀ b, ∑ c, ‖H c b‖ ^ 2 ≤ 1) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ a b,
      ‖H a b‖ ^ 2 ≤ (1 + t * (rademacherValue a * rademacherValue b)) / 2 := by
  have r0 := hrow 0
  have r1 := hrow 1
  have c0 := hcol 0
  have c1 := hcol 1
  rw [Fin.sum_univ_two] at r0 r1 c0 c1
  have p00 := sq_nonneg ‖H 0 0‖
  have p01 := sq_nonneg ‖H 0 1‖
  have p10 := sq_nonneg ‖H 1 0‖
  have p11 := sq_nonneg ‖H 1 1‖
  set s := max (‖H 0 0‖ ^ 2) (‖H 1 1‖ ^ 2) with hs
  set t := max (‖H 0 1‖ ^ 2) (‖H 1 0‖ ^ 2) with ht
  have hs1 : ‖H 0 0‖ ^ 2 ≤ s := le_max_left _ _
  have hs2 : ‖H 1 1‖ ^ 2 ≤ s := le_max_right _ _
  have ht1 : ‖H 0 1‖ ^ 2 ≤ t := le_max_left _ _
  have ht2 : ‖H 1 0‖ ^ 2 ≤ t := le_max_right _ _
  have hst : s + t ≤ 1 := by
    rcases max_cases (‖H 0 0‖ ^ 2) (‖H 1 1‖ ^ 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases max_cases (‖H 0 1‖ ^ 2) (‖H 1 0‖ ^ 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      linarith
  refine ⟨s - t, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [rademacherValue] <;> linarith

theorem norm_sq_fixedValue_add_le_of_sum_norm_sq_row_le {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ a, ∑ c, ‖H a c‖ ^ 2 ≤ 1) :
    ‖fixedValue H 0‖ ^ 2 + ‖fixedValue H 1‖ ^ 2 ≤ 1 := by
  have h0 : fixedValue H 0 = (H 0 0 + H 1 1) / 2 := by simp [fixedValue, rademacherValue]
  have h1 : fixedValue H 1 = (H 0 0 - H 1 1) / 2 := by
    simp [fixedValue, rademacherValue, sub_eq_add_neg]
  have hp := parallelogram_law_with_norm ℂ (H 0 0) (H 1 1)
  have ha := norm_apply_le_one_of_sum_norm_sq_row_le hrow 0 0
  have hb := norm_apply_le_one_of_sum_norm_sq_row_le hrow 1 1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h0, h1, norm_div, norm_div, h2]
  nlinarith [norm_nonneg (H 0 0), norm_nonneg (H 1 1)]

theorem norm_fixedValue_le_of_sum_norm_sq_row_le {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∀ a, ∑ c, ‖H a c‖ ^ 2 ≤ 1) (s : Fin 2) : ‖fixedValue H s‖ ≤ 1 := by
  have h := norm_sq_fixedValue_add_le_of_sum_norm_sq_row_le hrow
  have h0 := sq_nonneg ‖fixedValue H 0‖
  have h1 := sq_nonneg ‖fixedValue H 1‖
  have hs : ‖fixedValue H s‖ ^ 2 ≤ 1 := by
    fin_cases s
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith
  nlinarith [norm_nonneg (fixedValue H s)]

theorem frobeniusNorm_sq_le_of_posSemidef {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : (1 - Gᴴ * G).PosSemidef) : ∑ a, ∑ b, ‖G a b‖ ^ 2 ≤ 2 := by
  rw [Finset.sum_comm, Fin.sum_univ_two]
  linarith [sum_norm_sq_col_le_of_posSemidef hG 0, sum_norm_sq_col_le_of_posSemidef hG 1]

end B0208
