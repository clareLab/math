module

public import B0208.UnitaryOverlap.Walsh
public import B0208.UnitaryOverlap.Invariant

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077

theorem sum_norm_sq_col_of_mem_unitaryGroup {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ unitaryGroup (Fin 2) ℂ) (b : Fin 2) : ∑ c, ‖G c b‖ ^ 2 = 1 :=
  sum_norm_sq_of_conjTranspose_mul_eq_one
    (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hG) b

theorem sum_norm_sq_row_of_mem_unitaryGroup {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ unitaryGroup (Fin 2) ℂ) (a : Fin 2) : ∑ c, ‖G a c‖ ^ 2 = 1 := by
  have h : (Gᴴ)ᴴ * Gᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hG
  have h2 := sum_norm_sq_of_conjTranspose_mul_eq_one h a
  simpa only [conjTranspose_apply, norm_star] using h2

theorem prod_le_one_of_nonneg_of_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := Finset.prod_le_prod₀ h0 h1
    _ = 1 := Finset.prod_const_one

noncomputable def entryParameter (G : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖G 0 0‖ ^ 2 - ‖G 0 1‖ ^ 2

theorem norm_sq_apply_eq {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G ∈ unitaryGroup (Fin 2) ℂ)
    (a b : Fin 2) : ‖G a b‖ ^ 2 =
      (1 + entryParameter G * (rademacherValue a * rademacherValue b)) / 2 := by
  have r0 := sum_norm_sq_row_of_mem_unitaryGroup hG 0
  have r1 := sum_norm_sq_row_of_mem_unitaryGroup hG 1
  have c0 := sum_norm_sq_col_of_mem_unitaryGroup hG 0
  rw [Fin.sum_univ_two] at r0 r1 c0
  fin_cases a <;> fin_cases b <;> simp [entryParameter, rademacherValue] <;> linarith

theorem abs_entryParameter_le {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G ∈ unitaryGroup (Fin 2) ℂ) :
    |entryParameter G| ≤ 1 := by
  have r0 := sum_norm_sq_row_of_mem_unitaryGroup hG 0
  rw [Fin.sum_univ_two] at r0
  have h0 := sq_nonneg ‖G 0 0‖
  have h1 := sq_nonneg ‖G 0 1‖
  rw [abs_le, entryParameter]
  constructor <;> linarith

variable {n : ℕ}

noncomputable def movedProduct (π : Perm (Fin n)) (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin n → Fin 2) : ℂ :=
  ∏ q ∈ movedSet π, G q (y q) (y (π q))

theorem walshCharacter_map (π : Perm (Fin n)) (F : Finset (Fin n)) (y : Fin n → Fin 2) :
    walshCharacter (F.map π.toEmbedding) y = ∏ q ∈ F, rademacherValue (y (π q)) := by
  rw [walshCharacter, Finset.prod_map]
  rfl

theorem sum_norm_sq_movedProduct_le (π : Perm (Fin n)) {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ q, G q ∈ unitaryGroup (Fin 2) ℂ) :
    ∑ y, ‖movedProduct π G y‖ ^ 2 ≤ (1 / 2) ^ (movedSet π).card *
      (((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card * 2 ^ n) := by
  set M := movedSet π
  have hy : ∀ y : Fin n → Fin 2, ‖movedProduct π G y‖ ^ 2 = (1 / 2) ^ M.card *
      ∑ F ∈ M.powerset, (∏ q ∈ F, entryParameter (G q)) *
        (walshCharacter F y * walshCharacter (F.map π.toEmbedding) y) := by
    intro y
    rw [movedProduct, norm_prod, ← Finset.prod_pow]
    simp only [norm_sq_apply_eq (hG _)]
    have e : ∀ q ∈ M, (1 + entryParameter (G q) *
        (rademacherValue (y q) * rademacherValue (y (π q)))) / 2 =
        1 / 2 * (entryParameter (G q) *
          (rademacherValue (y q) * rademacherValue (y (π q))) + 1) :=
      fun q _ => by ring
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add]
    congr 1
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.prod_const_one, mul_one, walshCharacter_map, walshCharacter,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [hy]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_walshCharacter_mul, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun F _ => ?_
  have hprod : ∏ q ∈ F, entryParameter (G q) ≤ 1 := by
    calc ∏ q ∈ F, entryParameter (G q) ≤ |∏ q ∈ F, entryParameter (G q)| := le_abs_self _
      _ = ∏ q ∈ F, |entryParameter (G q)| := Finset.abs_prod _ _
      _ ≤ 1 := prod_le_one_of_nonneg_of_le (fun q _ => abs_nonneg _)
          fun q _ => abs_entryParameter_le (hG q)
  by_cases hF : F.map π.toEmbedding = F
  · rw [ite_eq_left hF.symm, ite_eq_left hF]
    push_cast
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
  · rw [ite_eq_right (Ne.symm hF), ite_eq_right hF]
    simp

end B0208
