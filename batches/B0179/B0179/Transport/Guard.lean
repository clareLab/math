module

public import B0179.Transport.Bound

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n : ℕ} (r : SylvesterRank R) (V : PPFormula R (Fin n))

theorem imageDim_le_ker_add (A B : RM R n n) :
    imageDim r V B ≤ (ker A).dim r + imageDim r V (A * B) := by
  rw [imageDim, dim_eq_kernel_add_map r A]
  apply add_le_add
  · refine dim_le_of_implies r fun M _ _ z hz => ?_
    exact (mem_ker_sol _ _).mpr ((mem_kernel_sol _ _ _).mp hz).2
  · refine dim_le_of_implies r fun M _ _ z hz => ?_
    rw [mem_map_sol] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    rw [mem_map_sol] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, mul_smulVec _ _ _⟩

variable (U Y B : RM R n n) (a : ℕ)
  (hV : V.Implies (ker (Y - U ^ a))) {δ : ℝ}
  (hu : r.rank (U * B - B * U) ≤ δ) (hy : r.rank (Y * B - B * Y) ≤ δ)

include hV hu hy

theorem imageDim_projection_le :
    imageDim r V ((Y - U ^ a) * B) ≤ (a + 1 : ℝ) * δ := by
  let C := U ^ a * B - B * U ^ a
  have he : imageDim r V ((Y - U ^ a) * B) ≤ r.rank (Y * B - B * Y + -C) := by
    refine imageDim_le_of_eq r V fun M _ _ x hx => ?_
    have h := hV M hx
    rw [mem_ker_sol, sub_smulVec, sub_eq_zero] at h
    unfold C
    simp only [mul_smulVec, sub_smulVec, add_smulVec, neg_smulVec, h]
    abel
  refine he.trans ((r.rank_add_le _ _).trans ?_)
  rw [r.rank_neg, add_mul, one_mul, add_comm _ δ]
  exact add_le_add hy ((SylvesterRank.rank_pow_commutator r U B a).trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a)))

theorem imageDim_equality_guard (s : ℕ) (hs : r.rank ((Y - U ^ s) * B) ≤ δ) :
    imageDim r V B ≤ (ker (U ^ a - U ^ s)).dim r + (a + 2 : ℝ) * δ := by
  refine (imageDim_le_ker_add r V (U ^ a - U ^ s) B).trans (add_le_add le_rfl ?_)
  rw [show (U ^ a - U ^ s) * B = (Y - U ^ s) * B + -((Y - U ^ a) * B) by noncomm_ring]
  have hn : imageDim r V (-((Y - U ^ a) * B)) = imageDim r V ((Y - U ^ a) * B) := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_map_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, V.neg_mem_sol hx, by rw [smulVec_neg, neg_smulVec]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, V.neg_mem_sol hx, by rw [smulVec_neg, neg_smulVec, neg_neg]⟩
  refine (imageDim_add _ _ _ _).trans ?_
  rw [hn]
  linarith [(imageDim_le_rank r V _).trans hs, imageDim_projection_le r V U Y B a hV hu hy]

theorem imageDim_inequality_guard (L : RM R n n) (hs : r.rank (B - L * (Y - U ^ a) * B) ≤ δ) :
    imageDim r V B ≤ (a + 2 : ℝ) * δ := by
  have he := imageDim_add r V (B - L * (Y - U ^ a) * B) (L * (Y - U ^ a) * B)
  rw [sub_add_cancel] at he
  have hi := (imageDim_le_rank r V _).trans hs
  have hj := (imageDim_mul r V L _).trans (imageDim_projection_le r V U Y B a hV hu hy)
  rw [← Matrix.mul_assoc] at hj
  linarith

end PPFormula

end B0179
