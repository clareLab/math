module

public import B0177.MatrixTest.Dimension

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

namespace MatrixTest

variable {R : Type u} [Ring R] {n : ℕ}

theorem exists_central_inverse (h : IsVonNeumannRegular R) (a : R)
    (ha : ∀ x : R, a * x = x * a) :
    ∃ b : R, a * b * a = a ∧ ∀ x : R, b * x = x * b := by
  obtain ⟨b, hb⟩ := h a
  have he (x : R) : a * b * x = x * (a * b) := by
    calc
      _ = b * x * a := by rw [ha b, mul_assoc, ha x, ← mul_assoc]
      _ = b * x * (a * b * a) := by rw [hb]
      _ = a * b * x * (a * b) := by
        rw [← ha (a * b), ← mul_assoc, ← ha (b * x)]
        simp only [mul_assoc]
      _ = x * (a * b) := by
        rw [← mul_assoc, mul_assoc (a * b) x a, ← ha x, ← mul_assoc, hb, ha x, mul_assoc]
  refine ⟨b * a * b, ?_, fun x => ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hb, hb]
  · calc
      _ = b * (a * b * x) := by simp only [mul_assoc]
      _ = b * (x * (a * b)) := by rw [he x]
      _ = a * b * x * b := by rw [← mul_assoc x, ← ha x, ← mul_assoc, ← mul_assoc, ← ha b]
      _ = x * (b * a * b) := by rw [he x, ha b, mul_assoc]

def shift (X : RM R n n) (k : ℕ) := X + diagonal (fun _ => (k : R))

theorem shift_apply (X : RM R n n) (k : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (x : Fin n → M) : smulVec (shift X k) x = smulVec X x + (k : R) • x := by
  rw [shift, add_smulVec, smulVec_diagonal]

theorem intersection_implies_image (h : IsVonNeumannRegular R) (X : RM R n n) (k : ℕ) :
    (intersection (shift X k)).Implies (image X) := by
  obtain ⟨b, hb, hc⟩ := exists_central_inverse h (k : R) (Nat.cast_comm k)
  intro M _ _ z hz
  rw [intersection, image, mem_inf_sol, mem_map_sol, mem_ker_sol] at hz
  obtain ⟨⟨y, _, hy⟩, hz⟩ := hz
  rw [shift_apply] at hy hz
  rw [image, mem_map_sol]
  refine ⟨y + -(b • (z + (k : R) • y)), mem_top_sol _, ?_⟩
  have he : smulVec X z + (k : R) • smulVec X y = -((k : R) • (k : R) • y) := by
    rw [eq_neg_of_add_eq_zero_left hz, ← hy, smul_add]
    abel
  rw [smulVec_add, smulVec_neg, smulVec_smul_of_commute hc, smulVec_add,
    ← natCast_smul_smulVec, he, smul_neg, ← mul_smul, ← mul_smul,
    ← Nat.cast_comm k b, hb, neg_neg, hy]

theorem intertwine (X J : RM R n n) (k : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (x : Fin n → M) (hx : smulVec (defect X J) x = 0) :
    smulVec (shift X (k + 1)) (smulVec J x) = smulVec J (smulVec (shift X k) x) := by
  rw [defect, sub_smulVec, sub_eq_zero, mul_smulVec, add_smulVec, one_smulVec,
    mul_smulVec] at hx
  rw [shift_apply, shift_apply, smulVec_add, ← natCast_smul_smulVec, ← hx,
    Nat.cast_add_one, add_smul, one_smul]
  abel

theorem restricted_shift (X J : RM R n n) (k : ℕ) :
    (PPFormula.map J (restricted (shift X k) (defect X J))).Implies
      (intersection (shift X (k + 1))) := by
  intro M _ _ z hz
  rw [mem_map_sol] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [restricted, mem_map_sol] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [mem_inf_sol, mem_ker_sol, mul_smulVec] at hy
  rw [intersection, image, mem_inf_sol, mem_map_sol, mem_ker_sol]
  exact ⟨⟨smulVec J y, mem_top_sol _, intertwine X J k y hy.1.2⟩,
    by rw [intertwine X J k _ hy.2, hy.1.1, smulVec_zero]⟩

theorem inequality (h : IsVonNeumannRegular R) (r : SylvesterRank R) :
    r.SatisfiesMatrixTest n := by
  intro X J K
  let f (k : ℕ) := (intersection (shift X k)).dim r
  let C := 2 * r.rank X - r.rank (concatCols (J * X) (K * X)) +
    2 * r.rank (defect X J) + 2 * r.rank (defect X K)
  have step (k : ℕ) : 2 * f k ≤ f (k + 1) + C := by
    have H := dim_joint_le r X J K _ _ _
      (implies_trans (restricted_implies _ _) (intersection_implies_image h X k))
      (implies_trans (restricted_implies _ _) (intersection_implies_image h X k))
      (restricted_shift X J k) (restricted_shift X K k)
    unfold f C
    linarith [dim_restricted r (shift X k) (defect X J),
      dim_restricted r (shift X k) (defect X K)]
  have hb : BddAbove (Set.range f) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [Fintype.card_fin] using dim_le_card r (intersection (shift X k))
  have hs : sSup (Set.range f) ≤ (sSup (Set.range f) + C) / 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    linarith [step k, le_csSup hb (Set.mem_range_self (f := f) (k + 1))]
  have hf := le_csSup hb (Set.mem_range_self (f := f) 0)
  have he : f 0 = r.rank X - r.rank (X ^ 2) := by simp [f, shift, dim_intersection]
  unfold C defect at hs
  linarith

end MatrixTest

end B0177
