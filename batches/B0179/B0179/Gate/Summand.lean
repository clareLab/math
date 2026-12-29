module

public import B0179.Gate.Regular

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R] {ν : Type} [Fintype ν] [DecidableEq ν]

section Columns

theorem smulVec_single_one (A : Matrix ν ν R) (j : ν) :
    smulVec A (Pi.single j (1 : R)) = fun k => A k j := by
  ext k
  rw [smulVec_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem matrix_eq_of_smulVec (A B : Matrix ν ν R)
    (h : ∀ x : ν → R, smulVec A x = smulVec B x) : A = B := by
  ext k j
  have := congrFun (h (Pi.single j 1)) k
  rwa [smulVec_single_one, smulVec_single_one] at this

end Columns

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [DecidableEq ν] in
theorem smulVec_idempotent {e : Matrix ν ν R} (he : e * e = e) (z : ν → M) :
    smulVec e (smulVec e z) = smulVec e z := by
  rw [← mul_smulVec, he]

theorem mul_eq_of_range_subset {e f : Matrix ν ν R} (he : e * e = e)
    (h : ∀ x : ν → R, ∃ z, smulVec e z = smulVec f x) : e * f = f := by
  refine matrix_eq_of_smulVec _ _ fun x => ?_
  obtain ⟨z, hz⟩ := h x
  rw [mul_smulVec, ← hz, smulVec_idempotent he]

theorem rankOn_add_of_orthogonal (r : SylvesterRank R) {p q : Matrix ν ν R} (hp : p * p = p)
    (hq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0) :
    r.rankOn (p + q) = r.rankOn p + r.rankOn q := by
  have hs := dim_sup_add_dim_inf r (map p (top ν)) (map q (top ν))
  have hi : ((map p (top ν)).inf (map q (top ν))).dim r = (bot ν : PPFormula R ν).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext x
    simp only [mem_inf_sol, mem_map_sol, mem_bot_sol]
    constructor
    · rintro ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
      rw [← smulVec_idempotent hp a, ← hb, ← mul_smulVec, hpq, zero_smulVec]
    · rintro rfl
      exact ⟨⟨0, mem_top_sol _, smulVec_zero _⟩, ⟨0, mem_top_sol _, smulVec_zero _⟩⟩
  have hu : ((map p (top ν)).sup (map q (top ν))).dim r = (map (p + q) (top ν)).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext x
    simp only [mem_sup_sol, mem_map_sol]
    constructor
    · rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
      refine ⟨smulVec p a + smulVec q b, mem_top_sol _, ?_⟩
      rw [add_smulVec, smulVec_add, smulVec_add, smulVec_idempotent hp, smulVec_idempotent hq,
        ← mul_smulVec p q, ← mul_smulVec q p, hpq, hqp, zero_smulVec, zero_smulVec, add_zero,
        zero_add]
    · rintro ⟨z, -, rfl⟩
      exact ⟨_, ⟨z, mem_top_sol _, rfl⟩, _, ⟨z, mem_top_sol _, rfl⟩, (add_smulVec _ _ _).symm⟩
  rw [hi, dim_bot, add_zero, hu, dim_map_top, dim_map_top, dim_map_top] at hs
  exact hs

omit [DecidableEq ν] in
theorem complement_idempotent {e i : Matrix ν ν R} (he : e * e = e) (hi : i * i = i)
    (hei : e * i = i) : (e - i * e) * (e - i * e) = e - i * e := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, he]
  rw [← Matrix.mul_assoc e i e, hei, ← Matrix.mul_assoc i i e, hi]
  abel

omit [DecidableEq ν] in
theorem complement_mul_left {e i : Matrix ν ν R} (hi : i * i = i) (hei : e * i = i) :
    (e - i * e) * i = 0 := by
  rw [Matrix.sub_mul, hei, Matrix.mul_assoc, hei, hi, sub_self]

omit [DecidableEq ν] in
theorem complement_mul_right {e i : Matrix ν ν R} (hi : i * i = i) :
    i * (e - i * e) = 0 := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hi, sub_self]

theorem rankOn_complement (r : SylvesterRank R) {e i : Matrix ν ν R} (he : e * e = e)
    (hi : i * i = i) (hei : e * i = i) :
    r.rankOn (e - i * e) = r.rankOn e - r.rankOn i := by
  have hie : (i * e) * (i * e) = i * e := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e i e, hei, ← Matrix.mul_assoc, hi]
  have hee : e * (e - i * e) = e - i * e := by rw [Matrix.mul_sub, he, ← Matrix.mul_assoc, hei]
  have h₁ : (i * e) * (e - i * e) = 0 := by
    rw [Matrix.mul_assoc, hee, complement_mul_right hi]
  have h₂ : (e - i * e) * (i * e) = 0 := by
    rw [← Matrix.mul_assoc, complement_mul_left hi hei, Matrix.zero_mul]
  have hsum := rankOn_add_of_orthogonal r hie (complement_idempotent he hi hei) h₁ h₂
  rw [add_sub_cancel] at hsum
  have hr : r.rankOn (i * e) = r.rankOn i := by
    refine le_antisymm (r.rankOn_mul_le_left _ _) ?_
    calc r.rankOn i = r.rankOn (i * e * i) := by rw [Matrix.mul_assoc, hei, hi]
      _ ≤ r.rankOn (i * e) := r.rankOn_mul_le_left _ _
  linarith

end B0179
