module

public import B0194.Rank.FellAbsorption

@[expose] public noncomputable section

namespace B0194

open Matrix

section TwistProduct

variable {G : Type*} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

def twistEntryHom (α β : Fin d) : MonoidAlgebra ℂ G →+ MonoidAlgebra ℂ G where
  toFun a := twistEntry π a α β
  map_zero' := twistEntry_zero π α β
  map_add' a b := twistEntry_add π a b α β

theorem twistEntry_sum {X : Type*} (s : Finset X) (f : X → MonoidAlgebra ℂ G) (α β : Fin d) :
    twistEntry π (∑ x ∈ s, f x) α β = ∑ x ∈ s, twistEntry π (f x) α β :=
  map_sum (twistEntryHom π α β) f s

theorem twistEntry_sub (a b : MonoidAlgebra ℂ G) (α β : Fin d) :
    twistEntry π (a - b) α β = twistEntry π a α β - twistEntry π b α β :=
  map_sub (twistEntryHom π α β) a b

theorem twistEntry_mul (a b : MonoidAlgebra ℂ G) (α β : Fin d) :
    twistEntry π (a * b) α β = ∑ γ, twistEntry π a α γ * twistEntry π b γ β := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, twistEntry_zero, Finset.sum_const_zero]
  | add a a' ha ha' =>
    rw [add_mul, twistEntry_add, ha, ha', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by rw [twistEntry_add, add_mul]
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, twistEntry_zero, Finset.sum_const_zero]
    | add b b' hb hb' =>
      rw [mul_add, twistEntry_add, hb, hb', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun γ _ => by rw [twistEntry_add, mul_add]
    | single h s =>
      simp only [MonoidAlgebra.single_mul_single, twistEntry_single]
      rw [sum_single_eq_single_sum]
      congr 1
      rw [map_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring

theorem twistEntry_one (α β : Fin d) :
    twistEntry π (1 : MonoidAlgebra ℂ G) α β = if α = β then 1 else 0 := by
  rw [MonoidAlgebra.one_def, twistEntry_single, map_one, Units.val_one, one_mul, Matrix.one_apply]
  split_ifs
  · exact MonoidAlgebra.one_def.symm
  · exact MonoidAlgebra.single_zero _

theorem twistOf_mul {ι κ μ : Type*} [Fintype κ] (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix κ μ (MonoidAlgebra ℂ G)) : twistOf π (M * N) = twistOf π M * twistOf π N := by
  ext p q
  simp only [twistOf, Matrix.mul_apply, twistEntry_sum, twistEntry_mul, Fintype.sum_prod_type]

theorem twistOf_one {ι : Type*} [DecidableEq ι] :
    twistOf π (1 : Matrix ι ι (MonoidAlgebra ℂ G)) = 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [twistOf, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, twistEntry_one]
    by_cases hab : α = β
    · rw [ite_eq_left hab, ite_eq_left ⟨rfl, hab⟩]
    · rw [ite_eq_right hab, ite_eq_right fun h => hab h.2]
  · rw [ite_eq_right hij, ite_eq_right fun h => hij h.1, twistEntry_zero]

theorem twistOf_sub {ι κ : Type*} (M N : Matrix ι κ (MonoidAlgebra ℂ G)) :
    twistOf π (M - N) = twistOf π M - twistOf π N := by
  ext p q
  simp only [twistOf, Matrix.sub_apply, twistEntry_sub]

theorem twistOf_fromBlocks {ι ι' κ κ' : Type*} (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι κ' (MonoidAlgebra ℂ G)) (C : Matrix ι' κ (MonoidAlgebra ℂ G))
    (D : Matrix ι' κ' (MonoidAlgebra ℂ G)) :
    twistOf π (fromBlocks A B C D) =
      (fromBlocks (twistOf π A) (twistOf π B) (twistOf π C) (twistOf π D)).submatrix
        (Equiv.sumProdDistrib ι ι' (Fin d)) (Equiv.sumProdDistrib κ κ' (Fin d)) := by
  ext ⟨i | i, α⟩ ⟨j | j, β⟩ <;> rfl

end TwistProduct

section Schur

variable {G : Type*} [Group G] {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem vnRank_one_eq : vnRank (1 : Matrix ν ν (MonoidAlgebra ℂ G)) = Fintype.card ν := by
  rw [← rankOf_vnRankSylvester, SylvesterRank.rankOf_one]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem vnRank_of_mul_eq_one {U V : Matrix ν ν (MonoidAlgebra ℂ G)} (hVU : V * U = 1) :
    vnRank U = Fintype.card ν := by
  have h := vnRank_mul_mul_eq U V (1 : Matrix ν ν (MonoidAlgebra ℂ G)) 1 1 hVU (Matrix.one_mul 1)
  rw [Matrix.mul_one, Matrix.mul_one] at h
  rw [h, vnRank_one_eq]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] in
theorem vnRank_fromBlocks_zero {ν' : Type*} [Fintype ν'] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (U : Matrix ν ν' (MonoidAlgebra ℂ G)) :
    vnRank (fromBlocks A 0 0 U) = vnRank A + vnRank U := by
  rw [← rankOf_vnRankSylvester, ← rankOf_vnRankSylvester, ← rankOf_vnRankSylvester,
    SylvesterRank.rankOf_fromBlocks_diagonal]

theorem vnRank_fromBlocks_schur (A0 : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι ν (MonoidAlgebra ℂ G)) (C : Matrix ν κ (MonoidAlgebra ℂ G))
    (U V : Matrix ν ν (MonoidAlgebra ℂ G)) (hUV : U * V = 1) (hVU : V * U = 1) :
    vnRank (fromBlocks A0 B C U) = vnRank (A0 - B * V * C) + Fintype.card ν := by
  have hBVU : B * (V * U) = B := by rw [hVU, Matrix.mul_one]
  have hUVC : U * (V * C) = C := by rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]
  have hL : fromBlocks (1 : Matrix ι ι (MonoidAlgebra ℂ G)) (B * V) 0 (1 : Matrix ν ν _) *
      fromBlocks 1 (-(B * V)) 0 1 = 1 := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, neg_zero, neg_add_cancel, fromBlocks_one]
  have hR : fromBlocks (1 : Matrix κ κ (MonoidAlgebra ℂ G)) 0 (-(V * C)) (1 : Matrix ν ν _) *
      fromBlocks 1 0 (V * C) 1 = 1 := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, neg_add_cancel, fromBlocks_one]
  have hprod : fromBlocks (1 : Matrix ι ι (MonoidAlgebra ℂ G)) (-(B * V)) 0 (1 : Matrix ν ν _) *
      fromBlocks A0 B C U * fromBlocks (1 : Matrix κ κ (MonoidAlgebra ℂ G)) 0 (-(V * C)) 1 =
        fromBlocks (A0 - B * V * C) 0 0 U := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hBVU, hUVC, add_neg_cancel, sub_eq_add_neg, neg_zero]
  have h := vnRank_mul_mul_eq (fromBlocks 1 (-(B * V)) 0 1) (fromBlocks 1 (B * V) 0 1)
    (fromBlocks A0 B C U) (fromBlocks 1 0 (-(V * C)) 1) (fromBlocks 1 0 (V * C) 1) hL hR
  rw [hprod, vnRank_fromBlocks_zero, vnRank_of_mul_eq_one hVU] at h
  rw [← h]

theorem vnRank_twistOf_fromBlocks_schur {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (A0 : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι ν (MonoidAlgebra ℂ G))
    (C : Matrix ν κ (MonoidAlgebra ℂ G)) (U V : Matrix ν ν (MonoidAlgebra ℂ G))
    (hUV : U * V = 1) (hVU : V * U = 1) :
    vnRank (twistOf π (fromBlocks A0 B C U)) =
      vnRank (twistOf π (A0 - B * V * C)) + d * Fintype.card ν := by
  rw [twistOf_fromBlocks, vnRank_submatrix_equiv,
    vnRank_fromBlocks_schur _ _ _ _ (twistOf π V)
      (by rw [← twistOf_mul, hUV, twistOf_one]) (by rw [← twistOf_mul, hVU, twistOf_one]),
    twistOf_sub, twistOf_mul, twistOf_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_comm (d : ℝ)]

end Schur

end B0194
