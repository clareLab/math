module

public import B0145.Modulus.Torsion

@[expose] public section

namespace B0145.Modulus

open B0038

theorem pow_le_of_le {Λ x : ℕ} (h : x ≤ Λ) : x ≤ Λ ^ 1 := by rw [pow_one]; exact h

theorem one_le_pow_zero (Λ : ℕ) : 1 ≤ Λ ^ 0 := by rw [pow_zero]

theorem add_le_pow {Λ a c x y : ℕ} (hΛ : 2 ≤ Λ) (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ c) :
    x + y ≤ Λ ^ (a + c + 1) := by
  have h1 : Λ ^ a ≤ Λ ^ (a + c) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Λ ^ c ≤ Λ ^ (a + c) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * Λ ^ (a + c) ≤ Λ ^ (a + c + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hΛ
  omega

theorem mul_le_pow {Λ a c x y : ℕ} (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ c) :
    x * y ≤ Λ ^ (a + c) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem pow_le_pow' {Λ a x : ℕ} (hx : x ≤ Λ ^ a) (j : ℕ) : x ^ j ≤ Λ ^ (a * j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx j

theorem le_pow_mono {Λ a c x : ℕ} (hΛ : 1 ≤ Λ) (hx : x ≤ Λ ^ a) (h : a ≤ c) : x ≤ Λ ^ c :=
  hx.trans (Nat.pow_le_pow_right hΛ h)

section Bounds

variable {Λ D : ℕ} (hΛ : D + 8 ≤ Λ)
include hΛ

theorem base_two : 2 ≤ Λ := by omega

theorem base_le : 2 ≤ Λ ^ 1 ∧ 8 ≤ Λ ^ 1 ∧ D ≤ Λ ^ 1 ∧ D + 1 ≤ Λ ^ 1 ∧ D + 2 ≤ Λ ^ 1 := by
  rw [pow_one]
  omega

theorem sq_le_pow : 2 * D ^ 2 ≤ Λ ^ 3 :=
  mul_le_pow (base_le hΛ).1 (pow_le_pow' (base_le hΛ).2.2.1 2)

theorem sq_succ_le_pow : 2 * D ^ 2 + 1 ≤ Λ ^ 4 :=
  add_le_pow (base_two hΛ) (sq_le_pow hΛ) (one_le_pow_zero Λ)

theorem curveLength_le : curveLength D ≤ Λ ^ 12 := by
  have h := base_le hΛ
  have a1 : 2 * (2 * D ^ 2) ≤ Λ ^ 4 := mul_le_pow h.1 (sq_le_pow hΛ)
  have a2 : 2 * (2 * D ^ 2) + D ≤ Λ ^ 6 := add_le_pow (base_two hΛ) a1 h.2.2.1
  have a3 : 2 * (2 * D ^ 2) + D + 1 ≤ Λ ^ 7 := add_le_pow (base_two hΛ) a2 (one_le_pow_zero Λ)
  have a5 := mul_le_pow a3 (sq_succ_le_pow hΛ)
  exact add_le_pow (base_two hΛ) a5 (one_le_pow_zero Λ)

theorem curveDegree_le : curveDegree D ≤ Λ ^ 16 :=
  mul_le_pow (mul_le_pow (base_le hΛ).1 (sq_le_pow hΛ)) (curveLength_le hΛ)

theorem curveDegree_succ_le : curveDegree D + 1 ≤ Λ ^ 17 :=
  add_le_pow (base_two hΛ) (curveDegree_le hΛ) (one_le_pow_zero Λ)

theorem pieceKernel_le : pieceKernel D ≤ Λ ^ 53 :=
  mul_le_pow (mul_le_pow (base_le hΛ).2.1 (pow_le_pow' (curveDegree_succ_le hΛ) 3))
    (base_le hΛ).2.2.2.1

theorem genBound_le {J L d N a b c e : ℕ} (hJ : J ≤ Λ ^ a) (hL : L ≤ Λ ^ b) (hd : d ≤ Λ ^ c)
    (hN : N ≤ Λ ^ e) :
    genBound J L d N ≤ Λ ^ (4 * a + 4 * b + 3 * c + 5 * e + 6) := by
  have hN1 : N + 1 ≤ Λ ^ (e + 0 + 1) := add_le_pow (base_two hΛ) hN (one_le_pow_zero Λ)
  unfold genBound
  have hb := add_le_pow (base_two hΛ)
    (mul_le_pow (mul_le_pow hJ (mul_le_pow hL (mul_le_pow hd hJ)))
      (mul_le_pow hJ (add_le_pow (base_two hΛ) (mul_le_pow hL (mul_le_pow hN1 hN))
        (mul_le_pow hd (mul_le_pow hN1 (mul_le_pow hN1 hN1))))))
    (mul_le_pow (mul_le_pow hL (mul_le_pow hd hJ)) hL)
  refine le_pow_mono (by omega) hb ?_
  omega

theorem curveConst_le : curveConst (2 * D ^ 2) (curveLength D) (2 * D ^ 2) ≤ Λ ^ 500 := by
  have hs := sq_le_pow hΛ
  have hL := curveLength_le hΛ
  have hss : 2 * D ^ 2 + 2 * D ^ 2 ≤ Λ ^ 7 := add_le_pow (base_two hΛ) hs hs
  have hmN : 2 * D ^ 2 * (2 * D ^ 2) ≤ Λ ^ 6 := mul_le_pow hs hs
  have hmN1 : 2 * D ^ 2 * (2 * D ^ 2) + 1 ≤ Λ ^ 7 :=
    add_le_pow (base_two hΛ) hmN (one_le_pow_zero Λ)
  have hL1 : curveLength D + 1 ≤ Λ ^ 13 := add_le_pow (base_two hΛ) hL (one_le_pow_zero Λ)
  have hg := genBound_le hΛ hs hL hs hss
  have t1 := mul_le_pow hs (mul_le_pow hmN (pow_le_pow' hmN1 4))
  have t2 := mul_le_pow hs (add_le_pow (base_two hΛ) hg
    (mul_le_pow (base_le hΛ).1 (mul_le_pow hs (mul_le_pow hs (pow_le_pow' hL1 3)))))
  unfold curveConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) t1 t2) (by norm_num)

theorem pieceConst_le : pieceConst D ≤ Λ ^ 600 := by
  have h := base_le hΛ
  have hs := sq_le_pow hΛ
  have hs1 := sq_succ_le_pow hΛ
  have t1 := mul_le_pow (mul_le_pow (pow_le_of_le (show 4 ≤ Λ by omega)) (pow_le_pow' hs1 3))
    h.2.2.2.1
  have t2 := mul_le_pow hs (add_le_pow (base_two hΛ) (one_le_pow_zero Λ) (pieceKernel_le hΛ))
  have t3 := curveConst_le hΛ
  have t4 := mul_le_pow hs (mul_le_pow (curveLength_le hΛ) hs)
  unfold pieceConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ)
    (add_le_pow (base_two hΛ) t1 t2) t3) t4) (by norm_num)

theorem trimRank_le : trimRank D ≤ Λ ^ 19 :=
  mul_le_pow (sq_le_pow hΛ) (pow_le_pow' (sq_succ_le_pow hΛ) 4)

theorem trimKernel_le : trimKernel D ≤ Λ ^ 20 := by
  have hs := sq_le_pow hΛ
  unfold trimKernel
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (one_le_pow_zero Λ)
    (mul_le_pow (base_le hΛ).1 (mul_le_pow hs (mul_le_pow hs
      (pow_le_pow' (sq_succ_le_pow hΛ) 3))))) (by norm_num)

theorem trimConst_le : trimConst D ≤ Λ ^ 50 := by
  unfold trimConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (trimKernel_le hΛ)
    (mul_le_pow (sq_le_pow hΛ) (trimRank_le hΛ))) (by norm_num)

theorem defectConst_le : defectConst D ≤ Λ ^ 80 := by
  have h := base_le hΛ
  unfold defectConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ)
    (mul_le_pow h.1 (mul_le_pow h.2.2.2.1 (pow_le_pow' (sq_succ_le_pow hΛ) 3)))
    (mul_le_pow h.1 (trimConst_le hΛ))) (by norm_num)

theorem dropConst_le : dropConst D ≤ Λ ^ 60 := by
  have h := base_le hΛ
  have hs := sq_le_pow hΛ
  have hm : 2 * D ^ 2 * (D + 1) ≤ Λ ^ 4 := mul_le_pow hs h.2.2.2.1
  have hm1 : 2 * D ^ 2 * (D + 1) + 1 ≤ Λ ^ 5 := add_le_pow (base_two hΛ) hm (one_le_pow_zero Λ)
  unfold dropConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) hs
    (mul_le_pow hs (mul_le_pow hm (pow_le_pow' hm1 4)))) (by norm_num)

theorem pieceTotal_le : pieceTotal D ≤ Λ ^ 800 := by
  unfold pieceTotal
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (mul_le_pow (pieceConst_le hΛ)
    (add_le_pow (base_two hΛ) (one_le_pow_zero Λ) (defectConst_le hΛ))) (dropConst_le hΛ))
    (by norm_num)

theorem complementConst_le : complementConst D ≤ Λ ^ 100 := by
  have hs := sq_le_pow hΛ
  unfold complementConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ)
    (one_le_pow_zero Λ) (mul_le_pow hs (trimRank_le hΛ))) (mul_le_pow hs (trimConst_le hΛ)))
    (by norm_num)

theorem familyConst_le : familyConst D ≤ Λ ^ 1000 := by
  unfold familyConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (mul_le_pow (sq_le_pow hΛ)
    (add_le_pow (base_two hΛ) (defectConst_le hΛ) (pieceTotal_le hΛ)))
    (complementConst_le hΛ)) (by norm_num)

theorem kernelConst_le : kernelConst D ≤ Λ ^ 100 := by
  have h := base_le hΛ
  unfold kernelConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ)
    (mul_le_pow (mul_le_pow h.2.1 (pow_le_pow' (curveDegree_succ_le hΛ) 3)) h.2.2.2.1)
    (mul_le_pow (mul_le_pow (pow_le_of_le (show 4 ≤ Λ by omega))
      (pow_le_pow' (sq_succ_le_pow hΛ) 3)) h.2.2.2.1)) (one_le_pow_zero Λ)) (by norm_num)

theorem kernelTotalConst_le : kernelTotalConst D ≤ Λ ^ 1200 := by
  have h := base_le hΛ
  have hi : kernelInput D ≤ Λ ^ 102 := by
    unfold kernelInput
    exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (one_le_pow_zero Λ)
      (mul_le_pow (kernelConst_le hΛ) h.2.2.2.2)) (by norm_num)
  unfold kernelTotalConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ)
    h.2.2.2.2 (mul_le_pow (familyConst_le hΛ) hi)) (one_le_pow_zero Λ)) (by norm_num)

theorem shearConst_le : shearConst D ≤ Λ ^ 20 := by
  have h := base_le hΛ
  have hm : D * (D + 1) ≤ Λ ^ 2 := mul_le_pow h.2.2.1 h.2.2.2.1
  have hm1 : D * (D + 1) + 1 ≤ Λ ^ 3 := add_le_pow (base_two hΛ) hm (one_le_pow_zero Λ)
  unfold shearConst
  exact le_pow_mono (by omega) (mul_le_pow h.2.2.1 (mul_le_pow h.2.2.1 (mul_le_pow h.2.2.1
    (mul_le_pow (mul_le_pow h.2.2.1 h.2.2.2.1) (pow_le_pow' hm1 4))))) (by norm_num)

end Bounds

section TorsionBounds

variable {Λ D m : ℕ} (hΛ : D + 8 ≤ Λ) (hm : m ≤ Λ) (hpm : 2 ^ m ≤ Λ)
include hΛ hm hpm

omit hpm in
theorem torsionDegree_le : torsionDegree D m ≤ Λ ^ 17 :=
  mul_le_pow (pow_le_of_le hm) (curveDegree_le hΛ)

theorem torsionGrowth_le : torsionGrowth D m ≤ Λ ^ 40 := by
  have h1 : torsionDegree D m + 1 ≤ Λ ^ 18 :=
    add_le_pow (base_two hΛ) (torsionDegree_le hΛ hm) (one_le_pow_zero Λ)
  unfold torsionGrowth
  exact le_pow_mono (by omega) (mul_le_pow (pow_le_of_le hpm) (mul_le_pow h1 h1)) (by norm_num)

theorem finiteRank_le : finiteRank D m ≤ Λ ^ 30 := by
  unfold finiteRank
  exact le_pow_mono (by omega) (mul_le_pow (mul_le_pow (torsionDegree_le hΛ hm)
    (pow_le_of_le hpm)) (mul_le_pow (sq_le_pow hΛ) (base_le hΛ).1)) (by norm_num)

theorem finiteAlg_le : finiteAlg D m ≤ Λ ^ 100 := by
  have h := base_le hΛ
  have hNu : 2 * D ^ 2 * 2 ≤ Λ ^ 4 := mul_le_pow (sq_le_pow hΛ) h.1
  have hNu1 : 2 * D ^ 2 * 2 + 1 ≤ Λ ^ 5 := add_le_pow (base_two hΛ) hNu (one_le_pow_zero Λ)
  have hNt : torsionDegree D m * 2 ^ m ≤ Λ ^ 18 :=
    mul_le_pow (torsionDegree_le hΛ hm) (pow_le_of_le hpm)
  unfold finiteAlg finAlgBound
  exact le_pow_mono (by omega) (mul_le_pow (add_le_pow (base_two hΛ)
    (mul_le_pow h.1 (pow_le_pow' (mul_le_pow h.1 hNu) 3))
    (mul_le_pow h.1 (pow_le_pow' hNu1 3))) (mul_le_pow hNt hNt)) (by norm_num)

theorem finiteCoef_le : finiteCoef D m ≤ Λ ^ 800 := by
  have h := base_le hΛ
  have hG := torsionGrowth_le hΛ hm hpm
  have hR := finiteRank_le hΛ hm hpm
  have hF := finiteAlg_le hΛ hm hpm
  have hs1 := sq_succ_le_pow hΛ
  have hDG : D * torsionGrowth D m ≤ Λ ^ 41 := mul_le_pow h.2.2.1 hG
  have hGDG : torsionGrowth D m + D * torsionGrowth D m ≤ Λ ^ 82 :=
    add_le_pow (base_two hΛ) hG hDG
  have a1 : 1 + torsionGrowth D m + D * torsionGrowth D m ≤ Λ ^ 83 := by
    have := add_le_pow (base_two hΛ) (one_le_pow_zero Λ) hG
    exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) this hDG) (by norm_num)
  have a2 : (1 + torsionGrowth D m + D * torsionGrowth D m) + 2 * (D * torsionGrowth D m) ≤
      Λ ^ 126 := add_le_pow (base_two hΛ) a1 (mul_le_pow h.1 hDG)
  have a3 : 1 + shearConst D + 4 * (2 * D ^ 2 + 1) ^ 3 * (D + 1) *
      (torsionGrowth D m + D * torsionGrowth D m) ≤ Λ ^ 200 := by
    have b1 := add_le_pow (base_two hΛ) (one_le_pow_zero Λ) (shearConst_le hΛ)
    have b2 := mul_le_pow (mul_le_pow (mul_le_pow (pow_le_of_le (show 4 ≤ Λ by omega))
      (pow_le_pow' hs1 3)) h.2.2.2.1) hGDG
    exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) b1 b2) (by norm_num)
  have a4 : (2 * D ^ 2 + 1) ^ 3 * (D * torsionGrowth D m) ≤ Λ ^ 53 :=
    mul_le_pow (pow_le_pow' hs1 3) hDG
  have a5 : (1 + D * torsionGrowth D m) + D * torsionGrowth D m + (1 + torsionGrowth D m) ≤
      Λ ^ 130 := by
    have b1 := add_le_pow (base_two hΛ) (one_le_pow_zero Λ) hDG
    have b2 := add_le_pow (base_two hΛ) b1 hDG
    have b3 := add_le_pow (base_two hΛ) (one_le_pow_zero Λ) hG
    exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) b2 b3) (by norm_num)
  unfold finiteCoef
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) hDG (add_le_pow (base_two hΛ)
    (mul_le_pow (pow_le_pow' hR 2) (add_le_pow (base_two hΛ) (mul_le_pow hF a2)
      (add_le_pow (base_two hΛ) a3 a4))) (mul_le_pow hR a5))) (by norm_num)

theorem torsionConst_le : torsionConst D m ≤ Λ ^ 3000 := by
  have h := base_le hΛ
  have hG := torsionGrowth_le hΛ hm hpm
  have hDG : (D + 1) * torsionGrowth D m ≤ Λ ^ 41 := mul_le_pow h.2.2.2.1 hG
  have hI : torsionInput D m ≤ Λ ^ 200 := by
    unfold torsionInput
    exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ) h.1
      (shearConst_le hΛ)) (mul_le_pow (kernelConst_le hΛ) hDG)) (by norm_num)
  unfold torsionConst
  exact le_pow_mono (by omega) (add_le_pow (base_two hΛ) (add_le_pow (base_two hΛ)
    (add_le_pow (base_two hΛ) hDG (finiteCoef_le hΛ hm hpm)) hDG)
    (mul_le_pow (familyConst_le hΛ) hI)) (by norm_num)

end TorsionBounds

end B0145.Modulus
