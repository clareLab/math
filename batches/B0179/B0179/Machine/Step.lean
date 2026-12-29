module

public import B0179.Machine.Clock

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix RingExpr

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n k : ℕ} (r : SylvesterRank R)

theorem layer_implies_region (A U : RM R n n) (Y : Fin k → RM R n n) (a : Fin k → ℕ) :
    (layer A U Y a).Implies (ker (1 - A)) := fun M _ _ x hx => by
  rw [mem_layer_sol] at hx
  rw [mem_ker_sol, sub_smulVec, one_smulVec, hx.1, sub_self]

theorem layer_implies_counter (A U : RM R n n) (Y : Fin k → RM R n n) (a : Fin k → ℕ)
    (i : Fin k) : (layer A U Y a).Implies (ker (Y i - U ^ a i)) := fun M _ _ x hx => by
  rw [mem_layer_sol] at hx
  rw [mem_ker_sol, sub_smulVec, hx.2 i, sub_self]

theorem imageDim_le_layer (V : PPFormula R (Fin n)) (J A U : RM R n n) (Y : Fin k → RM R n n)
    (a : Fin k → ℕ) : imageDim r V J ≤ (layer A U Y a).dim r + imageDim r V ((1 - A) * J) +
      ∑ i, imageDim r V ((Y i - U ^ a i) * J) := by
  have h := dim_le_inf_kerInf_add r (PPFormula.map J V)
    ((1 - A) :: List.ofFn fun i => Y i - U ^ a i)
  rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn] at h
  have h₁ : ((PPFormula.map J V).inf (kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i))).dim r
      ≤ (layer A U Y a).dim r := dim_le_of_implies r (inf_implies_right _ _)
  have h₂ := dim_map_comp_le r (1 - A) J V
  have h₃ : ∀ i, (PPFormula.map (Y i - U ^ a i) (PPFormula.map J V)).dim r ≤
      imageDim r V ((Y i - U ^ a i) * J) := fun i => dim_map_comp_le r _ J V
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₃ i
  simp only [Function.comp_def] at h
  show (PPFormula.map J V).dim r ≤ _
  linarith

theorem dim_le_layer_copies {τ : Type} [Fintype τ] (V : PPFormula R (Fin n))
    (B : RM R n n) (J K : τ → RM R n n) (A U : RM R n n) (Y : Fin k → RM R n n)
    (a : Fin k → ℕ) {δ ε : ℝ} (hB : V.Implies (ker (1 - B)))
    (hcov : r.rank (B - ∑ t, K t * J t) ≤ δ) (hsupp : ∀ t, r.rank (J t - A * J t * B) ≤ δ)
    (htr : ∀ t i, imageDim r V ((Y i - U ^ a i) * J t) ≤ ε) :
    V.dim r ≤ δ + Fintype.card τ * ((layer A U Y a).dim r + δ + k * ε) := by
  have h₀ : V.dim r = imageDim r V ((B - ∑ t, K t * J t) + ∑ t, K t * J t) := by
    rw [← imageDim_one]
    refine imageDim_congr r V fun M _ _ x hx => ?_
    have hb := hB M hx
    rw [mem_ker_sol, sub_smulVec, one_smulVec, sub_eq_zero] at hb
    rw [sub_add_cancel, ← hb, one_smulVec]
  have h₁ := imageDim_add r V (B - ∑ t, K t * J t) (∑ t, K t * J t)
  have h₂ := imageDim_le_rank r V (B - ∑ t, K t * J t)
  have h₃ := imageDim_sum r V Finset.univ fun t => K t * J t
  have h₄ : ∀ t, imageDim r V (K t * J t) ≤ (layer A U Y a).dim r + δ + k * ε := by
    intro t
    have e₁ := imageDim_mul r V (K t) (J t)
    have e₂ := imageDim_le_layer r V (J t) A U Y a
    have e₃ := (imageDim_support_le r V A B (J t) hB).trans (hsupp t)
    have e₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htr t i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e₄
    linarith
  have h₅ := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h₄ t
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₅
  linarith

end PPFormula

namespace Machine

variable {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n}

variable (v) in
def stateLayer (side : Fin 2) (q : Fin M.states) (a : Fin M.counters → ℕ) :
    PPFormula R (Fin n) :=
  layer (v (.region side q)) (v .generator) (fun i => v (.counter i)) a

def shiftMatrix (U W : RM R n n) : Shift → RM R n n
  | Shift.down => W
  | Shift.stay => 1
  | Shift.up => U

theorem eval_shiftWord (s : Shift) :
    eval v (M.shiftWord s) = shiftMatrix (v .generator) (v .inverse) s := by
  cases s <;> rfl

def guardCost (δ : ℝ) (t : ℕ) : ℝ := 4 * 2 ^ t * (4 * t + 9) * δ + (t + 3) * δ

variable {δ : ℝ} (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ)

include hres hδ

theorem stateLayer_le_branch (side : Fin 2) {q : Fin M.states} {i : Fin M.counters}
    (hq : M.test q = some i) (a : Fin M.counters → ℕ) :
    (stateLayer v side q a).dim r ≤ ((stateLayer v side q a).inf
      (ker (1 - v (.branch side q (M.branch i a))))).dim r + guardCost δ (a i) := by
  set V := stateLayer v side q a
  have hA : V.Implies (ker (1 - v (.region side q))) := layer_implies_region _ _ _ _
  have hY : V.Implies (ker (v (.counter i) - v .generator ^ a i)) :=
    layer_implies_counter _ _ (fun i => v (.counter i)) _ i
  have e₁ := hres (.split side q)
  have e₂ := hres (.zeroTest side q)
  have e₃ := hres (.positiveTest side q)
  have e₄ := hres (.branchCommute side q 0)
  have e₅ := hres (.branchCommute side q 1)
  have e₆ := hres (.branchCounterCommute side q 0)
  have e₇ := hres (.branchCounterCommute side q 1)
  simp only [residual, system, hq, eval, eval_sub, commute] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  rw [SylvesterRank.rank_sub_comm r] at e₄ e₅ e₆ e₇
  have hc : 0 ≤ 4 * 2 ^ a i * (4 * (a i : ℝ) + 9) * δ := by positivity
  by_cases h0 : a i = 0
  · have hb : M.branch i a = 0 := by simp [Machine.branch, h0]
    rw [hb]
    have h₁ := dim_le_branch r V (v (.region side q)) (v (.branch side q 0))
      (v (.branch side q 1)) hA
    rw [show v (.region side q) - v (.branch side q 0) - v (.branch side q 1) =
      -(v (.branch side q 0) + v (.branch side q 1) - v (.region side q)) by abel,
      r.rank_neg] at h₁
    have hY' : V.Implies (ker (v (.counter i) - v .generator ^ 0)) := by rwa [← h0]
    have h₂ := imageDim_inequality_guard r V (v .generator) (v (.counter i))
      (v (.branch side q 1)) 0 hY' e₅ e₇ (v (.test side q))
      (by rw [pow_zero, SylvesterRank.rank_sub_comm r]; exact e₃)
    unfold guardCost
    rw [h0] at hc ⊢
    push_cast at h₂ ⊢
    linarith
  · have hb : M.branch i a = 1 := by simp [Machine.branch, h0]
    rw [hb]
    have h₁ := dim_le_branch r V (v (.region side q)) (v (.branch side q 1))
      (v (.branch side q 0)) hA
    rw [show v (.region side q) - v (.branch side q 1) - v (.branch side q 0) =
      -(v (.branch side q 0) + v (.branch side q 1) - v (.region side q)) by abel,
      r.rank_neg] at h₁
    have h₂ := imageDim_equality_guard r V (v .generator) (v (.counter i))
      (v (.branch side q 0)) (a i) hY e₄ e₆ 0
      (by rw [pow_zero, Matrix.sub_mul, Matrix.one_mul, SylvesterRank.rank_sub_comm r]; exact e₂)
    rw [pow_zero] at h₂
    have h₃ := dim_ker_generator hres (a i) (Nat.pos_of_ne_zero h0) hδ
    unfold guardCost
    linarith

theorem imageDim_transport_le (V : PPFormula R (Fin n)) (J Y : RM R n n) (s : Shift) (a : ℕ)
    (hV : V.Implies (ker (Y - v .generator ^ a)))
    (htr : r.rank (Y * J - J * shiftMatrix (v .generator) (v .inverse) s * Y) ≤ δ)
    (hu : r.rank (v .generator * J - J * v .generator) ≤ δ) (hd : s = Shift.down → 1 ≤ a) :
    imageDim r V ((Y - v .generator ^ s.apply a) * J) ≤ (a + 2) * δ := by
  have hinv := hres .inverseLeft
  simp only [residual, system, eval] at hinv
  cases s with
  | stay =>
    have h := imageDim_copy_le r V (v .generator) Y J a hV
    simp only [shiftMatrix, Matrix.mul_one] at htr
    simp only [Shift.apply]
    nlinarith
  | up =>
    have h := imageDim_shift_le r V (v .generator) Y J a hV
    simp only [shiftMatrix] at htr
    simp only [Shift.apply]
    nlinarith
  | down =>
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by have := hd rfl; omega⟩
    have h := imageDim_unshift_le r V (v .generator) Y J (c + 1) hV (v .inverse) c rfl
    simp only [shiftMatrix] at htr
    simp only [Shift.apply, Nat.add_sub_cancel]
    push_cast
    nlinarith

end Machine

end B0179
