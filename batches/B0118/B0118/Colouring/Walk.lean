module

public import B0118.Colouring.Direction

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def frameOperator (a : E → Fin n → ℝ) (x : E → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => ∑ e, x e * (a e k * a e l)

def fractionalSet (x : E → ℝ) : Finset E :=
  univ.filter fun e => |x e| < 1

omit [DecidableEq E] in
theorem frameOperator_isSymm (a : E → Fin n → ℝ) (x : E → ℝ) : (frameOperator a x).IsSymm := by
  unfold Matrix.IsSymm
  ext k l
  simp only [frameOperator, transpose_apply, of_apply]
  exact Finset.sum_congr rfl fun e _ => by ring

omit [DecidableEq E] in
theorem frameOperator_add (a : E → Fin n → ℝ) (x y : E → ℝ) :
    frameOperator a (x + y) = frameOperator a x + frameOperator a y := by
  ext k l
  simp only [frameOperator, of_apply, Matrix.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

omit [DecidableEq E] in
theorem frameOperator_zero (a : E → Fin n → ℝ) : frameOperator a 0 = 0 := by
  ext k l
  simp [frameOperator]

omit [DecidableEq E] in
theorem dotProduct_frameOperator_mulVec (a : E → Fin n → ℝ) (x : E → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (frameOperator a x *ᵥ v) = ∑ e, x e * (a e ⬝ᵥ v) ^ 2 := by
  have h1 : v ⬝ᵥ (frameOperator a x *ᵥ v) =
      ∑ k, ∑ l, ∑ e, x e * (a e k * v k) * (a e l * v l) := by
    simp only [dotProduct, mulVec, frameOperator, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun e _ => ?_
    ring
  have h2 : ∑ e, x e * (a e ⬝ᵥ v) ^ 2 =
      ∑ e, ∑ k, ∑ l, x e * (a e k * v k) * (a e l * v l) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h1, h2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_comm

omit [DecidableEq E] in
theorem transpose_mul_frameOperator_mul_apply (a : E → Fin n → ℝ) (x : E → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    (Uᵀ * frameOperator a x * U) k l = ∑ e, x e * ((Uᵀ *ᵥ a e) k * (Uᵀ *ᵥ a e) l) := by
  have h1 : (Uᵀ * frameOperator a x * U) k l =
      ∑ j, ∑ i, ∑ e, U i k * (x e * (a e i * a e j)) * U j l := by
    simp only [Matrix.mul_apply, transpose_apply, frameOperator, of_apply, Finset.sum_mul,
      Finset.mul_sum]
  have h2 : ∑ e, x e * ((Uᵀ *ᵥ a e) k * (Uᵀ *ᵥ a e) l) =
      ∑ e, ∑ j, ∑ i, U i k * (x e * (a e i * a e j)) * U j l := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, h2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

omit [DecidableEq E] in
theorem sum_sq_transpose_mulVec_le {a : E → Fin n → ℝ}
    (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v) {U : Matrix (Fin n) (Fin n) ℝ}
    (h1 : Uᵀ * U = 1) (k : Fin n) : ∑ e, (Uᵀ *ᵥ a e) k ^ 2 ≤ 1 := by
  have hcol : (fun i => U i k) ⬝ᵥ (fun i => U i k) = 1 := by
    have := congrFun (congrFun h1 k) k
    simpa [Matrix.mul_apply, dotProduct] using this
  have e : ∀ e, (Uᵀ *ᵥ a e) k = a e ⬝ᵥ fun i => U i k := by
    intro e
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e]
  exact (hframe _).trans hcol.le

theorem barrierBound_mono {η V V' : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (h : BarrierBound η M V)
    (hV : V ≤ V') : BarrierBound η M V' := by
  obtain ⟨U, lam, u, h1, h2, hM, hlt, hsq, hle⟩ := h
  exact ⟨U, lam, u, h1, h2, hM, hlt, hsq, hle.trans hV⟩

omit [DecidableEq E] in
theorem barrierBound_step (hn : 0 < n) {η V : ℝ} (hη : 0 < η) {a : E → Fin n → ℝ}
    (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v) {x : E → ℝ}
    (hB : BarrierBound η (frameOperator a x) V) :
    ∃ (b : E → Fin n → ℝ) (z : Fin n → ℝ), (∀ k, 0 < z k) ∧ ∑ k, 1 / z k ^ 2 ≤ 1 ∧
      (∀ k, ∑ e, b e k ^ 2 ≤ 1) ∧ ∀ (y : E → ℝ) (s : ℝ), (∀ e, |y e| ≤ 1) →
        2 * η * |s| ≤ 1 → ∑ e, y e * ∑ k, b e k ^ 2 / z k ^ 2 = 0 →
        BarrierBound η (frameOperator a (x + s • y))
          (V + 2 * η ^ 2 * s ^ 2 *
            ∑ k, ∑ l, (∑ e, y e * b e k * b e l) ^ 2 / (z k ^ 2 * z l)) := by
  obtain ⟨U, lam, u, h1, h2, hM, hlt, hsq, hV⟩ := hB
  refine ⟨fun e => Uᵀ *ᵥ a e, fun k => u - η * lam k, fun k => sub_pos.2 (hlt k), hsq,
    fun k => sum_sq_transpose_mulVec_le hframe h1 k, fun y s hy hs hlin => ?_⟩
  beta_reduce at hlin ⊢
  have hD : ∀ v : Fin n → ℝ, 2 * η * (v ⬝ᵥ (frameOperator a (s • y) *ᵥ v)) ≤ v ⬝ᵥ v := by
    intro v
    rw [dotProduct_frameOperator_mulVec]
    have hterm : ∀ e, (s • y) e * (a e ⬝ᵥ v) ^ 2 ≤ |s| * (a e ⬝ᵥ v) ^ 2 := by
      intro e
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Pi.smul_apply, smul_eq_mul]
      calc s * y e ≤ |s * y e| := le_abs_self _
        _ = |s| * |y e| := abs_mul _ _
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (hy e) (abs_nonneg _)
        _ = |s| := mul_one _
    have hsum : ∑ e, (s • y) e * (a e ⬝ᵥ v) ^ 2 ≤ |s| * (v ⬝ᵥ v) := by
      refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hframe v) (abs_nonneg _)
    have hvv : 0 ≤ v ⬝ᵥ v := by
      rw [dotProduct_self_eq_sum]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    have h2η : 0 ≤ 2 * η := by linarith
    calc 2 * η * ∑ e, (s • y) e * (a e ⬝ᵥ v) ^ 2 ≤ 2 * η * (|s| * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left hsum h2η
      _ = (2 * η * |s|) * (v ⬝ᵥ v) := by ring
      _ ≤ 1 * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hs hvv
      _ = v ⬝ᵥ v := one_mul _
  have hstep := barrierBound_add (z := fun k => u - η * lam k) hn hη h1 h2 hM (fun k => rfl) hlt
    hsq hV (frameOperator_isSymm a (s • y)) hD
  beta_reduce at hstep
  rw [← frameOperator_add] at hstep
  refine barrierBound_mono hstep (le_of_eq ?_)
  have hentry : ∀ k l, (Uᵀ * frameOperator a (s • y) * U) k l =
      s * ∑ e, y e * (Uᵀ *ᵥ a e) k * (Uᵀ *ᵥ a e) l := by
    intro k l
    rw [transpose_mul_frameOperator_mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hlin' : ∑ k, (Uᵀ * frameOperator a (s • y) * U) k k / (u - η * lam k) ^ 2 = 0 := by
    have e1 : ∀ k, (Uᵀ * frameOperator a (s • y) * U) k k / (u - η * lam k) ^ 2 =
        s * ∑ e, y e * ((Uᵀ *ᵥ a e) k ^ 2 / (u - η * lam k) ^ 2) := by
      intro k
      rw [hentry, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [Finset.sum_congr rfl fun k _ => e1 k, ← Finset.mul_sum, Finset.sum_comm]
    have e2 : ∑ e, ∑ k, y e * ((Uᵀ *ᵥ a e) k ^ 2 / (u - η * lam k) ^ 2) =
        ∑ e, y e * ∑ k, (Uᵀ *ᵥ a e) k ^ 2 / (u - η * lam k) ^ 2 :=
      Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    rw [e2, hlin, mul_zero]
  have hquad : ∑ k, ∑ l, (Uᵀ * frameOperator a (s • y) * U) k l ^ 2 /
      ((u - η * lam k) ^ 2 * (u - η * lam l)) =
      s ^ 2 * ∑ k, ∑ l, (∑ e, y e * (Uᵀ *ᵥ a e) k * (Uᵀ *ᵥ a e) l) ^ 2 /
        ((u - η * lam k) ^ 2 * (u - η * lam l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hentry]
    ring
  rw [hlin', hquad]
  ring

end

end B0118
