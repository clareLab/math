module

public import B0077.ProductBasis.Main

@[expose] public section

namespace B0150

open Real Finset Matrix

theorem negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have h1 : log a ≤ log (a + b) := log_le_log ha' (by linarith)
  have h2 : log b ≤ log (a + b) := log_le_log hb' (by linarith)
  simp only [negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem sum_negMulLog_prod {m : ℕ} (p : Fin m → Fin 2 → ℝ) (hp : ∀ i, ∑ k, p i k = 1) :
    ∑ x : Fin m → Fin 2, negMulLog (∏ i, p i (x i)) = ∑ i, ∑ k, negMulLog (p i k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (a : Fin 2) (x : Fin m → Fin 2),
        ∏ i, p i ((Fin.consEquiv fun _ => Fin 2) (a, x) i) = p 0 a * ∏ i, p i.succ (x i) := by
      intro a x
      simp [Fin.consEquiv, Fin.prod_univ_succ]
    simp only [e]
    have hq : ∀ _a : Fin 2, ∑ x : Fin m → Fin 2, ∏ i, p i.succ (x i) = 1 := fun _ => by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hp i.succ
    rw [B0077.sum_negMulLog_mul_eq (fun a => p 0 a)
      (fun (_ : Fin 2) (x : Fin m → Fin 2) => ∏ i : Fin m, p i.succ (x i)) hq,
      ih (fun i => p i.succ) (fun i => hp i.succ), ← Finset.sum_mul, hp 0, one_mul]
    exact (Fin.sum_univ_succ (fun i => ∑ k, negMulLog (p i k))).symm

theorem sum_mul_star_of_orthonormal {b : Fin 2 → Fin 2 → ℂ}
    (hb : ∀ k l, star (b k) ⬝ᵥ b l = if k = l then 1 else 0) (l l' : Fin 2) :
    ∑ k, b k l * star (b k l') = if l = l' then 1 else 0 := by
  set O : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun l k => b k l with hO
  have h1 : Oᴴ * O = 1 := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb k k']
    simp [hO, dotProduct, Matrix.conjTranspose_apply]
  have h2 : (O * Oᴴ) l l' = (1 : Matrix (Fin 2) (Fin 2) ℂ) l l' := by
    rw [mul_eq_one_comm.mp h1]
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [hO, Matrix.conjTranspose_apply] using h2

end B0150
