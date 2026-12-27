module

public import B0155.Chain.Decay
public import B0155.Chain.Distance
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

theorem commute_exp {A B : Matrix S S ℝ} (h : Commute A B) :
    Commute (NormedSpace.exp A) (NormedSpace.exp B) := by
  have h1 := Matrix.exp_add_of_commute A B h
  have h2 := Matrix.exp_add_of_commute B A h.symm
  rw [add_comm] at h2
  exact h1.symm.trans h2

theorem transitionMatrix_add_of_commute {L R : Matrix S S ℝ} (h : Commute L R) (t : ℝ) :
    transitionMatrix (L + R) t = transitionMatrix L t * transitionMatrix R t := by
  unfold transitionMatrix
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

theorem commute_transitionMatrix {L R : Matrix S S ℝ} (h : Commute L R) (s t : ℝ) :
    Commute (transitionMatrix L s) (transitionMatrix R t) :=
  commute_exp ((h.smul_left _).smul_right _)

theorem transitionMatrix_smul (L : Matrix S S ℝ) (a t : ℝ) :
    transitionMatrix (a • L) t = transitionMatrix L (t * a) := by
  unfold transitionMatrix
  rw [smul_smul]
  congr 2
  ring

theorem sum_mul_transitionMatrix_le_of_commute {L R : Matrix S S ℝ} (hL : L.IsSymm)
    (hR : R.IsSymm) (hLR : Commute L R) {a : ℝ}
    (hQ : ∀ g : S → ℝ, a * ∑ x, g x * (R *ᵥ g) x ≤ ∑ x, g x * (L *ᵥ g) x) {t : ℝ}
    (ht : 0 ≤ t) (f : S → ℝ) :
    ∑ x, f x * (transitionMatrix L (2 * t) *ᵥ f) x ≤
      ∑ x, f x * (transitionMatrix R (2 * t * a) *ᵥ f) x := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = L - a • R := ⟨_, rfl⟩
  have hLQ : L = a • R + Q := by rw [hQd]; abel
  have hRQ : Commute R Q := by
    rw [hQd]
    exact hLR.symm.sub_right ((Commute.refl R).smul_right a)
  have haRQ : Commute (a • R) Q := hRQ.smul_left a
  have hQs : Q.IsSymm := by
    rw [hQd]
    exact hL.sub (hR.smul a)
  obtain ⟨E, hEd⟩ : ∃ E, E = transitionMatrix R (t * a) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = transitionMatrix Q t := ⟨_, rfl⟩
  have hE : E.IsSymm := by rw [hEd]; exact transitionMatrix_isSymm hR _
  have hG : G.IsSymm := by rw [hGd]; exact transitionMatrix_isSymm hQs _
  have hEE : transitionMatrix R (2 * t * a) = E * E := by
    rw [hEd, ← transitionMatrix_add]
    congr 1
    ring
  have hGG : transitionMatrix Q (2 * t) = G * G := by
    rw [hGd, ← transitionMatrix_add]
    congr 1
    ring
  have hP : transitionMatrix L (2 * t) = E * E * (G * G) := by
    rw [hLQ, transitionMatrix_add_of_commute haRQ, transitionMatrix_smul, hGG, ← hEE]
  have hEF : Commute E (G * G) := by
    rw [← hGG, hEd]
    exact commute_transitionMatrix hRQ _ _
  have h1 : ∑ x, f x * (transitionMatrix L (2 * t) *ᵥ f) x =
      ∑ x, (E *ᵥ f) x * ((G * G) *ᵥ (E *ᵥ f)) x := by
    rw [hP, mul_assoc, ← Matrix.mulVec_mulVec f E (E * (G * G)), hEF.eq,
      ← Matrix.mulVec_mulVec f (G * G) E]
    exact (sum_mulVec_mul_of_isSymm hE f ((G * G) *ᵥ (E *ᵥ f))).symm
  have h2 : ∑ x, (E *ᵥ f) x * ((G * G) *ᵥ (E *ᵥ f)) x = ∑ x, (G *ᵥ (E *ᵥ f)) x ^ 2 := by
    rw [← Matrix.mulVec_mulVec (E *ᵥ f) G G,
      ← sum_mulVec_mul_of_isSymm hG (E *ᵥ f) (G *ᵥ (E *ᵥ f))]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hQform : ∀ h : S → ℝ, 0 ≤ ∑ x, h x * (Q *ᵥ h) x := by
    intro h
    have e : ∑ x, h x * (Q *ᵥ h) x =
        ∑ x, h x * (L *ᵥ h) x - a * ∑ x, h x * (R *ᵥ h) x := by
      rw [hQd, Matrix.sub_mulVec, Matrix.smul_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [e]
    linarith [hQ h]
  have h3 : ∑ x, (G *ᵥ (E *ᵥ f)) x ^ 2 ≤ ∑ x, (E *ᵥ f) x ^ 2 := by
    have := sum_sq_transitionMatrix_mulVec_le Q (E *ᵥ f) (c := 0)
      (fun s => by rw [zero_mul]; exact hQform _) ht
    rw [hGd]
    simpa using this
  have h4 : ∑ x, (E *ᵥ f) x ^ 2 = ∑ x, f x * (transitionMatrix R (2 * t * a) *ᵥ f) x := by
    rw [hEE, ← Matrix.mulVec_mulVec f E E, ← sum_mulVec_mul_of_isSymm hE f (E *ᵥ f)]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, ← h4]
  exact h3

theorem totalVariation_le_sqrt_of_density {q : S → S → ℝ} (hq : IsReversibleRates q) (t : ℝ)
    (f : S → ℝ) (hsum : ∑ x, f x = Fintype.card S) :
    totalVariation ((fun x => f x / Fintype.card S) ᵥ* transitionMatrix (generator q) t)
        (fun _ => 1 / (Fintype.card S : ℝ)) ≤
      Real.sqrt ((∑ x, f x * (transitionMatrix (generator q) (2 * t) *ᵥ f) x) /
        Fintype.card S - 1) / 2 := by
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = Fintype.card S := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = transitionMatrix (generator q) t := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = ∑ x, f x * (transitionMatrix (generator q) (2 * t) *ᵥ f) x :=
    ⟨_, rfl⟩
  rw [← hNd, ← hPd, ← hDd]
  rw [← hNd] at hsum
  have hPs : P.IsSymm := by rw [hPd]; exact transitionMatrix_isSymm (generator_isSymm hq.1) t
  rcases (show (0 : ℝ) ≤ N by rw [hNd]; positivity).eq_or_lt with hN | hN
  · have hS : IsEmpty S := by
      rw [← Fintype.card_eq_zero_iff]
      exact_mod_cast hNd.symm.trans hN.symm
    have h0 : totalVariation ((fun x => f x / N) ᵥ* P) (fun _ => 1 / N) = 0 := by
      simp [totalVariation, Finset.univ_eq_empty]
    rw [h0]
    positivity
  have hrow : (fun x => f x / N) ᵥ* P = fun y => (P *ᵥ f) y / N := by
    funext y
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPs.apply x y]
    ring
  have hsumh : ∑ y, (P *ᵥ f) y = N := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [← hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPd, sum_transitionMatrix_column hq.1 t x, one_mul]
  have hsq : ∑ y, (P *ᵥ f) y ^ 2 = D := by
    rw [hDd, two_mul, transitionMatrix_add, ← hPd, ← Matrix.mulVec_mulVec f P P,
      ← sum_mulVec_mul_of_isSymm hPs f (P *ᵥ f)]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hdev : ∑ y, ((P *ᵥ f) y - 1) ^ 2 = D - N := by
    have e : ∀ y, ((P *ᵥ f) y - 1) ^ 2 = (P *ᵥ f) y ^ 2 - 2 * (P *ᵥ f) y + 1 := fun y => by
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumh, hsq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← hNd]
    ring
  have hcs : (∑ y, |(P *ᵥ f) y - 1|) ^ 2 ≤ N * (D - N) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun y => |(P *ᵥ f) y - 1|
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at this
    rw [hdev, ← hNd] at this
    exact this
  unfold totalVariation
  rw [hrow]
  have e2 : ∑ y, |(P *ᵥ f) y / N - 1 / N| = (∑ y, |(P *ᵥ f) y - 1|) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_div, abs_div, abs_of_pos hN]
  rw [e2, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc (∑ y, |(P *ᵥ f) y - 1|) ^ 2 ≤ N * (D - N) := hcs
    _ = (D / N - 1) * N ^ 2 := by field_simp

end

end B0155
