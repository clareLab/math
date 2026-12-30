module

public import B0191.Hyperlinear.Coarea

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eigenvectorUnitary_conj_eq_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * hA.eigenvectorUnitary =
      diagonal fun i => ((hA.eigenvalues i : ℝ) : ℂ) := by
  have := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simp only [Unitary.coe_star, star_eq_conjTranspose] at this
  rw [conjTranspose_conjTranspose] at this
  exact this

theorem eigenvalues_eq_zero_or_one {q : Matrix n n ℂ} (hH : q.IsHermitian) (hq2 : q * q = q)
    (k : n) : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have h : (diagonal fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (diagonal fun i => ((hH.eigenvalues i : ℝ) : ℂ)) =
        diagonal fun i => ((hH.eigenvalues i : ℝ) : ℂ) := by
    rw [← eigenvectorUnitary_conj_eq_diagonal hH]
    calc Uᴴ * q * U * (Uᴴ * q * U) = Uᴴ * q * (U * Uᴴ) * q * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * q * U := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ q q, hq2]
  have hk := congrArg (fun M => M k k) h
  simp only [diagonal_mul_diagonal, diagonal_apply_eq] at hk
  have hk' : hH.eigenvalues k * hH.eigenvalues k = hH.eigenvalues k := by exact_mod_cast hk
  have h' : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by
    rw [mul_sub, mul_one, hk', sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem cfc_eq_conj {x : Matrix n n ℂ} (hx : x.IsHermitian) (g : ℝ → ℝ) :
    cfc g x = (hx.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hx.eigenvalues i) : ℝ) : ℂ)) *
        star (hx.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hx.cfc_eq]
  rfl

theorem cfc_mul_self_of_idempotent {x : Matrix n n ℂ} {g : ℝ → ℝ} (hg : ∀ t, g t * g t = g t) :
    cfc g x * cfc g x = cfc g x := by
  rw [← cfc_mul g g x (x.finite_real_spectrum.continuousOn _)
    (x.finite_real_spectrum.continuousOn _)]
  congr 1
  funext t
  exact hg t

theorem indicator_sq_le {s t b : ℝ} (hs : s ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3))
    (hb : b = 0 ∨ b = 1) :
    ((Set.Ici s).indicator 1 t - b) ^ 2 ≤ 9 * (t - b) ^ 2 := by
  rw [indicator_Ici_apply]
  rcases hs with ⟨hl, hu⟩
  rcases hb with rfl | rfl <;> split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1)]

theorem hilbertSchmidtSq_cut_sub_le {x p : Matrix n n ℂ} (hx : x.IsHermitian)
    (hp : p.IsHermitian) (hp' : p * p = p) {s : ℝ} (hs : s ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3)) :
    hilbertSchmidtSq (cfc ((Set.Ici s).indicator 1) x - p) ≤ 9 * hilbertSchmidtSq (x - p) := by
  have he (z : Matrix n n ℂ) (hz : z.IsHermitian) :
      z = (hz.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hz.eigenvalues i : ℝ) : ℂ)) *
        star (hz.eigenvectorUnitary : Matrix n n ℂ) := by
    conv_lhs => rw [hz.spectral_theorem]
    rfl
  have hU := hx.eigenvectorUnitary.2
  have hV := hp.eigenvectorUnitary.2
  conv_lhs => rw [cfc_eq_conj hx, he p hp, hilbertSchmidtSq_conj_sub_conj hU hV,
    hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal]
  conv_rhs => rw [he x hx, he p hp, hilbertSchmidtSq_conj_sub_conj hU hV,
    hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [normSq_ofReal_sub_ofReal, normSq_ofReal_sub_ofReal, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (indicator_sq_le hs (eigenvalues_eq_zero_or_one hp hp' j))
    (Complex.normSq_nonneg _)

theorem cut_projection (x : Matrix n n ℂ) (s : ℝ) :
    let f := cfc ((Set.Ici s).indicator 1) x
    star f = f ∧ f * f = f := by
  refine ⟨cfc_predicate ((Set.Ici s).indicator (1 : ℝ → ℝ)) x, cfc_mul_self_of_idempotent ?_⟩
  intro t
  rw [indicator_Ici_apply]
  split <;> simp

end B0191.Spectral
