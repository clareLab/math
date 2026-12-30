module

public import B0194.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public noncomputable section

namespace B0194

open Matrix Equiv

variable {n : ℕ} (σ τ : Perm (Fin n))

theorem permMatrix_unitary : permMatrixHom (R := ℂ) σ ∈ unitaryGroup (Fin n) ℂ := by
  have he : star (permMatrixHom (R := ℂ) σ) = permMatrixHom (R := ℂ) σ⁻¹ := by
    simp [star_eq_conjTranspose]
  exact ⟨by rw [he, ← map_mul, inv_mul_cancel, map_one],
    by rw [he, ← map_mul, mul_inv_cancel, map_one]⟩

theorem permMatrix_rank_sub :
    (permMatrixHom (R := ℂ) σ - permMatrixHom τ).rank ≤
      (Finset.univ.filter fun i => σ i ≠ τ i).card := by
  rw [← rank_transpose, transpose_sub, permMatrixHom_apply, permMatrixHom_apply,
    transpose_permMatrix, transpose_permMatrix, inv_inv, inv_inv]
  apply rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  have he : σ i = τ i := by simpa using hi
  funext j
  simp [row, PEquiv.toMatrix_apply, he]

theorem permMatrix_norm_trace :
    ‖(permMatrixHom (R := ℂ) σ).trace‖ =
      ((Finset.univ.filter fun i => σ i = i).card : ℝ) := by
  rw [permMatrixHom_apply, ← transpose_permMatrix, trace_transpose]
  have he : (σ.permMatrix ℂ).trace =
      ((Finset.univ.filter fun i => σ i = i).card : ℂ) := by
    simp [trace, diag, PEquiv.toMatrix_apply]
  rw [he, Complex.norm_natCast]

theorem hammingDistance_triangle (ρ : Perm (Fin n)) :
    hammingDistance σ ρ ≤ hammingDistance σ τ + hammingDistance τ ρ := by
  unfold hammingDistance
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he : (Finset.univ.filter fun i => σ i ≠ ρ i) ⊆
      (Finset.univ.filter fun i => σ i ≠ τ i) ∪ (Finset.univ.filter fun i => τ i ≠ ρ i) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact or_iff_not_imp_left.mpr fun h e => hi ((not_not.mp h).trans e)
  exact_mod_cast (Finset.card_le_card he).trans (Finset.card_union_le _ _)

theorem IsSofic.permutation_approximation {G : Type*} [Group G] (h : IsSofic G) :
    ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ (d : ℕ) (q : G → Perm (Fin d)), 0 < d ∧
      q 1 = 1 ∧ (∀ g ∈ S, ∀ u ∈ S, ((permMatrixHom (R := ℂ) (q (g * u)) -
        permMatrixHom (q g) * permMatrixHom (q u)).rank : ℝ) ≤ ε * d) ∧
      ∀ g ∈ S, g ≠ 1 → ‖(permMatrixHom (R := ℂ) (q g)).trace‖ ≤ ε * d := by
  classical
  intro S ε hε
  obtain ⟨d, p, hd, hm, ht⟩ := h (insert 1 S) (ε / 2) (by positivity)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let q : G → Perm (Fin d) := fun g => if g = 1 then 1 else p g
  have hq : q 1 = 1 := ite_eq_left rfl
  have hq' (g : G) : hammingDistance (q g) (p g) ≤ ε / 2 := by
    by_cases hg : g = 1
    · subst g
      have hh := hm 1 (by simp) 1 (by simp)
      simpa [hq, hammingDistance, Perm.mul_apply] using hh
    · simp [q, hg, hammingDistance]
      positivity
  refine ⟨d, q, hd, hq, ?_, ?_⟩
  · intro g hg u hu
    rw [← map_mul]
    refine le_trans (Nat.cast_le.mpr (permMatrix_rank_sub _ _)) ((div_le_iff₀ hd').mp ?_)
    change hammingDistance (q (g * u)) (q g * q u) ≤ ε
    by_cases eg : g = 1
    · subst g
      simp [hq, hammingDistance, hε.le]
    by_cases eu : u = 1
    · subst u
      simp [hq, hammingDistance, hε.le]
    rw [show q g = p g from ite_eq_right eg, show q u = p u from ite_eq_right eu]
    exact (hammingDistance_triangle _ (p (g * u)) _).trans
      ((add_le_add (hq' _) (hm g (by simp [hg]) u (by simp [hu]))).trans_eq (add_halves ε))
  · intro g hg hne
    rw [show q g = p g from ite_eq_right hne, permMatrix_norm_trace]
    have hl := ht g (by simp [hg]) hne
    simp only [hammingDistance, Perm.one_apply] at hl
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => p g i = i)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
    rw [Nat.cast_add] at hc'
    simp only [ne_eq] at hl
    linarith! only [hc', (le_div_iff₀ hd').mp hl, mul_pos hε hd']

theorem IsSofic.unitary {G : Type*} [Group G] (h : IsSofic G) :
    HasUnitaryRankApproximations G := by
  intro S ε hε
  obtain ⟨d, q, hd, hq, hm, ht⟩ := h.permutation_approximation S ε hε
  exact ⟨d, fun g => permMatrixHom (q g), hd, by simp only [hq, map_one],
    fun _ => permMatrix_unitary _, hm, ht⟩

end B0194
