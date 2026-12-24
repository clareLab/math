module

public import B0033.Reduction.Normalize
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0033

noncomputable section

universe u v w

variable {k : Type u} [Field k] {L : Type v} {M : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

theorem exists_matrix_model {r : ℕ} (h : ℤ → L →ₗ[k] M) (h1 : h 1 = 0)
    (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) (N : ℕ) {n : ℕ} (hn : (h N).rank = n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) k, f 1 = 0 ∧ IsUnit (f N) ∧
      ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r := by
  classical
  set R := LinearMap.range (h N) with hRdef
  have hR : Module.rank k R = n := hn
  have : Module.Finite k R := Module.finite_of_rank_eq_nat hR
  have hRn : Module.finrank k R = n := Module.finrank_eq_of_rank_eq hR
  obtain ⟨L', hL'⟩ := (LinearMap.ker (h N)).exists_isCompl
  obtain ⟨M', hM'⟩ := R.exists_isCompl
  let π : M →ₗ[k] R := R.projectionOnto M' hM'
  let φ : ℤ → L' →ₗ[k] R := fun a => π ∘ₗ h a ∘ₗ L'.subtype
  let e : L' ≃ₗ[k] R :=
    (Submodule.quotientEquivOfIsCompl _ _ hL').symm.trans (h N).quotKerEquivRange
  have he : ∀ x : L', φ N x = e x := by
    intro x
    have h2 : (e x : M) = h N x := by
      simp only [e, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
      rfl
    apply Subtype.ext
    rw [h2]
    show ((R.projectionOnto M' hM') (h N x) : M) = h N x
    rw [Submodule.projectionOnto_apply_of_mem_left hM' (LinearMap.mem_range_self _ _)]
  let bR : Module.Basis (Fin n) k R := Module.finBasisOfFinrankEq k R hRn
  let bL : Module.Basis (Fin n) k L' := bR.map e.symm
  refine ⟨fun a => LinearMap.toMatrix bL bR (φ a), ?_, ?_, ?_⟩
  · show LinearMap.toMatrix bL bR (φ ((1 : ℕ) : ℤ)) = 0
    have h0 : φ ((1 : ℕ) : ℤ) = 0 := by
      simp only [φ, Nat.cast_one, h1, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [h0, map_zero]
  · have hN1 : LinearMap.toMatrix bL bR (φ N) = 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, he, LinearEquiv.apply_symm_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    show IsUnit (LinearMap.toMatrix bL bR (φ N))
    rw [hN1]
    exact isUnit_one
  · intro a b _ _
    show (LinearMap.toMatrix bL bR (φ ((a + b : ℕ) : ℤ)) - LinearMap.toMatrix bL bR (φ a) -
      LinearMap.toMatrix bL bR (φ b)).rank ≤ r
    rw [← map_sub, ← map_sub]
    have hφ : φ ((a + b : ℕ) : ℤ) - φ a - φ b = π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype := by
      simp only [φ, Nat.cast_add, LinearMap.comp_sub, LinearMap.sub_comp]
    rw [hφ, Matrix.rank_eq_finrank_range_toLin _ bR bL, Matrix.toLin_toMatrix]
    have hle : LinearMap.rank (π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype) ≤ r :=
      ((LinearMap.rank_comp_le_right _ π).trans (LinearMap.rank_comp_le_left _ _)).trans
        (hd a b)
    unfold LinearMap.rank at hle
    rw [← Module.finrank_eq_rank] at hle
    exact_mod_cast hle

end

end B0033
