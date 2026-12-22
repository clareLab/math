module

public import B0033.Analysis.Graph

@[expose] public section

namespace B0033

open Matrix

noncomputable section

variable {n r N : ℕ}

def periodize (N : ℕ) (f : ℕ → Mat n) (x : ZMod N) : Mat n :=
  f x.val - ((x.val : ℂ) / N) • f N

theorem rank_sub_le (A B : Mat n) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (rank_add_le A (-B)).trans (by rw [rank_neg])

theorem periodize_defect [NeZero N] (f : ℕ → Mat n)
    (hdef : ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r) (x y : ZMod N) :
    (periodize N f (x + y) - periodize N f x - periodize N f y).rank ≤ 2 * r := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases lt_or_ge (x.val + y.val) N with h | h
  · have e : periodize N f (x + y) - periodize N f x - periodize N f y =
        f (x.val + y.val) - f x.val - f y.val := by
      unfold periodize
      rw [ZMod.val_add_of_lt h]
      push_cast
      rw [add_div, add_smul]
      abel
    rw [e]
    exact (hdef _ _ hx.le hy.le).trans (by omega)
  · have hs : x.val + y.val - N + N = x.val + y.val := Nat.sub_add_cancel h
    have hc : ((x.val + y.val - N : ℕ) : ℂ) / N = (x.val : ℂ) / N + (y.val : ℂ) / N - 1 := by
      rw [Nat.cast_sub h]
      push_cast
      field_simp
    have e : periodize N f (x + y) - periodize N f x - periodize N f y =
        -(f (x.val + y.val) - f (x.val + y.val - N) - f N) +
          (f (x.val + y.val) - f x.val - f y.val) := by
      unfold periodize
      rw [ZMod.val_add_of_le h, hc]
      module
    rw [e]
    have h1 := hdef (x.val + y.val - N) N (by omega) le_rfl
    rw [hs] at h1
    have h2 := hdef _ _ hx.le hy.le
    calc _ ≤ (-(f (x.val + y.val) - f (x.val + y.val - N) - f N)).rank +
          (f (x.val + y.val) - f x.val - f y.val).rank := rank_add_le _ _
      _ ≤ 2 * r := by rw [rank_neg]; omega

theorem periodize_one (hN : 2 ≤ N) (f : ℕ → Mat n) (h1 : f 1 = 0) :
    periodize N f 1 = -((N : ℂ)⁻¹ • f N) := by
  have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  unfold periodize
  rw [hv, h1]
  simp

theorem rank_periodize_one (hN : 2 ≤ N) (f : ℕ → Mat n) (h1 : f 1 = 0) (hfN : IsUnit (f N)) :
    (periodize N f 1).rank = n := by
  have hc : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [periodize_one hN f h1, rank_neg, rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc), rank_of_isUnit _ hfN, Fintype.card_fin]

theorem rank_periodize_succ [NeZero N] (hN : 2 ≤ N) (f : ℕ → Mat n) (h1 : f 1 = 0)
    (hfN : IsUnit (f N)) (hdef : ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r)
    (x : ZMod N) : n ≤ (periodize N f (x + 1) - periodize N f x).rank + 2 * r := by
  have e : periodize N f 1 = (periodize N f (x + 1) - periodize N f x) -
      (periodize N f (x + 1) - periodize N f x - periodize N f 1) := by abel
  have h := rank_sub_le (periodize N f (x + 1) - periodize N f x)
    (periodize N f (x + 1) - periodize N f x - periodize N f 1)
  rw [← e, rank_periodize_one hN f h1 hfN] at h
  have h2 := periodize_defect f hdef x 1
  omega

theorem exists_unit_perturb (D : Mat n) : ∃ Γ : Mat n, Γ.rank + D.rank ≤ n ∧ IsUnit (D + Γ) := by
  classical
  set f := D.mulVecLin with hf
  obtain ⟨K', hK⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨R', hR⟩ := (LinearMap.range f).exists_isCompl
  have h1 : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) = n := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have h2 : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ R' = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hR, Module.finrank_fin_fun]
  have h3 : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ R' := by omega
  let e := LinearEquiv.ofFinrankEq _ _ h3
  let p := (LinearMap.ker f).projectionOnto K' hK
  let g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := R'.subtype ∘ₗ e.toLinearMap ∘ₗ p
  have hg : (LinearMap.toMatrix' g).mulVecLin = g := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hrD : D.rank = Module.finrank ℂ (LinearMap.range f) := rfl
  refine ⟨LinearMap.toMatrix' g, ?_, ?_⟩
  · have hr : (LinearMap.toMatrix' g).rank ≤ Module.finrank ℂ R' := by
      unfold Matrix.rank
      rw [hg]
      apply Submodule.finrank_mono
      exact (LinearMap.range_comp_le_range _ _).trans (by rw [Submodule.range_subtype])
    omega
  · rw [← mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, Matrix.mulVecLin_add, hg, ← hf,
      ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.add_apply] at hv
    have hgR : g v ∈ R' := by simp [g]
    have hfv : f v = 0 := by
      have hmem : f v ∈ R' := by
        rw [eq_neg_of_add_eq_zero_left hv]
        exact R'.neg_mem hgR
      exact Submodule.disjoint_def.mp hR.disjoint _ (LinearMap.mem_range_self f v) hmem
    have hgv : g v = 0 := by rw [hfv, zero_add] at hv; exact hv
    have hpv : p v = 0 := by
      have h0 : e (p v) = 0 := by
        have := hgv
        simp only [g, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearEquiv.coe_coe] at this
        exact Submodule.coe_eq_zero.mp this
      exact e.map_eq_zero_iff.mp h0
    have hvK' : v ∈ K' := by
      rw [← Submodule.ker_projectionOnto hK]
      exact hpv
    exact Submodule.disjoint_def.mp hK.disjoint v hfv hvK'

theorem rank_conj (g₁ g₂ : GL (Fin n) ℂ) (X : Mat n) :
    ((g₂ : Mat n) * X * ((g₁⁻¹ : GL (Fin n) ℂ) : Mat n)).rank = X.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (g₁⁻¹).isUnit),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp g₂.isUnit)]

end

end B0033
