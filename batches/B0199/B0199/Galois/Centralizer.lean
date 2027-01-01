module

public import B0199.Galois.TensorD

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Matrix

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

def columnInsert (c : Fin (p - 1)) : SpaceP p m →ₗ[ℚ_[p]] SpaceP p (m * (p - 1)) :=
  (tensorColumns p m).symm.toLinearMap ∘ₗ LinearMap.single ℚ_[p] (fun _ => SpaceP p m) c

def columnProj (c : Fin (p - 1)) : SpaceP p (m * (p - 1)) →ₗ[ℚ_[p]] SpaceP p m :=
  LinearMap.proj c ∘ₗ (tensorColumns p m).toLinearMap

theorem tensorColumns_columnInsert (c : Fin (p - 1)) (y : SpaceP p m) :
    tensorColumns p m (columnInsert p c y) = Pi.single c y := by
  simp [columnInsert]

theorem columnProj_apply (c : Fin (p - 1)) (x : SpaceP p (m * (p - 1))) :
    columnProj p c x = tensorColumns p m x c := rfl

theorem sum_columnInsert (x : SpaceP p (m * (p - 1))) :
    ∑ c, columnInsert p c (columnProj p c x) = x := by
  apply (tensorColumns p m).injective
  rw [map_sum]
  simp only [tensorColumns_columnInsert, columnProj_apply]
  exact Finset.univ_sum_single _

theorem tensorMap_columnInsert (f : Module.End ℚ_[p] (SpaceP p m)) (c : Fin (p - 1))
    (y : SpaceP p m) : tensorMap p f (columnInsert p c y) = columnInsert p c (f y) := by
  apply (tensorColumns p m).injective
  rw [tensorColumns_tensorMap, tensorColumns_columnInsert, tensorColumns_columnInsert]
  funext j
  by_cases h : j = c
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

theorem columnProj_tensorMap (f : Module.End ℚ_[p] (SpaceP p m)) (c : Fin (p - 1))
    (x : SpaceP p (m * (p - 1))) : columnProj p c (tensorMap p f x) = f (columnProj p c x) := by
  rw [columnProj_apply, columnProj_apply, tensorColumns_tensorMap]

theorem companionP_pow_apply_zero (k : ℕ) (hk : k < p - 1) (j : Fin (p - 1)) :
    (companionP p ^ k) j ⟨0, sub_one_pos p⟩ = if j = ⟨k, hk⟩ then 1 else 0 := by
  have h := congrFun (companionP_pow_mulVec p k hk) j
  rw [mulVec_single_one, col_apply] at h
  rw [h, Pi.single_apply]

theorem zetaOp_pow_columnInsert (k : Fin (p - 1)) (y : SpaceP p m) :
    (zetaOp p m ^ (k : ℕ)) (columnInsert p ⟨0, sub_one_pos p⟩ y) = columnInsert p k y := by
  apply (tensorColumns p m).injective
  rw [zetaOp_pow, tensorColumns_coefficientMap, tensorColumns_columnInsert,
    tensorColumns_columnInsert]
  funext j
  rw [Finset.sum_eq_single ⟨0, sub_one_pos p⟩]
  · rw [Pi.single_eq_same, companionP_pow_apply_zero p k k.2 j]
    by_cases h : j = k
    · subst h
      simp
    · have h' : j ≠ ⟨(k : ℕ), k.2⟩ := h
      simp [h']
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem commute_zetaOp_pow {E : Module.End ℚ_[p] (SpaceP p (m * (p - 1)))}
    (hE : ∀ x, E (zetaOp p m x) = zetaOp p m (E x)) (k : ℕ) (x : SpaceP p (m * (p - 1))) :
    E ((zetaOp p m ^ k) x) = (zetaOp p m ^ k) (E x) :=
  pow_intertwine p hE k x

def centralizerCoefficient (E : Module.End ℚ_[p] (SpaceP p (m * (p - 1)))) (k : Fin (p - 1)) :
    Module.End ℚ_[p] (SpaceP p m) :=
  columnProj p k ∘ₗ E ∘ₗ columnInsert p ⟨0, sub_one_pos p⟩

theorem eq_sum_of_commute_zetaOp (E : Module.End ℚ_[p] (SpaceP p (m * (p - 1))))
    (hE : ∀ x, E (zetaOp p m x) = zetaOp p m (E x)) :
    E = ∑ k, tensorMap p (centralizerCoefficient p E k) * zetaOp p m ^ (k : ℕ) := by
  set R := ∑ k, tensorMap p (centralizerCoefficient p E k) * zetaOp p m ^ (k : ℕ) with hR
  have hRZ : ∀ x, R (zetaOp p m x) = zetaOp p m (R x) := by
    intro x
    rw [hR, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, zetaOp_tensorMap, ← mul_apply_eq_comp
      (zetaOp p m ^ (k : ℕ)), ← pow_succ, pow_succ']
    rfl
  have h0 : ∀ y, E (columnInsert p ⟨0, sub_one_pos p⟩ y) =
      R (columnInsert p ⟨0, sub_one_pos p⟩ y) := by
    intro y
    rw [hR, LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, zetaOp_pow_columnInsert, tensorMap_columnInsert,
      centralizerCoefficient, LinearMap.coe_comp, Function.comp_apply]
    exact (sum_columnInsert p _).symm
  refine LinearMap.ext fun x => ?_
  rw [← sum_columnInsert p x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← zetaOp_pow_columnInsert p c, commute_zetaOp_pow p hE, commute_zetaOp_pow p hRZ, h0]

theorem centralizerCoefficient_commute {G : Type} [Group G]
    (ρ : Representation ℚ_[p] G (SpaceP p m)) (E : Module.End ℚ_[p] (SpaceP p (m * (p - 1))))
    (hE : ∀ g x, E (tensorD p ρ g x) = tensorD p ρ g (E x)) (k : Fin (p - 1)) (g : G) :
    centralizerCoefficient p E k * ρ g = ρ g * centralizerCoefficient p E k := by
  refine LinearMap.ext fun y => ?_
  simp only [mul_apply_eq_comp, centralizerCoefficient, LinearMap.coe_comp, Function.comp_apply]
  rw [← tensorMap_columnInsert, ← tensorD_apply, hE, tensorD_apply, columnProj_tensorMap]

end B0199.Cyclic
