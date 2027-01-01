module

public import B0199.Moment.Cube.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0199.Cyclic B0199.Moment

variable (D : Datum)

def ballSubmodule : Submodule ℤ_[D.p] (SpaceP D.p D.n) where
  carrier := {x | ∀ i, ‖x i‖ ≤ 1}
  zero_mem' := fun i => by simp
  add_mem' := fun ha hb i =>
    (Padic.nonarchimedean _ _).trans (max_le (ha i) (hb i))
  smul_mem' := fun c a ha i => by
    change ‖c • a i‖ ≤ 1
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul]
    calc ‖(c : ℚ_[D.p])‖ * ‖a i‖ ≤ 1 * 1 := mul_le_mul c.2 (ha i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem lat_eq_of_stable (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (Lat D T : Set (SpaceP D.p D.n)) = T := by
  obtain ⟨⟨M, hM⟩, hρ, hZ⟩ := hT
  let N : Submodule ℤ_[D.p] (SpaceP D.p D.n) :=
    (ballSubmodule D).map ((M : SpaceP D.p D.n →ₗ[ℚ_[D.p]] SpaceP D.p D.n).restrictScalars ℤ_[D.p])
  have hN : (N : Set (SpaceP D.p D.n)) = T := by
    rw [hM]
    rfl
  have hZpow : ∀ (i : ℕ), ∀ x ∈ T, (D.Z ^ i) x ∈ T := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ', mul_apply_eq_comp]
      exact hZ _ (ih x hx)
  apply Set.Subset.antisymm
  · have h : Lat D T ≤ N := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨i, g, x, hx, rfl⟩
      rw [hN]
      exact hZpow i _ (hρ g x hx)
    intro y hy
    have hy' : y ∈ (N : Set (SpaceP D.p D.n)) := h hy
    rwa [hN] at hy'
  · intro x hx
    exact Submodule.subset_span ⟨0, 1, x, hx, by simp⟩

theorem latSub_isZStableLattice (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    B0199.Moment.Algebra.IsZStableLattice D.Z (latSub D T) := by
  have hL := lat_eq_of_stable D T hT
  obtain ⟨⟨M, hM⟩, -, hZ⟩ := hT
  refine ⟨⟨M, ?_⟩, fun x hx => ?_⟩
  · ext x
    change x ∈ (Lat D T : Set (SpaceP D.p D.n)) ↔ _
    rw [hL, hM]
    simp only [Set.mem_image, AddSubgroup.mem_map, B0199.Moment.Algebra.unitBall,
      AddSubgroup.mem_pi, Set.mem_univ, true_implies, Subring.mem_toAddSubgroup,
      PadicInt.mem_subring_iff]
    rfl
  · change D.Z x ∈ (Lat D T : Set (SpaceP D.p D.n))
    change x ∈ (Lat D T : Set (SpaceP D.p D.n)) at hx
    rw [hL] at hx ⊢
    exact hZ x hx

end B0199.Moment.Cube
