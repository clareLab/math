module

public import B0174.Cocycle.Tile

@[expose] public section

namespace B0174

open Finset B0041 Classical

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} (t : Fin r → Equiv.Perm X)
  (ht : ∀ i j, t i * t j = t j * t i) {θ η' : ℝ} (b : X)
  (T : TilingData r (stabilizerLattice t ht b) θ η')

def orbitFiber : Finset X := univ.filter fun x => orbitBase t ht x = b

theorem mem_orbitFiber (x : X) : x ∈ orbitFiber t ht b ↔ orbitBase t ht x = b := by
  simp [orbitFiber]

theorem sameOrbit_of_mem {x : X} (hx : x ∈ orbitFiber t ht b) : SameOrbit t ht b x := by
  rw [← (mem_orbitFiber t ht b x).mp hx]
  exact sameOrbit_orbitBase t ht x

omit [Fintype X] [DecidableEq X] in
theorem exists_nonzero_step (k : Fin T.p) : ∃ i, T.φ k (Pi.single i 1) ≠ 0 := by
  obtain ⟨z, _, hz⟩ := T.φ_surj fun _ => 1
  by_contra! h
  have he : z = ∑ i, z i • (Pi.single i 1 : Fin r → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h0 : T.φ k z = 0 := by
    conv_lhs => rw [he]
    simp only [map_sum, map_zsmul, h, smul_zero, sum_const_zero]
  simpa [h0] using hz k

theorem card_near_boundary (hθ : θ ≤ 1 / 8) (k : Fin T.p) :
    (((orbitFiber t ht b).filter fun x =>
      ∃ n : ℤ, |T.φ k (liftPoint t ht b T x) - n| ≤ θ).card : ℝ) ≤
        24 * θ * (orbitFiber t ht b).card := by
  obtain ⟨i, hi⟩ := exists_nonzero_step t ht b T k
  have hmap : ∀ x ∈ orbitFiber t ht b, t i x ∈ orbitFiber t ht b := by
    simp [mem_orbitFiber, orbitBase_apply]
  have hsmall := T.φ_small k (Pi.single i 1) ((nrm_single_le i 1).trans (by simp))
  refine card_near_int_le _ (t i) hmap (t i).injective.injOn
    (fun x => T.φ k (liftPoint t ht b T x)) _ _ hi hsmall hθ ?_
  intro x hx
  have he := (liftPoint_spec t ht b T x (sameOrbit_of_mem t ht b hx)).2
  have he' := (liftPoint_spec t ht b T _ (sameOrbit_of_mem t ht b (hmap x hx))).2
  have hm := sub_mem_of_latticeAction_eq t ht b
    (he'.trans (show t i x = latticeAction t ht (liftPoint t ht b T x + Pi.single i 1) b by
      rw [latticeAction_add_single_apply, he]))
  obtain ⟨n, hn⟩ := T.φ_int _ hm k
  rw [map_sub, map_add] at hn
  exact ⟨n, by linarith⟩

theorem kept_of_not_near (x : X) (hx : x ∈ orbitFiber t ht b)
    (h : ∀ k (n : ℤ), θ < |T.φ k (liftPoint t ht b T x) - n|) :
    IsKept t ht b T x := by
  intro d hd k
  let z := liftPoint t ht b T x
  have h0 : 0 ≤ T.φ k z ∧ T.φ k z < 1 :=
    (liftPoint_spec t ht b T x (sameOrbit_of_mem t ht b hx)).1 k
  have h1 : θ < T.φ k z := by
    simpa [Int.cast_zero, abs_of_nonneg h0.1, z] using h k 0
  have h2 : θ < -(T.φ k z - 1) := by
    have hh : θ < |T.φ k z - 1| := by simpa [z] using h k 1
    rwa [abs_of_neg (sub_neg.mpr h0.2)] at hh
  have h3 : |T.φ k (d - T.red z)| ≤ θ := T.φ_small _ _ ((nrm_sub_le _ _).trans
    ((Nat.add_le_add (T.D_nrm d hd) (T.D_nrm _ (T.red_mem z))).trans (by omega)))
  rw [map_sub, abs_le] at h3
  have he : T.φ k z = T.φ k (T.red z) + T.φ k (tileCorner t ht b T x) := by
    conv_lhs => rw [T.decomp z]
    rw [map_add, map_add, map_sum]
    simp only [map_zsmul, T.φ_gH, smul_zero, sum_const_zero, add_zero]
    rfl
  rw [map_add]
  constructor <;> linarith

theorem card_not_kept (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) :
    (((orbitFiber t ht b).filter fun x => ¬ IsKept t ht b T x).card : ℝ) ≤
      r * (24 * θ) * (orbitFiber t ht b).card := by
  let S := orbitFiber t ht b
  let U := fun k => S.filter fun x =>
    ∃ n : ℤ, |T.φ k (liftPoint t ht b T x) - n| ≤ θ
  have sub : (S.filter fun x => ¬ IsKept t ht b T x) ⊆ univ.biUnion U := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    by_contra h
    exact hn (kept_of_not_near t ht b T x hx fun k n => lt_of_not_ge fun he =>
      h (mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨hx, n, he⟩⟩))
  calc
    _ ≤ ((∑ k, (U k).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _k : Fin T.p, 24 * θ * S.card := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun k _ => card_near_boundary t ht b T hθ k
    _ = T.p * (24 * θ) * S.card := by simp [mul_assoc]
    _ ≤ _ := by
      have hp : (T.p : ℝ) ≤ r := by exact_mod_cast T.p_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
        (Nat.cast_nonneg _)

end

end B0174
