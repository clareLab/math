module

public import B0191.Thompson.Half

@[expose] public section

namespace B0191

open Statements

noncomputable section

theorem thompsonV_le_of {Q : Subgroup (Equiv.Perm (ℕ → Bool))}
    (h0 : ∀ g ∈ thompsonV, prefixEmbedding [false] g ∈ Q)
    (h1 : ∀ g ∈ thompsonV, prefixEmbedding [true] g ∈ Q) (hR : rotation ∈ Q) :
    thompsonV ≤ Q := by
  have hV : ∀ a b, cylinderSwap a b ∈ thompsonV := cylinderSwap_mem
  have e1 : rotation * prefixEmbedding [false] (cylinderSwap [false, false] [true]) *
      rotation⁻¹ = cylinderSwap [false, false] [true, false] := by
    rw [prefixEmbedding_cylinderSwap]
    exact conj_cylinderSwap (by decide) (by decide) (replacesPrefix_rotation_00.append [false])
      replacesPrefix_rotation_01
  have e2 : rotation⁻¹ * prefixEmbedding [true] (cylinderSwap [false] [true, true]) *
      rotation⁻¹⁻¹ = cylinderSwap [false, true] [true, true] := by
    rw [prefixEmbedding_cylinderSwap]
    exact conj_cylinderSwap (by decide) (by decide) replacesPrefix_rotation_01.inv
      (replacesPrefix_rotation_1.append [true]).inv
  have e3 : cylinderSwap [false, false] [true, false] * cylinderSwap [false, true] [true, true] =
      halfSwap := by
    apply eq_cylinderSwap (by decide)
    · refine replacesPrefix_of_halves ?_ ?_
      · exact (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide)).mul
          (replacesPrefix_cylinderSwap_left (by decide))
      · exact (replacesPrefix_cylinderSwap_left (by decide)).mul
          (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide))
    · refine replacesPrefix_of_halves ?_ ?_
      · exact (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide)).mul
          (replacesPrefix_cylinderSwap_right (by decide))
      · exact (replacesPrefix_cylinderSwap_right (by decide)).mul
          (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide))
    · intro x hx0 hx1
      exfalso
      rw [inCylinder_single_iff] at hx0 hx1
      cases hx : x 0
      · exact hx0 hx
      · exact hx1 hx
  have e4 : halfSwap * cylinderSwap [false] [true, false] * halfSwap⁻¹ =
      cylinderSwap [false, false] [true] := by
    rw [cylinderSwap_comm [false, false]]
    exact conj_cylinderSwap (by decide) (by decide) replacesPrefix_halfSwap_false
      (replacesPrefix_halfSwap_true.append [false])
  have e5 : rotation * prefixEmbedding [false] halfSwap * rotation⁻¹ =
      cylinderSwap [false] [true, false] := by
    rw [halfSwap, prefixEmbedding_cylinderSwap]
    exact conj_cylinderSwap (by decide) (by decide) replacesPrefix_rotation_00
      replacesPrefix_rotation_01
  have hconj : ∀ {g h}, g ∈ Q → h ∈ Q → h * g * h⁻¹ ∈ Q := fun hg hh =>
    Q.mul_mem (Q.mul_mem hh hg) (Q.inv_mem hh)
  have hX : halfSwap ∈ Q := by
    rw [← e3, ← e1, ← e2]
    exact Q.mul_mem (hconj (h0 _ (hV _ _)) hR) (hconj (h1 _ (hV _ _)) (Q.inv_mem hR))
  have h010 : cylinderSwap [false] [true, false] ∈ Q := by
    rw [← e5]
    exact hconj (h0 _ (hV _ _)) hR
  have hbase : ∀ t ∈ baseSwapPairs, cylinderSwap t.1 t.2 ∈ Q := by
    intro t ht
    simp only [baseSwapPairs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact hX
    · rw [← e4]
      exact hconj h010 hX
    · have := h1 _ (hV [false] [true])
      rwa [prefixEmbedding_cylinderSwap] at this
    · exact h010
    · rw [← e1]
      exact hconj (h0 _ (hV _ _)) hR
  rw [thompsonV_eq_closure, Subgroup.closure_le]
  intro σ hσ
  classical
  simp only [generatorSet, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
    List.mem_map] at hσ
  obtain ⟨p, hp, t, ht, rfl⟩ := hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [prefixEmbedding_nil]
    exact hbase t ht
  · exact h0 _ (hV _ _)
  · exact h1 _ (hV _ _)

theorem prefixEmbedding_true_mem_conj {g : Equiv.Perm (ℕ → Bool)} :
    halfSwap * prefixEmbedding [false] g * halfSwap⁻¹ = prefixEmbedding [true] g :=
  conj_prefixEmbedding replacesPrefix_halfSwap_false g

theorem thompsonV_le_normalClosure :
    thompsonV ≤ Subgroup.closure {σ | ∃ v ∈ thompsonV, ∃ u ∈ thompsonHalf, σ = v * u * v⁻¹} := by
  set Q := Subgroup.closure {σ | ∃ v ∈ thompsonV, ∃ u ∈ thompsonHalf, σ = v * u * v⁻¹}
  have hU : ∀ v ∈ thompsonV, ∀ u ∈ thompsonHalf, v * u * v⁻¹ ∈ Q :=
    fun v hv u hu => Subgroup.subset_closure ⟨v, hv, u, hu, rfl⟩
  have hXV : halfSwap ∈ thompsonV := cylinderSwap_mem _ _
  have hRV : rotation ∈ thompsonV := by rw [thompsonV_eq_closure]; exact rotation_mem
  have h0 : ∀ g ∈ thompsonV, prefixEmbedding [false] g ∈ Q := by
    intro g hg
    have := hU 1 (Subgroup.one_mem _) _ (prefixEmbedding_false_mem_half hg)
    rwa [one_mul, inv_one, mul_one] at this
  have h1 : ∀ g ∈ thompsonV, prefixEmbedding [true] g ∈ Q := by
    intro g hg
    rw [← prefixEmbedding_true_mem_conj]
    exact hU _ hXV _ (prefixEmbedding_false_mem_half hg)
  have e1 : rotation * prefixEmbedding [false] (cylinderSwap [false, false] [true]) *
      rotation⁻¹ = cylinderSwap [false, false] [true, false] := by
    rw [prefixEmbedding_cylinderSwap]
    exact conj_cylinderSwap (by decide) (by decide) (replacesPrefix_rotation_00.append [false])
      replacesPrefix_rotation_01
  have e2 : (rotation⁻¹ * halfSwap) * prefixEmbedding [false] (cylinderSwap [false] [true, true]) *
      (rotation⁻¹ * halfSwap)⁻¹ = cylinderSwap [false, true] [true, true] := by
    rw [prefixEmbedding_cylinderSwap]
    exact conj_cylinderSwap (by decide) (by decide)
      ((replacesPrefix_halfSwap_false.append [false]).mul replacesPrefix_rotation_01.inv)
      ((replacesPrefix_halfSwap_false.append [true, true]).mul
        (replacesPrefix_rotation_1.append [true]).inv)
  have e3 : cylinderSwap [false, false] [true, false] * cylinderSwap [false, true] [true, true] =
      halfSwap := by
    apply eq_cylinderSwap (by decide)
    · refine replacesPrefix_of_halves ?_ ?_
      · exact (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide)).mul
          (replacesPrefix_cylinderSwap_left (by decide))
      · exact (replacesPrefix_cylinderSwap_left (by decide)).mul
          (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide))
    · refine replacesPrefix_of_halves ?_ ?_
      · exact (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide)).mul
          (replacesPrefix_cylinderSwap_right (by decide))
      · exact (replacesPrefix_cylinderSwap_right (by decide)).mul
          (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide))
    · intro x hx0 hx1
      exfalso
      rw [inCylinder_single_iff] at hx0 hx1
      cases hx : x 0
      · exact hx0 hx
      · exact hx1 hx
  have e6 : (halfSwap * rotation) * prefixEmbedding [false] halfSwap *
      (halfSwap * rotation)⁻¹ = cylinderSwap [false, false] [true] := by
    rw [halfSwap, prefixEmbedding_cylinderSwap, cylinderSwap_comm [false, false]]
    exact conj_cylinderSwap (by decide) (by decide)
      (replacesPrefix_rotation_00.mul replacesPrefix_halfSwap_false)
      (replacesPrefix_rotation_01.mul (replacesPrefix_halfSwap_true.append [false]))
  have hR : rotation ∈ Q := by
    have hX : halfSwap ∈ Q := by
      rw [← e3, ← e1, ← e2]
      exact Q.mul_mem (hU _ hRV _ (prefixEmbedding_false_mem_half (cylinderSwap_mem _ _)))
        (hU _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hRV) hXV) _
          (prefixEmbedding_false_mem_half (cylinderSwap_mem _ _)))
    have h3 : cylinderSwap [true, false] [true, true] ∈ Q := by
      have := h1 _ hXV
      rwa [halfSwap, prefixEmbedding_cylinderSwap] at this
    have h4 : cylinderSwap [false, false] [true] ∈ Q := by
      rw [← e6]
      exact hU _ (Subgroup.mul_mem _ hXV hRV) _ (prefixEmbedding_false_mem_half hXV)
    exact Q.mul_mem h3 (Q.mul_mem hX h4)
  exact thompsonV_le_of h0 h1 hR

end

end B0191
