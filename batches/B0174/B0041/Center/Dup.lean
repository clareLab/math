module

public import B0041.Center.Coords

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} {s : Fin d → Equiv.Perm X}

theorem six_c0B_le_kRho (d : ℕ) : 6 * c0B d ≤ kRho d := by
  unfold kRho
  omega

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)

theorem nrm_le_three_of_mem_coords {z : Fin d → ℤ} (hz : z ∈ coords s x r) :
    nrm z ≤ 3 * c0B d * r :=
  (nrm_le_of_mem_coords hz).trans (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num))

include hx

omit [NeZero d] in
theorem orbitMap_eq_of_nrm {z z' : Fin d → ℤ} (hz : nrm z ≤ 3 * c0B d * r)
    (hz' : nrm z' ≤ 3 * c0B d * r) : orbitMap s x z = orbitMap s x z' ↔ z - z' ∈ latC s x r := by
  have h6 := six_c0B_le_kRho d
  refine orbitMap_eq_iff_mem_lat s (defectFree_orbitRadius hx) ?_ ?_
  · calc 2 * nrm z ≤ 2 * (3 * c0B d * r) := Nat.mul_le_mul_left _ hz
      _ = 6 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ h6
  · calc 2 * nrm z' ≤ 2 * (3 * c0B d * r) := Nat.mul_le_mul_left _ hz'
      _ = 6 * c0B d * r := by ring
      _ ≤ kRho d * r := Nat.mul_le_mul_right _ h6

include hr

theorem dup_witness {z z' : Fin d → ℤ} (hz : z ∈ coords s x r) (hz' : z' ∈ coords s x r)
    (he : orbitMap s x z = orbitMap s x z') (hne : z ≠ z') :
    piC s x r z ≠ piC s x r z' ∧ ∃ v ∈ repOf (latC s x r) r (2 * c0B d * r),
      piC s x r v = piC s x r z' - piC s x r z ∧
        redS (latC s x r) (levC s x r) (z + v) = z' := by
  classical
  have h := isSection_latC (s := s) x r
  have hl : z' - z ∈ latC s x r :=
    (orbitMap_eq_of_nrm hx (nrm_le_three_of_mem_coords hz')
        (nrm_le_three_of_mem_coords hz)).1 he.symm
  have hn : nrm (z' - z) ≤ 2 * c0B d * r := by
    have := nrm_sub_le z' z
    have a := nrm_le_of_mem_coords hz
    have b := nrm_le_of_mem_coords hz'
    linarith
  obtain ⟨v, hv, hvH⟩ := (repOf_spec (latC s x r) hr (2 * c0B d * r)).2.2 (z' - z)
    (mem_filter.2 ⟨mem_box.2 hn, hl⟩)
  refine ⟨fun hp => hne ?_, v, hv, ?_, ?_⟩
  · have h0 : piC s x r (z' - z) = 0 := by rw [piC_sub, hp, sub_self]
    have hH := (piC_eq_zero_iff hl).1 h0
    exact h.uniq z z' (mem_coords_iff.1 hz).1 (mem_coords_iff.1 hz').1 hH
  · rw [← piC_sub, piC_congr hvH]
  · rw [← h.red_eq_self (mem_coords_iff.1 hz').1]
    apply h.red_congr
    have e : z + v - z' = -((z' - z) - v) := by abel
    rw [e]
    exact (chainGroup _ _).neg_mem hvH

theorem injOn_uniqueCoords : Set.InjOn (orbitMap s x) ↑(uniqueCoords s x r) := by
  classical
  intro z hz z' hz' he
  by_contra hne
  obtain ⟨hzQ, hzD⟩ := mem_filter.1 (mem_coe.1 hz)
  obtain ⟨hz'Q, hz'D⟩ := mem_filter.1 (mem_coe.1 hz')
  obtain ⟨hpne, v, hv, hpv, hred⟩ := dup_witness hx hr hzQ hz'Q he hne
  obtain ⟨-, v', hv', hpv', hred'⟩ := dup_witness hx hr hz'Q hzQ he.symm (Ne.symm hne)
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · exact hzD ⟨v, mem_filter.2 ⟨hv, by rw [hpv]; exact sub_pos.2 hlt⟩, by rw [hred]; exact hz'Q⟩
  · exact hz'D ⟨v', mem_filter.2 ⟨hv', by rw [hpv']; exact sub_pos.2 hgt⟩,
      by rw [hred']; exact hzQ⟩

theorem image_uniqueCoords [DecidableEq X] :
    (uniqueCoords s x r).image (orbitMap s x) = region s x r := by
  classical
  apply Subset.antisymm
  · exact image_subset_image (filter_subset _ _)
  · intro p hp
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hp
    set F := (coords s x r).filter fun z => orbitMap s x z = orbitMap s x z0 with hF
    have hFne : F.Nonempty := ⟨z0, mem_filter.2 ⟨hz0, rfl⟩⟩
    obtain ⟨z, hzF, hmax⟩ := exists_max_image F (piC s x r) hFne
    obtain ⟨hzQ, hzc⟩ := mem_filter.1 hzF
    refine mem_image.2 ⟨z, mem_filter.2 ⟨hzQ, ?_⟩, hzc⟩
    rintro ⟨v, hv, hvQ⟩
    obtain ⟨hvR, hvpos⟩ := mem_filter.1 hv
    have hvB := mem_filter.1 ((repOf_spec (latC s x r) hr (2 * c0B d * r)).1 hvR)
    have hvn : nrm v ≤ 2 * c0B d * r := mem_box.1 hvB.1
    have h := isSection_latC (s := s) x r
    have hsub := h.red_sub (z + v)
    have hzn := nrm_le_of_mem_coords hzQ
    have hzv : nrm (z + v) ≤ 3 * c0B d * r := by
      have := nrm_add_le z v
      linarith
    have e1 : orbitMap s x (redS (latC s x r) (levC s x r) (z + v)) = orbitMap s x (z + v) :=
      (orbitMap_eq_of_nrm hx (nrm_le_three_of_mem_coords hvQ) hzv).2 hsub.1
    have e2 : orbitMap s x (z + v) = orbitMap s x z :=
      (orbitMap_eq_of_nrm hx hzv (nrm_le_three_of_mem_coords hzQ)).2 (by
        rw [add_sub_cancel_left]
        exact hvB.2)
    have hz'F : redS (latC s x r) (levC s x r) (z + v) ∈ F :=
      mem_filter.2 ⟨hvQ, (e1.trans e2).trans hzc⟩
    have hle := hmax _ hz'F
    rw [piC_congr hsub, piC_add] at hle
    exact absurd hle (not_le.2 (lt_add_of_pos_right _ hvpos))

end Center

end B0041
