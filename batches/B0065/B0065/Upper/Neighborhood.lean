module

public import B0065.Upper.Relators
public import B0065.Upper.Orbit
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {D : ℕ}

def residueBox (o : Fin D → ℕ) (L : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun k => if o k = 0 then Icc (-(L : ℤ)) L else Ico 0 (o k : ℤ)

def boxVolume (o : Fin D → ℕ) (L : ℕ) : ℕ := ∏ k, if o k = 0 then 2 * L + 1 else o k

theorem card_residueBox (o : Fin D → ℕ) (L : ℕ) : (residueBox o L).card = boxVolume o L := by
  rw [residueBox, Fintype.card_piFinset, boxVolume]
  refine prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [Int.card_Icc]
    omega
  · rw [Int.card_Ico]
    omega

theorem residue_mem_residueBox {o : Fin D → ℕ} {L : ℕ} {w : Fin D → ℤ}
    (hw : ∀ k, o k = 0 → (w k).natAbs ≤ L) : residue o w ∈ residueBox o L := by
  rw [residueBox, Fintype.mem_piFinset]
  intro k
  split_ifs with hk
  · have hwk := hw k hk
    simp only [residue, hk, Nat.cast_zero, Int.emod_zero, mem_Icc]
    omega
  · rw [mem_Ico]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

variable {X : Type*} [Fintype X] [DecidableEq X] (o : Fin D → ℕ) (s : Fin D → Equiv.Perm X)

theorem card_reach_defectSet_le (L : ℕ) :
    ((defectSet o s).biUnion fun β => ball s β L).card ≤ (defectSet o s).card * boxVolume o L := by
  classical
  have hsub : ((defectSet o s).biUnion fun β => ball s β L) ⊆
      ((defectSet o s) ×ˢ residueBox o L).image fun q => (wordPerm s (canon q.2))⁻¹ q.1 := by
    intro y hy
    obtain ⟨β₀, hβ₀, hyβ₀⟩ := mem_biUnion.1 hy
    have hP : ∃ t, ∃ β ∈ defectSet o s, Reach s y β t :=
      ⟨L, β₀, hβ₀, Reach.symm s ((mem_ball s).1 hyβ₀)⟩
    obtain ⟨β, hβ, hnear⟩ := Nat.find_spec hP
    have hmin : ∀ t < Nat.find hP, ∀ β ∈ defectSet o s, ¬ Reach s y β t :=
      fun t ht β hβ h => Nat.find_min hP ht ⟨β, hβ, h⟩
    have hle : Nat.find hP ≤ L :=
      Nat.find_min' hP ⟨β₀, hβ₀, Reach.symm s ((mem_ball s).1 hyβ₀)⟩
    obtain ⟨v, hv, hβv⟩ : ∃ v ∈ residueBox o L, β = orbitMap s y v := by
      rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
      · obtain ⟨ℓ, hl, hℓ⟩ := hnear
        rw [h0] at hl
        rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at hℓ
        refine ⟨0, ?_, by rw [orbitMap_zero, ← hℓ]; rfl⟩
        have h := residue_mem_residueBox (o := o) (L := L) (w := 0) fun k _ => by simp
        rwa [residue_zero] at h
      · have hfree : DefectFree s y (Nat.find hP - 1) := by
          intro ℓ hl hdef
          exact hmin (Nat.find hP - 1) (by omega) _
            (defect_subset_defectSet o s (mem_filter.2 ⟨mem_univ _, hdef⟩)) ⟨ℓ, hl, rfl⟩
        obtain ⟨w, hw, hβw⟩ := exists_orbitMap_of_reach s hfree (by rwa [Nat.sub_add_cancel hpos])
        refine ⟨residue o w, residue_mem_residueBox fun k _ => (natAbs_le_l1 w k).trans (by omega),
          ?_⟩
        rw [hβw]
        refine orbitMap_eq_of_dvd s o (fun _ => Int.dvd_self_sub_emod) fun k z hk hz => ?_
        by_contra hfz
        have hw0 : w k ≠ 0 := fun h => hk (by simp [residue, h])
        have hpos' := Int.natAbs_pos.2 hw0
        have hz' : Reach s y z (Nat.find hP - 1) := hz.mono s (by omega)
        exact hmin (Nat.find hP - 1) (by omega) z
          (torsionSet_subset_defectSet o s (mem_filter.2 ⟨mem_univ z, k, hfz⟩)) hz'
    rw [mem_image]
    refine ⟨(β, v), mem_product.2 ⟨hβ, hv⟩, ?_⟩
    show (wordPerm s (canon v))⁻¹ β = y
    rw [hβv, orbitMap, perm_inv_apply]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, card_residueBox]

theorem boxVolume_generatorOrder (m : ℕ) {l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) (L : ℕ) :
    boxVolume (generatorOrder m q) L = (2 * L + 1) ^ m * ∏ ν, q ν := by
  rw [boxVolume, Fin.prod_univ_add]
  congr 1
  · simp [generatorOrder_castAdd]
  · refine prod_congr rfl fun ν _ => ?_
    have : q ν ≠ 0 := by have := hq ν; omega
    rw [generatorOrder_natAdd, ite_eq_right this]

theorem card_reach_defect_le_defectSet {m l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν)
    (s : Fin (m + l) → Equiv.Perm X) (L : ℕ) :
    ((univ.filter (IsDefect s)).biUnion fun β => ball s β L).card ≤
      (defectSet (generatorOrder m q) s).card * (∏ ν, q ν) * (2 * L + 1) ^ m := by
  have h1 : ((univ.filter (IsDefect s)).biUnion fun β => ball s β L) ⊆
      (defectSet (generatorOrder m q) s).biUnion fun β => ball s β L :=
    biUnion_subset_biUnion_of_subset_left _ (defect_subset_defectSet _ s)
  refine (card_le_card h1).trans ((card_reach_defectSet_le _ s L).trans (le_of_eq ?_))
  rw [boxVolume_generatorOrder m q hq]
  ring

end B0065
