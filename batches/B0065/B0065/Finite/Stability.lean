module

public import B0065.Upper.Neighborhood
public import B0065.Upper.Torsion
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {X : Type*} [Fintype X] [DecidableEq X] {D : ℕ}

theorem residue_add_pow (o : Fin D → ℕ) (c : Fin D → ℤ) (k : Fin D) :
    residue o (c + Pi.single k (o k : ℤ)) = residue o c := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [residue]
  · simp [residue, hj]

theorem boxVolume_of_pos {o : Fin D → ℕ} (ho : ∀ k, 1 ≤ o k) (L : ℕ) :
    boxVolume o L = ∏ k, o k := by
  refine prod_congr rfl fun k _ => ?_
  have : o k ≠ 0 := by have := ho k; omega
  rw [ite_eq_right this]

theorem residue_add_single_dvd (o : Fin D → ℕ) (c : Fin D → ℤ) (k j : Fin D) :
    (o j : ℤ) ∣ (residue o c + (Pi.single k 1 : Fin D → ℤ)) j -
      residue o (c + Pi.single k 1) j := by
  have h1 : (o j : ℤ) ∣ c j - c j % o j := Int.dvd_self_sub_emod
  have h2 : (o j : ℤ) ∣ (c j + (Pi.single k 1 : Fin D → ℤ) j) -
      (c j + (Pi.single k 1 : Fin D → ℤ) j) % o j := Int.dvd_self_sub_emod
  have := dvd_sub h2 h1
  simp only [residue, Pi.add_apply]
  convert this using 1
  ring

variable (o : Fin D → ℕ) (s : Fin D → Equiv.Perm X)

noncomputable def defectDistantSet : Finset X :=
  @Finset.filter X (fun p => ∀ β ∈ defectSet o s, ¬ Reach s p β (∑ k, o k))
    (Classical.decPred _) univ

noncomputable def defectDistantOrbitSet : Finset X :=
  @Finset.filter X
    (fun z => ∃ p ∈ defectDistantSet o s, ∃ c : Fin D → ℤ, orbitMap s p (residue o c) = z)
    (Classical.decPred _) univ

variable {o s}

theorem mem_defectDistantSet {p : X} :
    p ∈ defectDistantSet o s ↔ ∀ β ∈ defectSet o s, ¬ Reach s p β (∑ k, o k) := by
  unfold defectDistantSet
  exact ⟨fun h => ((@mem_filter _ _ (Classical.decPred _) _ _).1 h).2,
    fun h => (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ p, h⟩⟩

theorem mem_defectDistantOrbitSet {z : X} :
    z ∈ defectDistantOrbitSet o s ↔
      ∃ p ∈ defectDistantSet o s, ∃ c : Fin D → ℤ, orbitMap s p (residue o c) = z := by
  unfold defectDistantOrbitSet
  exact ⟨fun h => ((@mem_filter _ _ (Classical.decPred _) _ _).1 h).2,
    fun h => (@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨mem_univ z, h⟩⟩

theorem fixed_of_mem_defectDistantSet {p z : X} (hp : p ∈ defectDistantSet o s)
    (hz : Reach s p z (∑ k, o k)) (k : Fin D) : (s k ^ o k) z = z := by
  by_contra h
  exact mem_defectDistantSet.1 hp z
    (torsionSet_subset_defectSet o s (mem_filter.2 ⟨mem_univ z, k, h⟩)) hz

theorem defectFree_of_mem_defectDistantSet {p : X} (hp : p ∈ defectDistantSet o s) :
    DefectFree s p (∑ k, o k) := by
  intro ℓ hl hdef
  exact mem_defectDistantSet.1 hp _
    (defect_subset_defectSet o s (mem_filter.2 ⟨mem_univ _, hdef⟩)) ⟨ℓ, hl, rfl⟩

theorem apply_orbitMap_residue (ho : ∀ k, 1 ≤ o k) {p : X} (hp : p ∈ defectDistantSet o s)
    (k : Fin D) (c : Fin D → ℤ) :
    s k (orbitMap s p (residue o c)) = orbitMap s p (residue o (c + Pi.single k (1 : ℤ))) := by
  have hl : l1 (residue o c) + D ≤ ∑ k, o k := l1_residue_le ho c
  have hD := k.pos
  have h1 := orbitMap_step s (v := residue o c)
    ((defectFree_of_mem_defectDistantSet hp).mono s (by omega)) k true
  rw [letter_true, lvec_true] at h1
  rw [h1]
  have hadd := l1_add_le (residue o c) (Pi.single k (1 : ℤ))
  rw [l1_single, Int.natAbs_one] at hadd
  refine orbitMap_eq_of_dvd s o (w := residue o c + Pi.single k 1)
    (v := residue o (c + Pi.single k 1)) (fun j => residue_add_single_dvd o c k j)
    fun j z _ hz => fixed_of_mem_defectDistantSet hp (hz.mono s (by omega)) j

theorem orbitMap_mem_defectDistantOrbitSet {p : X} (hp : p ∈ defectDistantSet o s)
    (c : Fin D → ℤ) : orbitMap s p (residue o c) ∈ defectDistantOrbitSet o s :=
  mem_defectDistantOrbitSet.2 ⟨p, hp, c, rfl⟩

theorem defectDistantSet_subset_defectDistantOrbitSet :
    defectDistantSet o s ⊆ defectDistantOrbitSet o s := by
  intro p hp
  have h := orbitMap_mem_defectDistantOrbitSet hp 0
  rwa [residue_zero, orbitMap_zero] at h

theorem defectDistantOrbitSet_invariant (ho : ∀ k, 1 ≤ o k) (k : Fin D) :
    ∀ z ∈ defectDistantOrbitSet o s, s k z ∈ defectDistantOrbitSet o s := by
  intro z hz
  obtain ⟨p, hp, c, rfl⟩ := mem_defectDistantOrbitSet.1 hz
  rw [apply_orbitMap_residue ho hp k c]
  exact orbitMap_mem_defectDistantOrbitSet hp _

theorem exists_relations_of_finite (ho : ∀ k, 1 ≤ o k) :
    ∃ t : Fin D → Equiv.Perm X, PairwiseCommuting t ∧ (∀ k, t k ^ o k = 1) ∧
      changeCount s t ≤ D * (∏ k, o k) * (defectSet o s).card := by
  have hstep : ∀ k, ∀ p ∈ defectDistantSet o s, ∀ c : Fin D → ℤ,
      restrictPerm (defectDistantOrbitSet o s) (s k) (defectDistantOrbitSet_invariant ho k)
        (orbitMap s p (residue o c)) = orbitMap s p (residue o (c + Pi.single k (1 : ℤ))) := by
    intro k p hp c
    rw [restrictPerm_apply_of_mem (orbitMap_mem_defectDistantOrbitSet hp c),
      apply_orbitMap_residue ho hp k c]
  have hpow : ∀ k, ∀ p ∈ defectDistantSet o s, ∀ c : Fin D → ℤ, ∀ n : ℕ,
      (restrictPerm (defectDistantOrbitSet o s) (s k) (defectDistantOrbitSet_invariant ho k) ^ n)
        (orbitMap s p (residue o c)) = orbitMap s p (residue o (c + Pi.single k (n : ℤ))) := by
    intro k p hp c n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep k p hp, add_assoc, ← Pi.single_add,
        Nat.cast_succ]
  refine ⟨fun k =>
    restrictPerm (defectDistantOrbitSet o s) (s k) (defectDistantOrbitSet_invariant ho k),
    fun i j => ?_, fun k => ?_, ?_⟩
  · ext z
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hz : z ∈ defectDistantOrbitSet o s
    · obtain ⟨p, hp, c, rfl⟩ := mem_defectDistantOrbitSet.1 hz
      rw [hstep j p hp, hstep i p hp, hstep i p hp, hstep j p hp, add_right_comm]
    · rw [restrictPerm_apply_of_notMem hz, restrictPerm_apply_of_notMem hz,
        restrictPerm_apply_of_notMem hz]
  · ext z
    rw [Equiv.Perm.one_apply]
    by_cases hz : z ∈ defectDistantOrbitSet o s
    · obtain ⟨p, hp, c, rfl⟩ := mem_defectDistantOrbitSet.1 hz
      rw [hpow k p hp c (o k), residue_add_pow]
    · rw [restrictPerm_pow_apply_of_notMem hz]
  · rw [changeCount_eq_sum]
    calc ∑ k, (univ.filter fun x => s k x ≠ restrictPerm (defectDistantOrbitSet o s) (s k)
          (defectDistantOrbitSet_invariant ho k) x).card
        ≤ ∑ _k : Fin D, ((defectSet o s).biUnion fun β => ball s β (∑ k, o k)).card := by
          refine sum_le_sum fun k _ => card_le_card ?_
          intro z hz
          rw [mem_filter] at hz
          have hzW : z ∉ defectDistantOrbitSet o s := fun hzW =>
            hz.2 (restrictPerm_apply_of_mem hzW).symm
          have hzG : z ∉ defectDistantSet o s := fun h =>
            hzW (defectDistantSet_subset_defectDistantOrbitSet h)
          rw [mem_defectDistantSet] at hzG
          push Not at hzG
          obtain ⟨β, hβ, hn⟩ := hzG
          exact mem_biUnion.2 ⟨β, hβ, (mem_ball s).2 (Reach.symm s hn)⟩
      _ = D * ((defectSet o s).biUnion fun β => ball s β (∑ k, o k)).card := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ D * ((defectSet o s).card * boxVolume o (∑ k, o k)) :=
          Nat.mul_le_mul_left _ (card_reach_defectSet_le o s _)
      _ = D * (∏ k, o k) * (defectSet o s).card := by
          rw [boxVolume_of_pos ho]
          ring

theorem stability_rank_zero {l : ℕ} (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν)
    (s : Fin (0 + l) → Equiv.Perm X) :
    ∃ t : Fin (0 + l) → Equiv.Perm X, SatisfiesRelations q t ∧
      changeCount s t ≤ 4 * l * (∏ ν, q ν) * relatorCount q s := by
  have ho : ∀ k, 1 ≤ generatorOrder 0 q k := fun k =>
    Fin.addCases (motive := fun k => 1 ≤ generatorOrder 0 q k) (fun i => i.elim0)
      (fun ν => by rw [generatorOrder_natAdd]; exact hq ν) k
  obtain ⟨t, ht, hto, hE⟩ := exists_relations_of_finite (s := s) ho
  refine ⟨t, ⟨ht, fun ν => ?_⟩, ?_⟩
  · have := hto (Fin.natAdd 0 ν)
    rwa [generatorOrder_natAdd] at this
  have hprod : ∏ k, generatorOrder 0 q k = ∏ ν, q ν := by
    rw [Fin.prod_univ_add, Fin.prod_univ_zero, one_mul]
    exact prod_congr rfl fun ν _ => generatorOrder_natAdd 0 q ν
  have hB := card_defectSet_le_relatorCount q s
  rw [hprod] at hE
  calc changeCount s t ≤ (0 + l) * (∏ ν, q ν) * (defectSet (generatorOrder 0 q) s).card := hE
    _ ≤ (0 + l) * (∏ ν, q ν) * (4 * relatorCount q s) := Nat.mul_le_mul_left _ hB
    _ = 4 * l * (∏ ν, q ν) * relatorCount q s := by ring

end B0065
