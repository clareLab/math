module

public import B0077.Determinant.Permutation
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace B0208

open Finset Equiv B0077

variable {n : ℕ}

theorem mem_iff_zpow_apply_mem {π : Perm (Fin n)} {F : Finset (Fin n)}
    (hF : ∀ q, q ∈ F ↔ π q ∈ F) (x : Fin n) (k : ℤ) : x ∈ F ↔ (π ^ k) x ∈ F := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro i ih
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ← hF]
    exact ih
  · intro i ih
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      hF (π⁻¹ ((π ^ (-(i : ℤ))) x))]
    simp

theorem mem_iff_of_sameCycle {π : Perm (Fin n)} {F : Finset (Fin n)}
    (hF : ∀ q, q ∈ F ↔ π q ∈ F) {x y : Fin n} (h : π.SameCycle x y) : x ∈ F ↔ y ∈ F := by
  obtain ⟨k, rfl⟩ := h
  exact mem_iff_zpow_apply_mem hF x k

def cycleMinimum (π : Perm (Fin n)) (x : Fin n) : Fin n :=
  (univ.filter fun y => π.SameCycle x y).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩⟩

theorem sameCycle_cycleMinimum (π : Perm (Fin n)) (x : Fin n) :
    π.SameCycle x (cycleMinimum π x) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem cycleMinimum_le {π : Perm (Fin n)} {x y : Fin n} (h : π.SameCycle x y) :
    cycleMinimum π x ≤ y :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

def cycleRepresentatives (π : Perm (Fin n)) : Finset (Fin n) :=
  (movedSet π).filter fun x => cycleMinimum π x = x

theorem mem_movedSet_iff {π : Perm (Fin n)} {x : Fin n} : x ∈ movedSet π ↔ π x ≠ x := by
  simp [movedSet]

theorem cycleMinimum_mem_cycleRepresentatives {π : Perm (Fin n)} {x : Fin n}
    (hx : x ∈ movedSet π) : cycleMinimum π x ∈ cycleRepresentatives π := by
  set c := cycleMinimum π x
  have hxc : π.SameCycle x c := sameCycle_cycleMinimum π x
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [mem_movedSet_iff] at hx ⊢
    exact fun hc => hx (hxc.apply_eq_self_iff.mpr hc)
  · refine le_antisymm (cycleMinimum_le (Perm.SameCycle.refl _ _)) ?_
    exact cycleMinimum_le (hxc.trans (sameCycle_cycleMinimum π c))

theorem two_mul_card_cycleRepresentatives_le (π : Perm (Fin n)) :
    2 * (cycleRepresentatives π).card ≤ (movedSet π).card := by
  set R := cycleRepresentatives π
  have hdisj : Disjoint R (R.map π.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx'
    simp only [Equiv.coe_toEmbedding] at hyx
    subst hyx
    have hy1 := (Finset.mem_filter.mp hy).2
    have hy2 := (Finset.mem_filter.mp hx).2
    have hym := (Finset.mem_filter.mp hy).1
    have hs : π.SameCycle y (π y) := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    have h1 : π y ≤ y := by
      calc π y = cycleMinimum π (π y) := hy2.symm
        _ ≤ y := cycleMinimum_le hs.symm
    have h2 : y ≤ π y := by
      calc y = cycleMinimum π y := hy1.symm
        _ ≤ π y := cycleMinimum_le hs
    exact mem_movedSet_iff.mp hym (le_antisymm h1 h2)
  have hsub : R ∪ R.map π.toEmbedding ⊆ movedSet π := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      have hym := mem_movedSet_iff.mp (Finset.mem_filter.mp hy).1
      rw [mem_movedSet_iff]
      simp only [Equiv.coe_toEmbedding]
      exact fun h' => hym (π.injective h')
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at h
  omega

theorem mem_iff_of_map_eq {π : Perm (Fin n)} {F : Finset (Fin n)}
    (h : F.map π.toEmbedding = F) (q : Fin n) : q ∈ F ↔ π q ∈ F := by
  conv_rhs => rw [← h]
  rw [show π q = π.toEmbedding q from rfl, Finset.mem_map' π.toEmbedding]

theorem card_invariant_sq_le (π : Perm (Fin n)) :
    ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card ^ 2 ≤
      2 ^ (movedSet π).card := by
  set R := cycleRepresentatives π
  have hcard : ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card ≤
      2 ^ R.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun F => F ∩ R)
      (fun F _ => Finset.mem_powerset.mpr Finset.inter_subset_right) ?_
    intro F hF F' hF' hFF'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hF hF'
    have hFF'' : F ∩ R = F' ∩ R := hFF'
    have key : ∀ G : Finset (Fin n), G ⊆ movedSet π → G.map π.toEmbedding = G →
        ∀ x, x ∈ G ↔ x ∈ movedSet π ∧ cycleMinimum π x ∈ G ∩ R := by
      intro G hG hGm x
      constructor
      · intro hx
        have hxm := hG hx
        refine ⟨hxm, Finset.mem_inter.mpr ⟨?_, cycleMinimum_mem_cycleRepresentatives hxm⟩⟩
        exact (mem_iff_of_sameCycle (mem_iff_of_map_eq hGm) (sameCycle_cycleMinimum π x)).mp hx
      · rintro ⟨_, hc⟩
        exact (mem_iff_of_sameCycle (mem_iff_of_map_eq hGm)
          (sameCycle_cycleMinimum π x)).mpr (Finset.mem_inter.mp hc).1
    ext x
    rw [key F hF.1 hF.2, key F' hF'.1 hF'.2, hFF'']
  calc ((movedSet π).powerset.filter fun F => F.map π.toEmbedding = F).card ^ 2
      ≤ (2 ^ R.card) ^ 2 := Nat.pow_le_pow_left hcard 2
    _ = 2 ^ (2 * R.card) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (movedSet π).card :=
        Nat.pow_le_pow_right (by norm_num) (two_mul_card_cycleRepresentatives_le π)

end B0208
