module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Push

@[expose] public section

namespace B0062

noncomputable section

def hammingDist {X : Type*} [Fintype X] [DecidableEq X] (p q : Equiv.Perm X) : ℕ :=
  (Finset.univ.filter fun x => p x ≠ q x).card

def fixCount {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) : ℕ :=
  (Finset.univ.filter fun x => p x = x).card

section

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem hammingDist_comm (p q : Equiv.Perm X) : hammingDist p q = hammingDist q p := by
  unfold hammingDist
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

theorem hammingDist_self (p : Equiv.Perm X) : hammingDist p p = 0 := by
  simp [hammingDist]

theorem hammingDist_triangle (p q r : Equiv.Perm X) :
    hammingDist p r ≤ hammingDist p q + hammingDist q r := by
  unfold hammingDist
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
  by_contra h
  push Not at h
  exact hx (h.1.trans h.2)

theorem hammingDist_mul_left (r p q : Equiv.Perm X) :
    hammingDist (r * p) (r * q) = hammingDist p q := by
  unfold hammingDist
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

theorem hammingDist_mul_right (r p q : Equiv.Perm X) :
    hammingDist (p * r) (q * r) = hammingDist p q := by
  unfold hammingDist
  refine Finset.card_bij (fun x _ => r x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro a _ b _ h
    exact r.injective h
  · intro y hy
    refine ⟨r.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have h' := (Finset.mem_filter.mp hy).2
    simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using h'

theorem hammingDist_conj (r p q : Equiv.Perm X) :
    hammingDist (r * p * r⁻¹) (r * q * r⁻¹) = hammingDist p q := by
  rw [hammingDist_mul_right, hammingDist_mul_left]

theorem hammingDist_prodCongr (p q : Equiv.Perm X) (h : Equiv.Perm Y) :
    hammingDist (Equiv.prodCongr p h) (Equiv.prodCongr q h) = hammingDist p q * Fintype.card Y := by
  unfold hammingDist
  have hs : (Finset.univ.filter fun x : X × Y => Equiv.prodCongr p h x ≠ Equiv.prodCongr q h x) =
      (Finset.univ.filter fun x => p x ≠ q x) ×ˢ (Finset.univ : Finset Y) := by
    ext ⟨x, y⟩
    simp
  rw [hs, Finset.card_product, Finset.card_univ]

theorem fixCount_prodCongr (p : Equiv.Perm X) (p' : Equiv.Perm Y) :
    fixCount (Equiv.prodCongr p p') = fixCount p * fixCount p' := by
  unfold fixCount
  have hs : (Finset.univ.filter fun x : X × Y => Equiv.prodCongr p p' x = x) =
      (Finset.univ.filter fun x => p x = x) ×ˢ (Finset.univ.filter fun y => p' y = y) := by
    ext ⟨x, y⟩
    simp
  rw [hs, Finset.card_product]

theorem hammingDist_permCongr (e : X ≃ Y) (p q : Equiv.Perm X) :
    hammingDist (e.permCongr p) (e.permCongr q) = hammingDist p q := by
  unfold hammingDist
  have hs : (Finset.univ.filter fun y => e.permCongr p y ≠ e.permCongr q y) =
      (Finset.univ.filter fun x => p x ≠ q x).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.permCongr_apply,
      Finset.mem_map_equiv, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  rw [hs, Finset.card_map]

theorem fixCount_permCongr (e : X ≃ Y) (p : Equiv.Perm X) :
    fixCount (e.permCongr p) = fixCount p := by
  unfold fixCount
  symm
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hx]
  · intro a _ b _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [Equiv.permCongr_apply] at hy
    have h' := congrArg e.symm hy
    rwa [Equiv.symm_apply_apply] at h'

theorem fixCount_mulLeft_eq_zero {H : Type*} [Group H] [Fintype H] [DecidableEq H] {h : H}
    (hh : h ≠ 1) : fixCount (Equiv.mulLeft h) = 0 := by
  unfold fixCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  apply hh
  simpa using hx

end

end

end B0062
