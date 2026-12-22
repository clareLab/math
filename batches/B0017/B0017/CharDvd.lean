module

public import B0017.RankInequality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.RankFamily
open B0017.Statements
open Finset Submodule
noncomputable section

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype I]

omit [Fintype I] in
theorem other {i j : I} (A : I → Submodule K V) (ne : j ≠ i) : A j ≤ others A i :=
  le_iSup_of_le j (le_iSup_of_le ne le_rfl)

def clean (A D : I → Submodule K V) (G : Submodule K V) (i : I) :=
  D i ⊓ others A i ⊓ (G ⊔ A i)

variable (A D : I → Submodule K V) (G X : Submodule K V)

theorem erase_sum (K : Type*) [DivisionRing K] [Module K V] [DecidableEq I] (v : V) (l : I) :
    (∑ i : I, if i = l then (0 : V) else v) = ((Fintype.card I - 1 : ℕ) : K) • v := by
  have eq (i : I) : (if i = l then 0 else v) = if i ≠ l then v else 0 := by simp
  simp only [eq, ← sum_filter, filter_ne', sum_const, card_erase_of_mem (mem_univ l),
    card_univ, Nat.cast_smul_eq_nsmul]

theorem representatives (vanish : ((Fintype.card I - 1 : ℕ) : K) = 0)
    {x : V} (hx : x ∈ ⨆ i, clean A D G i) :
    ∃ z : I → V, (∀ i, z i ∈ G ∧ x - z i ∈ others A i) ∧ ∑ i, z i = 0 := by
  classical
  refine Submodule.iSup_induction (motive := fun v =>
    ∃ z : I → V, (∀ i, z i ∈ G ∧ v - z i ∈ others A i) ∧ ∑ i, z i = 0)
    _ hx ?mem ⟨0, by simp⟩ ?add
  case add =>
    intro x y left right
    obtain ⟨u, hu, zu⟩ := left
    obtain ⟨v, hv, zv⟩ := right
    refine ⟨u+v, fun i => ⟨G.add_mem (hu i).1 (hv i).1, ?_⟩, ?_⟩
    · rw [Pi.add_apply, add_sub_add_comm]
      exact (others A i).add_mem (hu i).2 (hv i).2
    · simp [sum_add_distrib, zu, zv]
  case mem =>
    intro l x hx
    obtain ⟨g, hg, a, ha, rfl⟩ := mem_sup.mp hx.2
    refine ⟨fun i => if i = l then 0 else g, fun i => ?_, by rw [erase_sum K, vanish, zero_smul]⟩
    by_cases h : i = l
    · subst i
      simp only [ite_true, sub_zero]
      exact ⟨G.zero_mem, hx.1.2⟩
    · simp only [ite_eq_right h, add_sub_cancel_left]
      exact ⟨hg, other A (Ne.symm h) ha⟩

theorem vanish_inclusion (a l : I) (ne : a ≠ l)
    (vanish : ((Fintype.card I - 1 : ℕ) : K) = 0) :
    G ⊓ ((X ⊓ others A l ⊓ (⨆ i, clean A D G i)) ⊔ A l ⊔ A a) ≤
      (X ⊔ A l) ⊔ (A a ⊓ (others A a ⊔ (⨆ i, G ⊓ others A i))) := by
  classical
  rintro g ⟨hg, h⟩
  obtain ⟨u, hu, y, hy, eq⟩ := mem_sup.mp h
  obtain ⟨x, hx, c, hc, rfl⟩ := mem_sup.mp hu
  obtain ⟨z, hz, zero⟩ := representatives A D G vanish hx.2
  let T := ⨆ i, G ⊓ others A i
  let t (i : I) := z i - if i = l then 0 else g
  have ht (i : I) (hi : i ≠ a) : t i ∈ T := by
    apply mem_iSup_of_mem i
    by_cases hl : i = l
    · subst i
      have aux := (others A l).sub_mem hx.1.2 (hz l).2
      simpa [t] using And.intro (hz l).1 (by simpa using aux : z l ∈ others A l)
    · simp only [t, ite_eq_right hl]
      refine ⟨G.sub_mem (hz i).1 hg, ?_⟩
      rw [← eq, show z i - (x+c+y) = -(x-z i) - c - y by abel]
      exact sub_mem (sub_mem (neg_mem (hz i).2) (other A (Ne.symm hl) hc)) (other A hi.symm hy)
  have last : z a - g ∈ T := by
    have sum : ∑ i, t i = 0 := by
      simp only [t, sum_sub_distrib, zero, erase_sum K g l, vanish, zero_smul, sub_zero]
    have h := T.sum_mem (t := univ.erase a) (f := t) fun i hi => ht _ (mem_erase.mp hi).1
    rw [sum_erase_eq_sub (mem_univ a), sum, zero_sub, neg_mem_iff] at h
    simpa only [t, ite_eq_right ne] using h
  refine mem_sup.mpr ⟨x+c, add_mem_sup hx.1.1 hc, y, ⟨hy, ?_⟩, eq⟩
  refine mem_sup.mpr ⟨-((x-z a)+c), neg_mem (add_mem (hz a).2 (other A ne.symm hc)),
    -(z a-g), neg_mem last, ?_⟩
  rw [← eq]
  abel

end
end B0017.RankFamily
