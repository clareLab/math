module

public import B0017.VanishingMultiplier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.Multiplier
open B0017.Statements
open Finset Submodule
noncomputable section

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype I]

variable (A D : I → Submodule K V) (G : Submodule K V)

theorem omitted_sum {a : I → V} (ha : ∀ i, a i ∈ A i) (i : I) :
    (∑ j, a j) - a i ∈ others A i := by
  classical
  rw [← sum_erase_eq_sub (mem_univ i)]
  exact (others A i).sum_mem fun j hj => other A (mem_erase.mp hj).1 (ha j)

theorem overlap [Nonempty I] {x : V} (hx : ∀ i, x ∈ others A i) :
    x ∈ ⨆ i, A i ⊓ others A i := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have he : x ∈ iSup A :=
    (show others A i ≤ iSup A from iSup_le fun j => iSup_le fun _ => le_iSup A j) (hx i)
  obtain ⟨a, ha, eq⟩ := (mem_iSup_iff_exists_finsupp A x).mp he
  rw [Finsupp.sum_fintype _ _ (by simp)] at eq
  rw [← eq]
  apply sum_mem
  intro j _
  apply mem_iSup_of_mem j
  refine ⟨ha j, ?_⟩
  have sm := omitted_sum A (a := fun i => a i) ha j
  rw [eq] at sm
  simpa using (others A j).sub_mem (hx j) sm

def fitted (A D : I → Submodule K V) (i : I) :=
  (D i ⊓ others A i) ⊔ A i

theorem invert_inclusion [Nonempty I] (unit : ((Fintype.card I - 1 : ℕ) : K) ≠ 0) :
    G ⊓ iInf (fitted A D) ≤ (iSup D) ⊔ (⨆ i, A i ⊓ others A i) := by
  classical
  rintro g ⟨_, hg⟩
  choose d hd a ha eq using fun i => mem_sup.mp (show g ∈ (D i ⊓ others A i) ⊔ A i
    from (iInf_le (fitted A D) i hg))
  have small : g - ∑ j, a j ∈ ⨆ i, A i ⊓ others A i := by
    apply overlap
    intro i
    rw [← eq i, show d i + a i - ∑ j, a j = d i - ((∑ j, a j) - a i) by abel]
    exact sub_mem (hd i).2 (omitted_sum A ha i)
  have total : (∑ i, d i) + ∑ i, a i = Fintype.card I • g := by
    rw [← sum_add_distrib, sum_congr rfl (fun i _ => eq i), sum_const, card_univ]
  have id : ((Fintype.card I - 1 : ℕ) : K) • g =
      (∑ i, d i) - (g - ∑ i, a i) := by
    rw [Nat.cast_smul_eq_nsmul]
    have cc : (Fintype.card I - 1) • g + g = Fintype.card I • g := by
      rw [← succ_nsmul, Nat.sub_add_cancel Fintype.card_pos]
    rw [← cc] at total
    rw [show (∑ i, d i) - (g - ∑ i, a i) = (∑ i, d i) + (∑ i, a i) - g by abel,
      total, add_sub_cancel_right]
  apply (smul_mem_iff _ unit).mp
  rw [id, sub_eq_add_neg]
  exact add_mem_sup ((iSup D).sum_mem fun i _ => mem_iSup_of_mem i (hd i).1) (neg_mem small)

end
end B0017.Multiplier
