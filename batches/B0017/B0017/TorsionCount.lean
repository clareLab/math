module

public import B0017.Torsion
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017.Torsion
open B0017.Statements
open Finset
noncomputable section

variable {M I : Type*} [AddCommGroup M]

theorem sum_inter (U W : AddSubgroup M) :
    Nat.card U * Nat.card W = Nat.card ↥(U ⊔ W) * Nat.card ↥(U ⊓ W) := by
  choose x hx y hy total using fun g : ↥(U ⊔ W) => AddSubgroup.mem_sup.mp g.property
  let join (p : U × W) : ↥(U ⊔ W) :=
    ⟨p.1.val + p.2.val, AddSubgroup.mem_sup.mpr ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
  have eq (p : U × W) : x (join p) + y (join p) = p.1.val + p.2.val := total _
  have mem (p : U × W) : p.1.val - x (join p) ∈ U ⊓ W := by
    refine ⟨U.sub_mem p.1.property (hx _), ?_⟩
    rw [show p.1.val - x (join p) = y (join p) - p.2.val by
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (y _), eq])]
    exact W.sub_mem (hy _) p.2.property
  let inv (q : ↥(U ⊔ W) × ↥(U ⊓ W)) : U × W :=
    (⟨x q.1 + q.2.val, U.add_mem (hx _) q.2.property.1⟩,
     ⟨y q.1 - q.2.val, W.sub_mem (hy _) q.2.property.2⟩)
  have recover (q : ↥(U ⊔ W) × ↥(U ⊓ W)) : join (inv q) = q.1 := by
    apply Subtype.ext
    dsimp only [inv, join]
    exact (show x q.1 + q.2.val + (y q.1 - q.2.val) = x q.1 + y q.1 by abel).trans (total _)
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨fun p => (join p, ⟨_, mem p⟩), inv, ?_, ?_⟩
  · intro p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only [inv]; abel
    · dsimp only [inv]
      rw [show y (join p) - (p.1.val - x (join p)) =
        x (join p) + y (join p) - p.1.val by abel, eq]
      abel
  · intro q
    refine Prod.ext (recover q) (Subtype.ext ?_)
    change (inv q).1.val - x (join (inv q)) = q.2.val
    rw [recover]
    dsimp only [inv]
    abel

variable [Fintype I] [DecidableEq I]

theorem card_identity (m : ℕ) (count : Fintype.card I = m+1) (a l : I) (ne : a ≠ l) :
    Nat.card ↥(sumValues (fun x : I → M => (differences a l m x, x l))) *
        Nat.card ↥(sumValues (omitSum (M := M) (I := I))) =
      Nat.card ↥(sumValues (differences (M := M) a l m)) *
        Nat.card ↥((nsmulRange m : AddSubgroup M) ⊓ nsmulKernel m) := by
  rw [joint_zero a l count ne, omitSum_zero count, differences_zero a l count ne]
  exact sum_inter _ _

end
end B0017.Torsion
