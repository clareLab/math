module

public import B0190.Pictures.Action
public import B0190.Pictures.Straight
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram.Interpretation

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α} (M : Interpretation P G V) [Inhabited V]

theorem evaluate_straight (l : ∀ i, G (a.get i)) (z : Fin a.length → V) (i : Fin a.length) :
    M.evaluate (straight G P a l) z i = (M.action (a.get i) (l i)).symm (z i) := by
  obtain ⟨u, v, hu, hv, hl, _⟩ := M.evaluates (straight G P a l) z
  have hh := hl (Site.boundary _ i)
  exact (hv i).symm.trans (hh.trans (congrArg (M.action (a.get i) (l i)).symm (hu i)))

def streamEquiv (B : Type*) (n : ℕ) (hn : 0 < n) :
    (Fin n → ℕ → B) ≃ (ℕ → B) where
  toFun f j := f ⟨j % n, Nat.mod_lt j hn⟩ (j / n)
  invFun x i j := x (i.val + n * j)
  left_inv f := by
    funext i j
    simp [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  right_inv x := by
    funext i
    simp [Nat.mod_add_div]

variable (P G)

def regular (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (z : α) :
    Interpretation P G (ℕ → G z) where
  table r :=
    (streamEquiv _ _ (List.length_pos_iff.mpr (h r).1)).trans
      (streamEquiv _ _ (List.length_pos_iff.mpr (h r).2)).symm
  action x := by
    classical
    exact if hx : x = z then by
      subst x
      exact {
        toFun := fun g => Equiv.mulLeft (fun _ => g)
        map_one' := by
          apply Equiv.ext
          intro y
          exact one_mul y
        map_mul' := fun g k => by
          apply Equiv.ext
          intro y
          exact mul_assoc (fun _ => g) (fun _ => k) y }
    else 1

theorem regular_action (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (z : α) (g : G z) :
    (regular P G h z).action z g = Equiv.mulLeft (fun _ => g) := by
  simp [regular]

theorem straightHom_injective (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (a : List α)
    (b : Geometry) : Function.Injective (straightHom P G a b) := by
  intro l k he
  funext i
  let : Inhabited (ℕ → G (a.get i)) := ⟨1⟩
  let N := regular P G h (a.get i)
  have he' : (PresentedGroup.of (straight G P a l) : DiagramGroup P G a) =
      PresentedGroup.of (straight G P a k) := congrArg Subtype.val he
  have hh := congrArg (N.diagramAction a) he'
  rw [diagramAction_of, diagramAction_of] at hh
  have ht := congrArg (fun e => Equiv.symm e) hh
  change N.evaluate (straight G P a l) = N.evaluate (straight G P a k) at ht
  have hi := congrFun (Equiv.congr_fun ht 1) i
  rw [evaluate_straight, evaluate_straight] at hi
  unfold N at hi
  rw [regular_action, regular_action] at hi
  change (fun _ : ℕ => l i)⁻¹ * 1 = (fun _ : ℕ => k i)⁻¹ * 1 at hi
  rw [mul_one, mul_one, inv_inj] at hi
  exact congrFun hi 0

end Diagram.Interpretation

end

end B0190.Statements
