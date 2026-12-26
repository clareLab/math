module

public import B0057.Failure

@[expose] public section

namespace B0131

open Finset B0057 B0057.Statements B0057.AffineInvariantFamily
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]

omit [NeZero q] [Fintype E] in
theorem restriction_add_const {M n : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (γ : E) (x : Fin n → ZMod q) :
    restriction h (fun y => V y + γ) x = restriction h V x + fun _ => γ :=
  rfl

omit [NeZero q] [Fintype E] in
theorem pattern_add_const {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (γ : E) (c : Fin (s + 1) → Fin n → ZMod q) :
    pattern h (fun y => V y + γ) c = pattern h V c + fun _ _ => γ :=
  rfl

omit [NeZero q] [Fintype E] in
theorem cubePattern_add_const (R : AffineInvariantFamily q E) {M s : ℕ}
    (ρ : (Fin M → ZMod q) → E) (γ : E) (κ : CubeParameter (R.filtration M) s) :
    R.cubePattern (ρ + fun _ => γ) κ = R.cubePattern ρ κ + fun _ _ => γ := by
  funext S
  simp only [cubePattern, Pi.add_apply]
  exact add_right_comm _ _ _

omit [Fintype E] in
theorem patternLaw_add_const {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (γ : E) (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    patternLaw h (fun y => V y + γ) π = patternLaw h V (π - fun _ _ => γ) := by
  unfold patternLaw
  refine Finset.expect_congr rfl fun c _ => ?_
  exact if_congr (by rw [pattern_add_const, eq_sub_iff_add_eq]) rfl rfl

theorem cubeLaw_add_const (R : AffineInvariantFamily q E) {M s : ℕ}
    (ρ : (Fin M → ZMod q) → E) (γ : E) (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    R.cubeLaw (ρ + fun _ => γ) π = R.cubeLaw ρ (π - fun _ _ => γ) := by
  unfold cubeLaw
  refine Finset.expect_congr rfl fun κ _ => ?_
  exact if_congr (by rw [cubePattern_add_const, eq_sub_iff_add_eq]) rfl rfl

theorem sum_abs_patternLaw_sub_add_const (R : AffineInvariantFamily q E) {M n s : ℕ}
    (h : Fin M → Fin n → ZMod q) (V : (Fin n → ZMod q) → E) (γ : E) :
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        |patternLaw h (fun y => V y + γ) π -
          R.cubeLaw (restriction h (fun y => V y + γ) 0) π| =
      ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        |patternLaw h V π - R.cubeLaw (restriction h V 0) π| := by
  simp only [restriction_add_const, patternLaw_add_const, cubeLaw_add_const]
  exact Fintype.sum_equiv
    (Equiv.subRight (fun _ _ => γ : Finset (Fin s) → (Fin M → ZMod q) → E)) _ _ fun π => rfl

end B0131
