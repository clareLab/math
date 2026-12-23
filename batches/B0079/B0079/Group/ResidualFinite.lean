module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0079

noncomputable section

variable (X : Type) [Fintype X] [DecidableEq X] (g : ℕ)

abbrev WordBall : Type := {y : FreeGroup X // y.toWord.length ≤ g}

instance : Finite (WordBall X g) := by
  have h : {y : FreeGroup X | y.toWord.length ≤ g} ⊆ FreeGroup.mk '' {l | l.length ≤ g} :=
    fun y hy => ⟨y.toWord, hy, FreeGroup.mk_toWord⟩
  exact (((List.finite_length_le _ g).image _).subset h).to_subtype

instance : Fintype (WordBall X g) := Fintype.ofFinite _

def WordBall.one : WordBall X g := ⟨1, by simp [FreeGroup.toWord_one]⟩

def leftMulEquiv (x : X) :
    {y : WordBall X g // (FreeGroup.of x * y.1).toWord.length ≤ g} ≃
      {z : WordBall X g // ((FreeGroup.of x)⁻¹ * z.1).toWord.length ≤ g} :=
    { toFun := fun y => ⟨⟨FreeGroup.of x * y.1.1, y.2⟩, by simpa using y.1.2⟩
      invFun := fun z => ⟨⟨(FreeGroup.of x)⁻¹ * z.1.1, z.2⟩, by simpa using z.1.2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (inv_mul_cancel_left _ _))
      right_inv := fun z => Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _)) }

def leftMul (x : X) : Equiv.Perm (WordBall X g) := Equiv.extendSubtype (leftMulEquiv X g x)

def ballAction : FreeGroup X →* Equiv.Perm (WordBall X g) := FreeGroup.lift (leftMul X g)

variable {X g}

theorem leftMul_apply (x : X) (y : WordBall X g) (h : (FreeGroup.of x * y.1).toWord.length ≤ g) :
    leftMul X g x y = ⟨FreeGroup.of x * y.1, h⟩ := by
  rw [leftMul, Equiv.extendSubtype_apply_of_mem (leftMulEquiv X g x) y h]
  rfl

theorem ballAction_apply_one (L : List (X × Bool)) :
    ∀ y : FreeGroup X, ∀ hy : y.toWord = L, ∀ h : L.length ≤ g,
      ballAction X g y (WordBall.one X g) = ⟨y, by rw [hy]; exact h⟩ := by
  induction L with
  | nil =>
    intro y hy _
    have h1 : y = 1 := FreeGroup.toWord_eq_nil_iff.mp hy
    subst h1
    rw [map_one, Equiv.Perm.one_apply]
    rfl
  | cons a w ih =>
    intro y hy hlen
    have hr : FreeGroup.IsReduced (a :: w) := hy ▸ FreeGroup.isReduced_toWord (x := y)
    have hred : FreeGroup.IsReduced w := hr.infix (List.suffix_cons a w).isInfix
    have hw : (FreeGroup.mk w).toWord = w := by rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have hyw : y = FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk, List.singleton_append, ← hy, FreeGroup.mk_toWord]
    have ih' := ih (FreeGroup.mk w) hw (by simp at hlen; omega)
    have hyl : y.toWord.length ≤ g := by rw [hy]; exact hlen
    obtain ⟨x, b⟩ := a
    cases b with
    | true =>
      have hof : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
      rw [hof] at hyw
      have key : ballAction X g y (WordBall.one X g) =
          leftMul X g x (ballAction X g (FreeGroup.mk w) (WordBall.one X g)) := by
        rw [hyw, map_mul, Equiv.Perm.mul_apply, ballAction, FreeGroup.lift_apply_of]
      rw [key, ih', leftMul_apply]
      · exact Subtype.ext hyw.symm
      · show (FreeGroup.of x * FreeGroup.mk w).toWord.length ≤ g
        rw [← hyw]
        exact hyl
    | false =>
      have hof : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]
        rfl
      rw [hof] at hyw
      have key : ballAction X g y (WordBall.one X g) =
          (leftMul X g x)⁻¹ (ballAction X g (FreeGroup.mk w) (WordBall.one X g)) := by
        rw [hyw, map_mul, Equiv.Perm.mul_apply, map_inv, ballAction, FreeGroup.lift_apply_of]
      rw [key, ih', Equiv.Perm.inv_eq_iff_eq]
      have h2 : FreeGroup.of x * y = FreeGroup.mk w := by
        rw [hyw, mul_inv_cancel_left]
      rw [leftMul_apply x ⟨y, hyl⟩ (by rw [h2, hw]; simp at hlen; omega)]
      exact Subtype.ext h2.symm

theorem ballAction_ne_one (w : List (X × Bool)) (hw : w ≠ []) (hred : FreeGroup.IsReduced w)
    (hlen : w.length ≤ g) : ballAction X g (FreeGroup.mk w) ≠ 1 := by
  intro h
  have hy : (FreeGroup.mk w).toWord = w := by rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have h1 := ballAction_apply_one w (FreeGroup.mk w) hy hlen
  rw [h, Equiv.Perm.one_apply] at h1
  have h2 := congrArg (fun z : WordBall X g => z.1.toWord) h1
  simp only [WordBall.one, FreeGroup.toWord_one, hy] at h2
  exact hw h2.symm

end

end B0079
