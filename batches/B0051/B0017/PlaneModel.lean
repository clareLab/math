module

public import B0017.FanoPlane
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

abbrev Triple (K : Type) := K × K × K

variable {K : Type} [Field K]

def eval (u x : Triple K) := u.1*x.1 + u.2.1*x.2.1 + u.2.2*x.2.2

def det (u v w : Triple K) :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) + u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

def Model (keep : Label → Bool) (v : Label → Triple K) :=
  ∀ i j, i ≠ j → ∀ k, det (v i) (v j) (v k) = 0 ↔ InPairClosure keep i j k

instance [DecidableEq K] (keep : Label → Bool) (v : Label → Triple K) :
    Decidable (Model keep v) := by unfold Model; infer_instance

def forms (u : Triple K) : Triple K →+ K where
  toFun := eval u
  map_zero' := by simp [eval]
  map_add' x y := by simp [eval]; ring

def zeros (v : Label → Triple K) (i : Label) := (forms (v i)).ker

theorem mem_zeros (v : Label → Triple K) (i : Label) (x : Triple K) :
    x ∈ zeros v i ↔ eval (v i) x = 0 := AddMonoidHom.mem_ker

theorem cramer (u v w y x : Triple K) :
    det u v w * eval y x = det y v w * eval u x + det u y w * eval v x +
      det u v y * eval w x := by unfold det eval; ring

theorem collapse {u v w x : Triple K} (d : det u v w ≠ 0)
    (a : eval u x = 0) (b : eval v x = 0) (c : eval w x = 0) : x = 0 := by
  have all (y : Triple K) : eval y x = 0 := by
    apply (mul_eq_zero.mp _).resolve_left d
    rw [cramer u v w y x, a, b, c]
    simp
  exact Prod.ext (by simpa [eval] using all (1, 0, 0))
    (Prod.ext (by simpa [eval] using all (0, 1, 0)) (by simpa [eval] using all (0, 0, 1)))

theorem coords [Fintype K] {u v w : Triple K} (d : det u v w ≠ 0) :
    Function.Bijective (fun x => (eval u x, eval v x, eval w x)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x y he
  simp only [Prod.mk.injEq] at he
  have diff (a : Triple K) (h : eval a x = eval a y) : eval a (x-y) = 0 := by
    change forms a _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (collapse d (diff u he.1) (diff v he.2.1) (diff w he.2.2))

variable {keep : Label → Bool} {v : Label → Triple K}

theorem Model.basis (ok : Model keep v) {i j : Label} (ne : i ≠ j) :
    ∃ k, det (v i) (v j) (v k) ≠ 0 := by
  obtain ⟨k, h⟩ := exists_not_inPairClosure keep ne
  exact ⟨k, fun hz => h ((ok i j ne k).mp hz)⟩

theorem Model.follows (ok : Model keep v) {i j k : Label} (ne : i ≠ j)
    (take : InPairClosure keep i j k) {x : Triple K} (hi : x ∈ zeros v i) (hj : x ∈ zeros v j) :
    x ∈ zeros v k := by
  obtain ⟨l, d⟩ := ok.basis ne
  rw [mem_zeros] at hi hj ⊢
  apply (mul_eq_zero.mp _).resolve_left d
  rw [cramer, hi, hj, (ok _ _ ne _).mpr take]
  simp

end
end B0017.Z4Cube
