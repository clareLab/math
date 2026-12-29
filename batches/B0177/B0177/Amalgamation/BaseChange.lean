module

public import B0177.PositivePrimitive.Restriction
public import B0177.Rank.Field

@[expose] public section

namespace B0177

open Matrix

universe u

variable {S A : Type u} [Ring S] [Ring A]

theorem SylvesterRank.rankOn_map (r : SylvesterRank A) (f : S →+* A) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (P : Matrix ι κ S) : r.rankOn (P.map f) = (r.comap f).rankOn P :=
  rfl

namespace PPFormula

variable {ν : Type} [Fintype ν]

def baseChange (f : S →+* A) (W : PPFormula S ν) : PPFormula A ν where
  rel := W.rel
  wit := W.wit
  A := W.A.map f
  B := W.B.map f

theorem mem_baseChange_sol (f : S →+* A) (W : PPFormula S ν) {X : Type*} [AddCommGroup X]
    [Module A X] (x : ν → X) :
    x ∈ (W.baseChange f).sol X ↔ x ∈ @sol S _ ν _ W X _ (Module.compHom X f) :=
  Iff.rfl

theorem baseChange_implies (f : S →+* A) {W W' : PPFormula S ν} (h : W.Implies W') :
    (W.baseChange f).Implies (W'.baseChange f) :=
  fun X _ _ x hx => @h X _ (Module.compHom X f) x hx

theorem dim_baseChange (r : SylvesterRank A) (f : S →+* A) (W : PPFormula S ν) :
    (W.baseChange f).dim r = W.dim (r.comap f) := by
  show (Fintype.card ν : ℝ) - r.rankOn (fromCols (W.A.map f) (W.B.map f)) +
    r.rankOn (W.B.map f) = (Fintype.card ν : ℝ) - (r.comap f).rankOn (fromCols W.A W.B) +
    (r.comap f).rankOn W.B
  rw [← fromCols_map]
  rfl

theorem rankOn_congr {r s : SylvesterRank S} (h : ∀ (m n : ℕ) (P : RM S m n), r.rank P = s.rank P)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ S) : r.rankOn P = s.rankOn P :=
  h _ _ _

theorem dim_congr {r s : SylvesterRank S} (h : ∀ (m n : ℕ) (P : RM S m n), r.rank P = s.rank P)
    (W : PPFormula S ν) : W.dim r = W.dim s := by
  unfold dim
  rw [rankOn_congr h, rankOn_congr h]

end PPFormula

end B0177
