module

public import B0194.Rank.ParallelComparison
public import B0194.Rank.DoubleRank
public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) 
  (p : SylvesterRank S) (q : SylvesterRank T)

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)
  {R : Type u} [Ring R] (a b : T →+* R)
  (he : a.comp f = b.comp f)
  (hgen : Subring.closure ((a.range : Set R) ∪ b.range) = ⊤)
  (L : R →+* Corner (idempotent f Bool p q))
  (hl : L.comp a = copyHom f Bool p q hc false)
  (hr : L.comp b = copyHom f Bool p q hc true)

def inducedRank (L : R →+* Corner (idempotent f Bool p q)) :=
  (cornerRank f Bool p q).comap L

theorem rank_comp {V : Type*} [Ring V] (g : T →+* V) (l : V →+* R)
    {ι κ : Type} [Fintype ι] [Fintype κ] (s : SylvesterRank R) (A : Matrix ι κ T) :
    (s.comap l).rankOf (A.map g) = s.rankOf (A.map (l.comp g)) := rfl

theorem rankOf_stack {V : Type*} [Ring V] (l : R →+* V) (s : SylvesterRank V)
    {ι κ : Type} [Fintype ι] [Fintype κ] (A C : Matrix ι κ T) :
    (s.comap l).rankOf (fromRows (A.map a) (C.map b)) =
      s.rankOf (fromRows (A.map (l.comp a)) (C.map (l.comp b))) := by
  change s.rankOf ((fromRows (A.map a) (C.map b)).map l) = _
  rw [fromRows_map]
  rfl

include hl hr he hgen in
theorem le_inducedRank (s : SylvesterRank R)
    (ha : ∀ m n (X : Mat T m n), s.rank (X.map a) = q.rank X)
    (hb : ∀ m n (X : Mat T m n), s.rank (X.map b) = q.rank X)
    (m n : ℕ) (X : Mat R m n) : s.rank X ≤ (inducedRank f p q L).rank X := by
  apply SylvesterRank.le_of_fromRows a b s _ _ m n X
  · intro j k
    rw [hgen]
    trivial
  · intro k l A C
    rw [inducedRank, rankOf_stack, hl, hr]
    exact (compatible_le_parallel f p q hc A C s a b ha hb he).trans_eq
      (rank_parallelRows f p q hc A C).symm

include hl hr in
theorem inducedRank_compatible :
    (∀ m n (X : Mat T m n), (inducedRank f p q L).rank (X.map a) = q.rank X) ∧
    (∀ m n (X : Mat T m n), (inducedRank f p q L).rank (X.map b) = q.rank X) := by
  constructor
  · intro m n X
    change (cornerRank f Bool p q).rank (X.map (L.comp a)) = _
    rw [hl, rank_copyHom]
  · intro m n X
    change (cornerRank f Bool p q).rank (X.map (L.comp b)) = _
    rw [hr, rank_copyHom]

include hl hr in
theorem inducedRank_double {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ T) (B : Matrix ι μ T) :
    (inducedRank f p q L).rankOf (PP.stack (A.map a) (B.map a) (A.map b) (B.map b)) =
      (system f Bool p q).value (doubleIncidence f A B) := by
  rw [← rank_doubleStack f p q hc A B]
  change (cornerRank f Bool p q).rankOf
    ((PP.stack (A.map a) (B.map a) (A.map b) (B.map b)).map L) = _
  suffices hh : (PP.stack (A.map a) (B.map a) (A.map b) (B.map b)).map L =
      PP.stack (A.map (L.comp a)) (B.map (L.comp a)) (A.map (L.comp b)) (B.map (L.comp b)) by
    rw [hh, hl, hr]
    rfl
  simp only [PP.stack, fromCols_map, fromRows_map, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  rfl

end B0194.triangularSubring
