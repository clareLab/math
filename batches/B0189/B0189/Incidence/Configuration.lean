module

public import B0189.Incidence.NeighbourEquations

@[expose] public section

namespace B0189.Incidence.PlaneConfiguration

variable {ι J : Type} {D : ι → ι → Prop} {R : Type} [Ring R]
  {c : PlaneConfiguration D} {d : IdempotentDimension R} {P : ι → R}

def fourCoordinates (h : Representation D d P)
    (g : Frame (P ∘ c.axis) (P (c.axis 2))) : FourCoordinates R (P (c.axis 2)) where
  x i := g.x i.castSucc
  y i := g.a i.castSucc
  e := g.x 4
  p := g.a 4
  xk i := g.xk _
  ky i := g.ka _
  ek := g.xk _
  kp := g.ka _
  yx i j := by
    split
    · subst j
      exact g.ax _
    · exact g.off (by simpa using ‹i ≠ j›)
  pe := g.ax _
  px i := g.off (Fin.castSucc_lt_last i).ne'
  ye i := g.off (Fin.castSucc_lt_last i).ne
  total := by
    simp only [g.xa, Function.comp_apply]
    simpa [Fin.sum_univ_succ, add_assoc] using c.total h

structure Configuration (c : PlaneConfiguration D) (J : Type) where
  system : EquationSystem c (Option J)
  signs : SignEquations system
  ray : Fin 4 → J
  equations : TetrahedronEquations system ray
  k : Fin 4 → Fin 4
  different : ∀ i, i ≠ k i
  coefficient : ι
  expression : c.Represents system.input (quadraticCoefficient J) coefficient
  z : Fin 4 → ι
  exceptional : ι
  fifth : D (c.axis 4) exceptional
  forbidden : ∀ i, D exceptional (z i)
  quadratic : ∀ i, ∃ v, AxisChange system.frameData 0 2 coefficient i.castSucc (k i).castSucc v ∧
    Nonempty (c.Neighbour i.castSucc (k i).castSucc v (z i))
  unit : ∀ i j, j ≠ k i → i ≠ j → ∃ v,
    Direction system.frameData j.castSucc (k i).castSucc false v ∧
    Nonempty (c.Neighbour j.castSucc (k i).castSucc v (z i))
  complement : ∀ i, ∃ u v, Nonempty (ComplementDirection system (ray i) u) ∧
    AxisChange system.frameData 0 1 u (k i).castSucc 4 v ∧ D v (z i)

variable [Algebra ℂ R]

theorem Configuration.impossible (a : Configuration c J) (h : Representation D d P)
    (left : ∀ b e, d.dim (b * e) ≤ d.dim b) (right : ∀ b e, d.dim (b * e) ≤ d.dim e) :
    False := by
  let q := a.system
  let K := P (c.axis 2)
  obtain ⟨g, _, _, hg⟩ := h.frame c.axis q.frameData.plus 2 c.disjoint q.frameData.squares
  obtain ⟨F, r, hw⟩ := q.frameData.plane h g hg
  obtain ⟨x, y, e, hi⟩ := exists_evaluation r h q.squares
  have he := evaluation_constants r h q.frameData hw q.supported q.vertical q.opposite e
  have sol : q.Solution K x y :=
    ⟨e.column, e.row, hi, fun _ _ ht => Equality.eval ht r h he⟩
  obtain ⟨p, z⟩ := a.signs.assignment sol (h.idempotent _)
  let f := fourCoordinates (c := c) h g
  have fields (i j : Fin 4) (hj : j ≠ a.k i) :
      (f.y j - (if i = j then (2 : ℂ) • x none - (13 : ℂ) • K else K) * f.y (a.k i)) *
        P (a.z i) = 0 ∧ P (a.z i) * (f.x j - f.x (a.k i) *
        (if i = j then (-2 : ℂ) • x none - K else K)) = 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      obtain ⟨v, t, ⟨n⟩⟩ := a.quadratic i
      obtain ⟨ha, hb, hv⟩ := quadratic_pair a.expression t h hg r z he
      exact n.equations h ha hb hv
    · rw [ite_eq_right hij, ite_eq_right hij]
      obtain ⟨v, t, ⟨n⟩⟩ := a.unit i j hj hij
      have hh : IsCoordinate K K := ⟨h.idempotent _, h.idempotent _⟩
      apply n.equations (g := g) h hh hh
      rw [g.xk, g.ka]
      exact t.pair h hg
  have comp (i : Fin 4) :
      (p (a.ray i) * f.y (a.k i) + (K - p (a.ray i)) * f.p) * P (a.z i) = 0 ∧
      P (a.z i) * (f.x (a.k i) * p (a.ray i) + f.e * (K - p (a.ray i))) = 0 := by
    obtain ⟨u, v, ⟨b⟩, t, hv⟩ := a.complement i
    exact complementary_neighbour b t hv h hg r z he
  have hf : f.e * f.p = P (c.axis 4) := g.xa 4
  exact a.equations.obstruction z d left right f (by rw [h.dimension, h.unit, mul_one])
    (by rw [h.unit]; exact one_pos) (P ∘ a.z) (fun _ => h.point _ _) a.k a.different
    (fun i j hj => (fields i j hj).1) (fun i j hj => (fields i j hj).2)
    (fun i => (comp i).1) (fun i => (comp i).2) (h.point _ a.exceptional)
    (hf.symm ▸ h.orthogonal _ _ a.fifth) (fun i => h.orthogonal _ _ (a.forbidden i))

end B0189.Incidence.PlaneConfiguration
