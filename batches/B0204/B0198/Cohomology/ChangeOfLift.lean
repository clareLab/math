module

public import B0198.Cohomology.RelativeCycle
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology.Lift

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {P : Pairing X} {C : LocalConditions r P}
  {j : ℕ} {c : X.G → P.D} (a b : Lift C j c)

theorem difference (g : X.G) : (2 ^ j : ℕ) • (a.u g - b.u g) = 0 := by
  rw [smul_sub, a.reduction, b.reduction, sub_self]

theorem local_difference (hj : 8 ≤ j) (v : V) (g : (Y v).G) :
    (2 ^ j : ℕ) • (a.y v g - b.y v g) = 0 := by
  have ea := torsion hj (a.matchAt v g)
  have eb := torsion hj (b.matchAt v g)
  rw [smul_sub, a.reduction] at ea
  rw [smul_sub, b.reduction] at eb
  rw [smul_sub, ← sub_eq_zero.mp ea, ← sub_eq_zero.mp eb, sub_self]

theorem change_global (he : P.IsExactLevel j) :
    X.d₂ (P.cup (a.u - b.u) a.u) = (a.pair - b.pair).1 := by
  funext g h k
  have e : P.form (a.u g - b.u g) (g • P.differential a.u h k) = 0 := by
    apply P.form_zero' he (a.difference b g)
    rw [smul_comm, a.crossed, smul_zero]
  have f : P.form (P.differential b.u g h) ((g * h) • (a.u k - b.u k)) = 0 := by
    apply P.form_zero he (b.crossed g h)
    rw [smul_comm, a.difference b, smul_zero]
  rw [smul_sub, map_sub, sub_eq_zero] at f
  have d : P.differential (a.u - b.u) g h =
      P.differential a.u g h - P.differential b.u g h := by
    simp only [Pairing.differential, Pi.sub_apply, smul_sub]
    abel
  rw [P.cup_differential, d, map_sub, AddMonoidHom.sub_apply, f, Pi.sub_apply, e, sub_zero]
  rfl

theorem change_local (hj : 8 ≤ j) (he : P.IsExactLevel j) (v : V) (g h : (Y v).G) :
    (r v).incl (P.cup (a.u - b.u) a.u ((r v).res g) ((r v).res h)) -
      P.localCup (r v) (a.y v - b.y v) (a.y v) g h = (a.pair - b.pair).2 v g h := by
  let s := (r v).res
  have e : P.form (a.y v g - b.y v g) (s g • (a.u (s h) - a.y v h)) = 0 := by
    apply P.form_zero' he (a.local_difference b hj v g)
    rw [smul_comm, a.matchAt, smul_zero]
  have f : P.form (b.u (s g) - b.y v g) (s g • (a.u (s h) - b.u (s h))) = 0 := by
    apply P.form_zero he (b.matchAt v g)
    rw [smul_comm, a.difference b, smul_zero]
  rw [smul_sub, map_sub, sub_eq_zero] at e f
  change (r v).incl (P.form (a.u (s g) - b.u (s g)) (s g • a.u (s h))) -
    (r v).incl (P.form (a.y v g - b.y v g) (s g • a.y v h)) =
    (r v).incl (P.form (a.u (s g) - a.y v g) (s g • a.u (s h))) -
    (r v).incl (P.form (b.u (s g) - b.y v g) (s g • b.u (s h)))
  rw [← e, ← f]
  simp only [map_sub, AddMonoidHom.sub_apply]
  abel

theorem change (hj : 8 ≤ j) (he : P.IsExactLevel j) :
    a.cycleOf hj he - b.cycleOf hj he ∈ relativeBoundaries r := by
  refine ⟨P.cup (a.u - b.u) a.u, ?_, a.change_global b he, fun v => ?_⟩
  · have hu := a.continuous.sub b.continuous
    exact (hu.comp_continuous continuous_fst).comp₂
      (P.orbit_comp continuous_fst (a.continuous.comp_continuous continuous_snd))
      (fun x y => P.form x y)
  · obtain ⟨l, hl, dl⟩ := C.isotropic v (a.y v - b.y v) (a.y v)
      ((C.allowed v).sub_mem (a.admissible v) (b.admissible v)) (a.admissible v)
    refine ⟨-l, hl.neg, fun g h => ?_⟩
    have d : (Y v).d₁ (-l) g h = -P.localCup (r v) (a.y v - b.y v) (a.y v) g h := by
      rw [← dl]
      simp only [DiscreteModule.d₁, Pi.neg_apply, smul_neg]
      abel
    rw [d, ← sub_eq_add_neg]
    exact a.change_local b hj he v g h

end B0198.Cohomology.Lift
