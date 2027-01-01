module

public import B0198.Cohomology.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology.Pairing

variable {X : DiscreteModule} (P : Pairing X)

theorem orbit_comp {T : Type} [TopologicalSpace T] {f : T → X.G} {u : T → P.D}
    (hf : Continuous f) (hu : IsLocallyConstant u) :
    IsLocallyConstant (fun x => f x • u x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [hu.eventually_eq x,
    ((P.orbit (u x)).comp_continuous hf).eventually_eq x] with y hy ey
  rw [hy]
  exact ey

theorem form_zero {j : ℕ} (hj : P.IsExactLevel j) {x y : P.D}
    (hx : (8 : ℕ) • x = 0) (hy : (2 ^ j : ℕ) • y = 0) : P.form x y = 0 := by
  obtain ⟨z, rfl⟩ := (hj y).mp hy
  rw [map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, hx, map_zero]
  rfl

theorem form_zero' {j : ℕ} (hj : P.IsExactLevel j) {x y : P.D}
    (hx : (2 ^ j : ℕ) • x = 0) (hy : (8 : ℕ) • y = 0) : P.form x y = 0 := by
  obtain ⟨z, rfl⟩ := (hj x).mp hx
  rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hy, map_zero]

theorem differential_square (u : X.G → P.D) (g h k : X.G) :
    g • P.differential u h k - P.differential u (g * h) k +
      P.differential u g (h * k) = P.differential u g h := by
  simp only [differential, smul_sub, smul_add, mul_smul, mul_assoc]
  abel

theorem cup_differential (u w : X.G → P.D) (g h k : X.G) :
    X.d₂ (P.cup u w) g h k =
      P.form (P.differential u g h) ((g * h) • w k) -
      P.form (u g) (g • P.differential w h k) := by
  simp only [DiscreteModule.d₂, cup, differential, ← P.equivariant, smul_sub, smul_add,
    mul_smul, map_sub, map_add, AddMonoidHom.sub_apply, AddMonoidHom.add_apply]
  abel

theorem local_differential {Z : DiscreteModule} (r : Localization X Z) (u w : Z.G → P.D)
    (g h k : Z.G) :
    Z.d₂ (P.localCup r u w) g h k =
      r.incl (P.form (u g + r.res g • u h - u (g * h)) (r.res (g * h) • w k) -
        P.form (u g) (r.res g • (w h + r.res h • w k - w (h * k)))) := by
  simp only [DiscreteModule.d₂, localCup, ← r.equivariant, ← P.equivariant, smul_sub,
    smul_add, map_mul, mul_smul, map_sub, map_add, AddMonoidHom.sub_apply,
    AddMonoidHom.add_apply]
  abel

theorem differential_three (u : X.G → P.D) (g h k l : X.G) :
    X.d₃ (fun a b d => P.form (P.differential u a b) ((a * b) • u d)) g h k l =
      P.form (P.differential u g h) ((g * h) • P.differential u k l) := by
  have e := congrArg (fun x => P.form x (g • h • k • u l))
    (P.differential_square u g h k)
  simp only [map_sub, map_add, AddMonoidHom.sub_apply, AddMonoidHom.add_apply] at e
  rw [DiscreteModule.d₃, ← P.equivariant]
  simp only [mul_smul]
  rw [e]
  unfold differential
  simp only [smul_sub, smul_add, map_add, map_sub]
  abel

end B0198.Cohomology.Pairing
