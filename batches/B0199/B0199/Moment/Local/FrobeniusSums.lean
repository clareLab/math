module

public import B0199.Moment.Local.UnitsBoundary
public import B0199.Moment.Local.FrobeniusExponent

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Congruence

variable (d) in
@[expose] def CubeCong (k : ℕ) (X Y : Cube.BoolVal D m) : Prop :=
  ∀ ε, X ε - Y ε ∈ latPow D d.lattice k

theorem CubeCong.refl (k : ℕ) (X : Cube.BoolVal D m) : CubeCong d k X X := fun _ => by
  rw [sub_self]
  exact zero_mem _

theorem CubeCong.symm {k : ℕ} {X Y : Cube.BoolVal D m} (h : CubeCong d k X Y) :
    CubeCong d k Y X := fun ε => by
  rw [← neg_sub]
  exact neg_mem (h ε)

theorem CubeCong.trans {k : ℕ} {X Y Z : Cube.BoolVal D m} (h : CubeCong d k X Y)
    (h' : CubeCong d k Y Z) : CubeCong d k X Z := fun ε => by
  rw [← sub_add_sub_cancel]
  exact add_mem (h ε) (h' ε)

theorem CubeCong.add {k : ℕ} {X Y X' Y' : Cube.BoolVal D m} (h : CubeCong d k X Y)
    (h' : CubeCong d k X' Y') :
    CubeCong d k (fun ε => X ε + X' ε) (fun ε => Y ε + Y' ε) := fun ε => by
  rw [add_sub_add_comm]
  exact add_mem (h ε) (h' ε)

variable (Q : Cube.CubeData D d m)

theorem CubeCong.action {k : ℕ} {X Y : Cube.BoolVal D m} (h : CubeCong d k X Y)
    (g : Gal(D.L/D.F)) : CubeCong d k (Q.cubeAction g X) (Q.cubeAction g Y) := fun ε => by
  unfold Cube.CubeData.cubeAction
  rw [← map_sub]
  exact twist_latPow d.lattice k (Q.χ ε) g (h ε)

theorem cubeAction_one (Y : Cube.BoolVal D m) : Q.cubeAction 1 Y = Y :=
  funext fun ε => B0199.Moment.twist_one D (Q.χ ε) (Y ε)

theorem cubeAction_zero (g : Gal(D.L/D.F)) : Q.cubeAction g 0 = 0 :=
  funext fun _ => map_zero _

theorem pow_smul_latPow (k : ℕ) {x : SpaceP D.p D.n} (hx : x ∈ Lat D d.lattice) :
    (D.p ^ k : ℕ) • x ∈ latPow D d.lattice k := by
  induction k with
  | zero => exact ⟨x, hx, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, e⟩ := ih
    have hpy : Submodule.Quotient.mk (p := lamLat D d.lattice 1) (D.p • (⟨y, hy⟩ : Lat D d.lattice))
        = 0 := by
      rw [Submodule.Quotient.mk_smul]
      exact residue_nsmul_eq_zero d.lattice _
    rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff] at hpy
    obtain ⟨z, hz, ez⟩ := hpy
    refine ⟨z, hz, ?_⟩
    change (lam D ^ (k + 1)) z = _
    have ez' : lam D z = D.p • y := by
      have h1 : (lam D ^ 1) z = D.p • y := ez
      rwa [pow_one] at h1
    rw [pow_succ, mul_apply_eq_comp, ez', map_nsmul]
    change D.p • (lam D ^ k) y = _
    rw [show (lam D ^ k) y = (D.p ^ k : ℕ) • x from e, smul_smul, pow_succ', mul_comm]

end Congruence

section Sums

variable (Q : Cube.CubeData D d m) (X : Cube.BoolVal D m) (φ : Gal(D.L/D.F))

@[expose] noncomputable def frobSum : ℕ → Cube.BoolVal D m
  | 0 => 0
  | n + 1 => fun ε => X ε + Q.cubeAction φ (frobSum n) ε

theorem frobSum_zero : frobSum Q X φ 0 = 0 := rfl

theorem frobSum_succ (n : ℕ) :
    frobSum Q X φ (n + 1) = fun ε => X ε + Q.cubeAction φ (frobSum Q X φ n) ε := rfl

theorem frobSum_one : frobSum Q X φ 1 = X := by
  rw [frobSum_succ, frobSum_zero, cubeAction_zero]
  funext ε
  simp

theorem frobSum_add (a b : ℕ) : frobSum Q X φ (a + b) =
    fun ε => frobSum Q X φ a ε + Q.cubeAction (φ ^ a) (frobSum Q X φ b) ε := by
  induction a with
  | zero =>
    funext ε
    rw [zero_add, frobSum_zero, pow_zero, cubeAction_one, Pi.zero_apply, zero_add]
  | succ a ih =>
    funext ε
    have e1 : frobSum Q X φ (a + 1 + b) ε = X ε + Q.cubeAction φ (frobSum Q X φ (a + b)) ε := by
      rw [show a + 1 + b = a + b + 1 by omega]
      rfl
    rw [e1, ih, cubeAction_add, pow_succ', cubeAction_mul]
    show X ε + (Q.cubeAction φ (frobSum Q X φ a) ε +
        Q.cubeAction φ (Q.cubeAction (φ ^ a) (frobSum Q X φ b)) ε) =
      (X ε + Q.cubeAction φ (frobSum Q X φ a) ε) +
        Q.cubeAction φ (Q.cubeAction (φ ^ a) (frobSum Q X φ b)) ε
    abel

theorem frobSum_mem (hX : ∀ ε, X ε ∈ Lat D d.lattice) (n : ℕ) (ε : Algebra.Cube (Cube.Position m)) :
    frobSum Q X φ n ε ∈ Lat D d.lattice := by
  induction n generalizing ε with
  | zero => exact zero_mem _
  | succ n ih => exact add_mem (hX ε) (lat_twist D d.lattice _ φ _ (ih ε))

theorem frobSum_normalised (hBC : Algebra.BooleanCoefficients) (hX : ∀ ε, X ε ∈ Lat D d.lattice)
    (hXn : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) X) (n : ℕ) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (frobSum Q X φ n) := by
  induction n with
  | zero =>
    intro J
    have : Algebra.mobius (0 : Cube.BoolVal D m) J = 0 := by simp [Algebra.mobius]
    rw [frobSum_zero, this]
    exact zero_mem _
  | succ n ih =>
    rw [frobSum_succ]
    exact normalised_add hXn (cubeAction_spec hBC (lattice_stable d) Q φ _
      (frobSum_mem Q X φ hX n) ih).2.1

variable {M : IntermediateField D.F D.L}
  (hMtw : ∀ ε, ∀ k ∈ M.fixingSubgroup, ∀ x ∈ Lat D d.lattice,
    Cube.InLamPow D d.lattice (m + 1) (twistP D.p D.ρ D.Z (Q.χ ε).1 k x - x))
include hMtw

theorem fix_action {k : Gal(D.L/D.F)} (hk : k ∈ M.fixingSubgroup) {Y : Cube.BoolVal D m}
    (hY : ∀ ε, Y ε ∈ Lat D d.lattice) : CubeCong d (m + 1) (Q.cubeAction k Y) Y := fun ε =>
  inLamPow_iff.mp (hMtw ε k hk (Y ε) (hY ε))

theorem fix_action_mul (g : Gal(D.L/D.F)) {k : Gal(D.L/D.F)} (hk : k ∈ M.fixingSubgroup)
    {Y : Cube.BoolVal D m} (hY : ∀ ε, Y ε ∈ Lat D d.lattice) :
    CubeCong d (m + 1) (Q.cubeAction (g * k) Y) (Q.cubeAction g Y) := by
  rw [cubeAction_mul]
  exact (fix_action Q hMtw hk hY).action Q g

theorem frobSum_mul (hX : ∀ ε, X ε ∈ Lat D d.lattice) {f : ℕ} (hf : φ ^ f ∈ M.fixingSubgroup)
    (k : ℕ) : CubeCong d (m + 1) (frobSum Q X φ (f * k)) (k • frobSum Q X φ f) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_smul]
    exact CubeCong.refl _ _
  | succ k ih =>
    rw [show f * (k + 1) = f * k + f by ring, frobSum_add, succ_nsmul]
    refine ih.add (fix_action Q hMtw ?_ (frobSum_mem Q X φ hX f))
    rw [pow_mul]
    exact pow_mem hf k

theorem frobSum_period (hX : ∀ ε, X ε ∈ Lat D d.lattice) {f : ℕ}
    (hf : φ ^ f ∈ M.fixingSubgroup) : CubeCong d (m + 1) (frobSum Q X φ (f * D.p ^ (m + 1))) 0 := by
  refine (frobSum_mul Q X φ hMtw hX hf _).trans fun ε => ?_
  rw [Pi.zero_apply, sub_zero, Pi.smul_apply]
  exact pow_smul_latPow (m + 1) (frobSum_mem Q X φ hX f ε)

theorem frobSum_shift (hX : ∀ ε, X ε ∈ Lat D d.lattice) {f : ℕ}
    (hf : φ ^ f ∈ M.fixingSubgroup) (n j : ℕ) :
    CubeCong d (m + 1) (frobSum Q X φ (n + f * D.p ^ (m + 1) * j)) (frobSum Q X φ n) := by
  induction j with
  | zero =>
    rw [mul_zero, add_zero]
    exact CubeCong.refl _ _
  | succ j ih =>
    rw [show n + f * D.p ^ (m + 1) * (j + 1) = (n + f * D.p ^ (m + 1) * j) +
      f * D.p ^ (m + 1) by ring, frobSum_add]
    refine CubeCong.trans ?_ ih
    have h := ((frobSum_period Q X φ hMtw hX hf).action Q
      (φ ^ (n + f * D.p ^ (m + 1) * j)))
    rw [cubeAction_zero] at h
    intro ε
    have h' := h ε
    rw [Pi.zero_apply, sub_zero] at h'
    rw [add_sub_cancel_left]
    exact h'

end Sums

end B0199.Moment.Local
