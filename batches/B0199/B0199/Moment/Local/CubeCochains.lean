module

public import B0199.Moment.Local.ResidueForms

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

section Lattice

variable {T : Set (SpaceP D.p D.n)}

theorem lamPowSet_iff {k : ℕ} {x : SpaceP D.p D.n} :
    x ∈ Algebra.lamPowSet D.Z (Cube.latSub D T) k ↔ x ∈ latPow D T k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem inverse_lam : Ring.inverse (lam D) = lamInvP D := lamInv_eq D

theorem lamInvP_pow_lam_pow (k : ℕ) (y : SpaceP D.p D.n) :
    (lamInvP D ^ k) ((lam D ^ k) y) = y := by
  have hc : Commute (lamInvP D) (lam D) := by
    rw [Commute, SemiconjBy, lamInvP_mul, mul_lamInvP]
  rw [← mul_apply_eq_comp, ← hc.mul_pow, lamInvP_mul, one_pow, one_apply_eq_self]

theorem lamInvP_pow_mem {k : ℕ} {x : SpaceP D.p D.n} (hx : x ∈ latPow D T k) :
    (lamInvP D ^ k) x ∈ Lat D T := by
  obtain ⟨y, hy, rfl⟩ := hx
  change (lamInvP D ^ k) ((lam D ^ k) y) ∈ Lat D T
  rw [lamInvP_pow_lam_pow]
  exact hy

theorem toResidue_add' {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    Cube.toResidue D T k (x + y) = Cube.toResidue D T k x + Cube.toResidue D T k y := by
  rw [toResidue_of_mem (add_mem hx hy), toResidue_of_mem hx, toResidue_of_mem hy]
  rfl

theorem toResidue_sub' {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    Cube.toResidue D T k (x - y) = Cube.toResidue D T k x - Cube.toResidue D T k y := by
  rw [toResidue_of_mem (sub_mem hx hy), toResidue_of_mem hx, toResidue_of_mem hy]
  rfl

theorem mem_of_normalised {m : ℕ} {X : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X) (ε : Algebra.Cube (Cube.Position m)) :
    X ε ∈ Lat D T := by
  rw [Algebra.cube_eq_sum_mobius X ε]
  exact Submodule.sum_mem _ fun K _ => latPow_le_lat D T _ (lamPowSet_iff.mp (hX K))

theorem mobius_add' {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]
    (X Y : Algebra.Cube S → M) (J : Finset S) :
    Algebra.mobius (fun ε => X ε + Y ε) J = Algebra.mobius X J + Algebra.mobius Y J := by
  simp only [Algebra.mobius, smul_add, sum_add_distrib]

theorem normalised_add {m : ℕ} {X Y : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X)
    (hY : Algebra.NormalisedB D.Z (Cube.latSub D T) Y) :
    Algebra.NormalisedB D.Z (Cube.latSub D T) (fun ε => X ε + Y ε) := fun J => by
  rw [mobius_add']
  exact add_mem (hX J) (hY J)

theorem normalised_sub {m : ℕ} {X Y : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X)
    (hY : Algebra.NormalisedB D.Z (Cube.latSub D T) Y) :
    Algebra.NormalisedB D.Z (Cube.latSub D T) (fun ε => X ε - Y ε) := fun J => by
  rw [Cube.mobius_sub]
  exact sub_mem (hX J) (hY J)

theorem boolResidue_mem {m : ℕ} {X : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X) (J : Finset (Cube.Position m)) :
    (Ring.inverse (lam D) ^ J.card) (Algebra.mobius X J) ∈ Lat D T := by
  rw [inverse_lam]
  exact lamInvP_pow_mem (lamPowSet_iff.mp (hX J))

theorem boolResidue_add {m : ℕ} {X Y : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X)
    (hY : Algebra.NormalisedB D.Z (Cube.latSub D T) Y) (J : Finset (Cube.Position m)) :
    Cube.boolResidue D T (fun ε => X ε + Y ε) J =
      Cube.boolResidue D T X J + Cube.boolResidue D T Y J := by
  unfold Cube.boolResidue
  rw [mobius_add', map_add, toResidue_of_mem (add_mem (boolResidue_mem hX J)
    (boolResidue_mem hY J)), toResidue_of_mem (boolResidue_mem hX J),
    toResidue_of_mem (boolResidue_mem hY J)]
  rfl

theorem boolResidue_sub {m : ℕ} {X Y : Cube.BoolVal D m}
    (hX : Algebra.NormalisedB D.Z (Cube.latSub D T) X)
    (hY : Algebra.NormalisedB D.Z (Cube.latSub D T) Y) (J : Finset (Cube.Position m)) :
    Cube.boolResidue D T (fun ε => X ε - Y ε) J =
      Cube.boolResidue D T X J - Cube.boolResidue D T Y J := by
  unfold Cube.boolResidue
  rw [Cube.mobius_sub, map_sub, toResidue_of_mem (sub_mem (boolResidue_mem hX J)
    (boolResidue_mem hY J)), toResidue_of_mem (boolResidue_mem hX J),
    toResidue_of_mem (boolResidue_mem hY J)]
  rfl

theorem boolResidue_of_high {m : ℕ} {X : Cube.BoolVal D m}
    (hXh : Algebra.HighB D.Z (Cube.latSub D T) m X) {J : Finset (Cube.Position m)}
    (hJ : J.card + 1 < m) : Cube.boolResidue D T X J = 0 := by
  have hmob : Algebra.mobius X J ∈ latPow D T (m - 1) :=
    lamPowSet_iff.mp (Cube.mobius_mem X J _ hXh)
  obtain ⟨y, hy, e⟩ := hmob
  have hx : (Ring.inverse (lam D) ^ J.card) (Algebra.mobius X J) =
      (lam D ^ 1) ((lam D ^ (m - 2 - J.card)) y) := by
    rw [← e, inverse_lam]
    change (lamInvP D ^ J.card) ((lam D ^ (m - 1)) y) = _
    rw [show m - 1 = J.card + (1 + (m - 2 - J.card)) by omega, pow_add, mul_apply_eq_comp,
      lamInvP_pow_lam_pow, pow_add, mul_apply_eq_comp]
  have hmem : (lam D ^ 1) ((lam D ^ (m - 2 - J.card)) y) ∈ Lat D T :=
    lat_lam_pow D T 1 _ (lat_lam_pow D T _ y hy)
  unfold Cube.boolResidue
  rw [hx, toResidue_of_mem hmem, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  exact ⟨_, lat_lam_pow D T _ y hy, rfl⟩

end Lattice

section Cube

variable {d : LowDatum D} {m : ℕ}

theorem eta_add (Q : Cube.CubeData D d m) (s : Cube.Position m) (g h : Gal(D.L/D.F)) :
    Q.η s (g * h) = Q.η s g + Q.η s h := by
  classical
  set ε : Algebra.Cube (Cube.Position m) := fun x => decide (x = s)
  have hc : Algebra.cornerSet ε = {s} := by
    ext x
    simp [Algebra.cornerSet, ε]
  have e : ∀ g, Q.η s g = Multiplicative.toAdd ((Q.χ ε).1 g) -
      Multiplicative.toAdd ((Q.χ fun _ => false).1 g) := fun g => by
    rw [Q.char_eq ε g, hc, sum_singleton]
    ring
  have hm : ∀ χ : PChar D.p D.F D.L, Multiplicative.toAdd (χ.1 (g * h)) =
      Multiplicative.toAdd (χ.1 g) + Multiplicative.toAdd (χ.1 h) := fun χ => by
    rw [map_mul]
    rfl
  rw [e, e, e, hm, hm]
  ring

variable (Q : Cube.CubeData D d m) (K : Cube.ControlData D d m)
  (C : Gal(D.L/D.F) → Cube.BoolVal D m)

@[expose] noncomputable def dCube (g h : Gal(D.L/D.F)) : Cube.BoolVal D m :=
  fun ε => C g ε + Q.cubeAction g (C h) ε - C (g * h) ε

variable {Q K C}

theorem c_cocycle (ε : Algebra.Cube (Cube.Position m)) (g h : Gal(D.L/D.F)) :
    Q.c ε (g * h) = Q.c ε g + twistedAct D d.lattice (m - 1) (Q.χ ε) g (Q.c ε h) :=
  (Q.c_mem ε).2.1 g h

theorem global_normalised (hGL : Cube.IsGlobalLift Q K C) (g : Gal(D.L/D.F)) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (C g) :=
  hGL.2.1 g

theorem global_mem (hGL : Cube.IsGlobalLift Q K C) (g : Gal(D.L/D.F))
    (ε : Algebra.Cube (Cube.Position m)) : C g ε ∈ Lat D d.lattice :=
  mem_of_normalised (global_normalised hGL g) ε

theorem toResidue_twist {k : ℕ} (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) {x : SpaceP D.p D.n}
    (hx : x ∈ Lat D d.lattice) :
    Cube.toResidue D d.lattice k (twistP D.p D.ρ D.Z χ.1 g x) =
      twistedAct D d.lattice k χ g (Cube.toResidue D d.lattice k x) := by
  rw [toResidue_of_mem hx, toResidue_of_mem (lat_twist D d.lattice χ.1 g x hx)]
  rfl

variable (hBC : Algebra.BooleanCoefficients)

include hBC in
theorem dCube_normalised (hGL : Cube.IsGlobalLift Q K C) (g h : Gal(D.L/D.F)) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) (dCube Q C g h) := by
  have hT := B0199.Moment.lattice_stable d
  obtain ⟨-, h2, -⟩ := cubeAction_spec hBC hT Q g (C h) (global_mem hGL h)
    (global_normalised hGL h)
  exact normalised_sub (normalised_add (global_normalised hGL g) h2) (global_normalised hGL _)

theorem dCube_high (hGL : Cube.IsGlobalLift Q K C) (g h : Gal(D.L/D.F)) :
    Algebra.HighB D.Z (Cube.latSub D d.lattice) m (dCube Q C g h) := by
  intro ε
  have hT := B0199.Moment.lattice_stable d
  have h1 := global_mem hGL g ε
  have h2 := lat_twist D d.lattice (Q.χ ε).1 g _ (global_mem hGL h ε)
  have h3 := global_mem hGL (g * h) ε
  have hmem : dCube Q C g h ε ∈ Lat D d.lattice := sub_mem (add_mem h1 h2) h3
  apply lamPowSet_iff.mpr
  have hz : Cube.toResidue D d.lattice (m - 1) (dCube Q C g h ε) = 0 := by
    unfold dCube Cube.CubeData.cubeAction
    rw [toResidue_sub' (add_mem h1 h2) h3, toResidue_add' h1 h2, toResidue_twist _ _
      (global_mem hGL h ε), hGL.2.2.1, hGL.2.2.1, hGL.2.2.1, c_cocycle, sub_self]
  rw [toResidue_of_mem hmem, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff] at hz
  exact hz

include hBC in
theorem boolResidue_dCube (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h : Gal(D.L/D.F)) (J : Finset (Cube.Position m)) :
    Cube.boolResidue D d.lattice (dCube Q C g h) J = K.coeff g J +
      sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) J - K.coeff (g * h) J := by
  have hT := B0199.Moment.lattice_stable d
  obtain ⟨-, h2, h3⟩ := cubeAction_spec hBC hT Q g (C h) (global_mem hGL h)
    (global_normalised hGL h)
  have hCh : Cube.boolResidue D d.lattice (C h) = K.coeff h := funext fun J => hRH.1 h J
  unfold dCube
  rw [boolResidue_sub (normalised_add (global_normalised hGL g) h2) (global_normalised hGL _),
    boolResidue_add (global_normalised hGL g) h2, h3, hCh, hRH.1, hRH.1]

end Cube

end B0199.Moment.Local
