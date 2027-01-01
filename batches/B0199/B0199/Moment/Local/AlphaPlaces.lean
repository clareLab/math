module

public import B0199.Moment.Local.LocalEvaluation

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Constant

variable {T : Set (SpaceP D.p D.n)}

theorem normalised_const {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    Algebra.NormalisedB D.Z (Cube.latSub D T)
      (fun _ : Algebra.Cube (Cube.Position m) => x) := by
  intro J
  rcases J.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · rw [Cube.mobius_empty]
    exact ⟨x, hx, by simp⟩
  · rw [Cube.mobius_eq_zero_of_indep _ J s hs fun _ _ => rfl]
    exact zero_mem _

theorem boolResidue_const {x : SpaceP D.p D.n} {J : Finset (Cube.Position m)} (hJ : J.Nonempty) :
    Cube.boolResidue D T (fun _ => x) J = 0 := by
  obtain ⟨s, hs⟩ := hJ
  unfold Cube.boolResidue
  rw [Cube.mobius_eq_zero_of_indep _ J s hs fun _ _ => rfl, map_zero,
    toResidue_of_mem (zero_mem _)]
  rfl

theorem inLamPow_iff {k : ℕ} {x : SpaceP D.p D.n} : Cube.InLamPow D T k x ↔ x ∈ latPow D T k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

end Constant

section Lifts

theorem residueMap_trans {T : Set (SpaceP D.p D.n)} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (x : Residue D T c) :
    residueMap D T hab (residueMap D T hbc x) = residueMap D T (hab.trans hbc) x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem allowed_lift (hAC : Main.LevelColumnsP) (d : LowDatum D) {k : ℕ} (hk : 1 ≤ k)
    (χ : PChar D.p D.F D.L) (v : B0198.Arithmetic.Place D.F)
    (x : decomposition D.L v → Residue D d.lattice k)
    (hx : x ∈ localAllowed D d.lattice k χ v) :
    ∃ y ∈ localAllowed D d.lattice (k + 2) χ v, ∀ g,
      residueMap D d.lattice (show k ≤ k + 2 by omega) (y g) = x g := by
  obtain ⟨-, h2, -⟩ := hAC D d k hk χ
  obtain ⟨y1, hy1, e1⟩ := (h2 v).2 x hx
  obtain ⟨-, h2', -⟩ := hAC D d (k + 1) (by omega) χ
  obtain ⟨y2, hy2, e2⟩ := (h2' v).2 y1 hy1
  refine ⟨y2, hy2, fun g => ?_⟩
  rw [← e1, ← e2, residueMap_trans]

theorem localAllowed_congr {T : Set (SpaceP D.p D.n)} {k : ℕ} {χ χ' : PChar D.p D.F D.L}
    {v : B0198.Arithmetic.Place D.F} (h : ∀ g ∈ decomposition D.L v, χ.1 g = χ'.1 g) :
    localAllowed D T k χ v = localAllowed D T k χ' v := by
  have e : χ.1.comp (decomposition D.L v).subtype = χ'.1.comp (decomposition D.L v).subtype :=
    MonoidHom.ext fun g => h g.1 g.2
  unfold localAllowed
  rw [e]

end Lifts

section Alpha

variable {Q : Cube.CubeData D d m} {K : Cube.ControlData D d m}
  {C : Gal(D.L/D.F) → Cube.BoolVal D m} {v : B0198.Arithmetic.Place D.F}

theorem chi_eq_of_eta (hη : ∀ s, ∀ g ∈ decomposition D.L v, Q.η s g = 0)
    (ε : Algebra.Cube (Cube.Position m)) :
    ∀ g ∈ decomposition D.L v, (Q.χ ε).1 g = (Q.χ fun _ => false).1 g := by
  intro g hg
  apply Multiplicative.toAdd.injective
  rw [Q.char_eq ε g, sum_eq_zero fun s _ => hη s g hg, add_zero]

theorem alpha_interpolant (hAC : Main.LevelColumnsP) (htab : Cube.TableHyp Q v .alpha) :
    ∃ Cl : decomposition D.L v → Cube.BoolVal D m, Cube.IsNormalisedLocalInterpolant Q v Cl ∧
      ∀ g J, J.Nonempty → Cube.boolResidue D d.lattice (Cl g) J = 0 := by
  obtain ⟨hη, hc⟩ := htab
  have hm := Q.three_le
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set ε0 : Algebra.Cube (Cube.Position (k + 2)) := fun _ => false
  have hθ : (fun g : decomposition D.L v => Q.c ε0 g) ∈
      localAllowed D d.lattice (k + 2 - 1) (Q.χ ε0) v := (Q.c_mem ε0).2.2 v
  obtain ⟨y, hy, ey⟩ : ∃ y : decomposition D.L v → Residue D d.lattice (k + 2 + 1),
      y ∈ localAllowed D d.lattice (k + 2 + 1) (Q.χ ε0) v ∧
      ∀ g, residueMap D d.lattice (show k + 2 - 1 ≤ k + 2 + 1 by omega) (y g) = Q.c ε0 g :=
    allowed_lift hAC d (by omega : 1 ≤ k + 2 - 1) (Q.χ ε0) v _ hθ
  have hyc := allowed_localCocycle d (Q.χ ε0) (k + 2) v y hy
  refine ⟨fun g _ => Cube.residueLift D d.lattice (y g), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hyc.1.comp fun r _ => Cube.residueLift D d.lattice r
  · exact fun g => normalised_const (residueLift_mem (y g))
  · intro g h ε
    have hχ := chi_eq_of_eta hη ε g.1 g.2
    rw [inLamPow_iff]
    have h1 := residueLift_mem (y (g * h))
    have h2 := residueLift_mem (y g)
    have h3 := lat_twist D d.lattice (Q.χ ε).1 g.1 _ (residueLift_mem (y h))
    have hz : Cube.toResidue D d.lattice (k + 2 + 1) (Cube.residueLift D d.lattice (y (g * h)) -
        Cube.residueLift D d.lattice (y g) -
        twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (Cube.residueLift D d.lattice (y h))) = 0 := by
      rw [toResidue_sub' (sub_mem h1 h2) h3, toResidue_sub' h1 h2, toResidue_residueLift,
        toResidue_residueLift, toResidue_twist _ _ (residueLift_mem (y h)),
        toResidue_residueLift, hyc.2 g h]
      have e : ∀ x, twistedAct D d.lattice (k + 2 + 1) (Q.χ ε) g.1 x =
          twistedAct D d.lattice (k + 2 + 1) (Q.χ ε0) g.1 x := by
        intro x
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change (Submodule.Quotient.mk ⟨twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 z,
            lat_twist D d.lattice _ g.1 z z.2⟩ : Residue D d.lattice (k + 2 + 1)) =
          Submodule.Quotient.mk ⟨twistP D.p D.ρ D.Z (Q.χ ε0).1 g.1 z,
            lat_twist D d.lattice _ g.1 z z.2⟩
        congr 2
        unfold twistP
        rw [hχ]
      rw [e]
      abel
    rw [toResidue_of_mem (sub_mem (sub_mem h1 h2) h3), Submodule.Quotient.mk_eq_zero,
      mem_lamLat_iff] at hz
    exact hz
  · intro ε
    rw [localAllowed_congr (chi_eq_of_eta hη ε)]
    convert hy using 1
    funext g
    exact toResidue_residueLift (y g)
  · intro g ε
    have e1 : Cube.toResidue D d.lattice (k + 2 - 1) (Cube.residueLift D d.lattice (y g)) =
        residueMap D d.lattice (show k + 2 - 1 ≤ k + 2 + 1 by omega) (y g) := by
      rw [toResidue_of_mem (residueLift_mem (y g))]
      conv_rhs => rw [← Quotient.out_eq (y g)]
      rfl
    rw [e1, ey g]
    exact hc ε0 ε g.1 g.2
  · intro g J hJ
    exact boolResidue_const hJ

end Alpha

end B0199.Moment.Local
