module

public import B0199.Moment.Local.TameBoundary

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem boolResidue_of_deep {T : Set (SpaceP D.p D.n)} {X : Cube.BoolVal D m}
    (hX : ∀ ε, X ε ∈ latPow D T (m + 1)) {J : Finset (Cube.Position m)} (hJ : J.card ≤ m) :
    Cube.boolResidue D T X J = 0 := by
  have hmob : Algebra.mobius X J ∈ latPow D T (m + 1) :=
    Cube.mobius_mem X J (latPow D T (m + 1)).toAddSubgroup hX
  obtain ⟨y, hy, e⟩ := hmob
  have hx : (Ring.inverse (lam D) ^ J.card) (Algebra.mobius X J) =
      (lam D ^ 1) ((lam D ^ (m - J.card)) y) := by
    rw [← e, inverse_lam]
    change (lamInvP D ^ J.card) ((lam D ^ (m + 1)) y) = _
    rw [show m + 1 = J.card + (1 + (m - J.card)) by omega, pow_add, mul_apply_eq_comp,
      lamInvP_pow_lam_pow, pow_add, mul_apply_eq_comp]
  have hmem : (lam D ^ 1) ((lam D ^ (m - J.card)) y) ∈ Lat D T :=
    lat_lam_pow D T 1 _ (lat_lam_pow D T _ y hy)
  unfold Cube.boolResidue
  rw [hx, toResidue_of_mem hmem, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  exact ⟨_, lat_lam_pow D T _ y hy, rfl⟩

theorem card_le_position (hm : 3 ≤ m) (J : Finset (Cube.Position m)) : J.card ≤ m := by
  have h := card_le_univ J
  rwa [card_position hm] at h

theorem F_low {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}
    (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g : decomposition D.L v)
    (J : Finset (Fin (m - 2))) :
    K.F g J = Cube.boolResidue D d.lattice (Cl g) (emb J) := by
  have hm := Q.three_le
  have hXh : Algebra.HighB D.Z (Cube.latSub D d.lattice) m (fun ε => C g ε - Cl g ε) :=
    fun ε => lamPowSet_iff.mpr (difference_high hGL hCl g ε)
  have hc : (emb J : Finset (Cube.Position m)).card = J.card := card_map _
  have hJ : J.card ≤ m - 2 := by
    have h := card_le_univ J
    rwa [Fintype.card_fin] at h
  have h0 := boolResidue_of_high hXh (J := emb J) (by rw [hc]; omega)
  rw [boolResidue_sub (global_normalised hGL g) (hCl.2.1 g), hRH.1, coeff_emb,
    sub_eq_zero] at h0
  exact h0

section Candidate

variable (s : Cube.Position m) (ν : Bool)

theorem boolResidue_tame {Cl : decomposition D.L (.inl (Q.cand s ν)) → Cube.BoolVal D m}
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand s ν)) Cl)
    (htame : ∀ g n, n.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν) →
      CubeCong d (m + 1) (Cl (g * n)) (Cl g))
    (g n : decomposition D.L (.inl (Q.cand s ν)))
    (hn : n.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν)) (J : Finset (Cube.Position m)) :
    Cube.boolResidue D d.lattice (Cl (g * n)) J = Cube.boolResidue D d.lattice (Cl g) J := by
  have h0 := boolResidue_of_deep (T := d.lattice) (htame g n hn)
    (card_le_position Q.three_le J)
  rw [boolResidue_sub (hCl.2.1 _) (hCl.2.1 g), sub_eq_zero] at h0
  exact h0

theorem tameKernel_decomposition {n : Gal(D.L/D.F)}
    (hn : n ∈ tameKernel D.p D.F D.L (Q.cand s ν)) :
    n ∈ decomposition D.L (.inl (Q.cand s ν)) :=
  Ideal.inertia_le_stabilizer _ ((mem_tameKernel D.p D.F D.L _ n).mp hn).1

theorem prefixAct_tame {n : Gal(D.L/D.F)} (hn : n ∈ tameKernel D.p D.F D.L (Q.cand s ν))
    (g : Gal(D.L/D.F)) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct (g * n) f = Q.prefixAct g f := by
  have hchi : ∀ ε, (Q.χ ε).1 n = 1 := fun ε =>
    chi_tameKernel (Q.χ ε) (Q.cand_coprime s ν) hn
  have htw : ∀ ε, ∀ x ∈ Lat D d.lattice,
      twistP D.p D.ρ D.Z (Q.χ ε).1 n x - x ∈ latPow D d.lattice (m + 1) := by
    intro ε x hx
    have e : twistP D.p D.ρ D.Z (Q.χ ε).1 n x = D.ρ n x := by
      rw [twistP, hchi, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
    rw [e]
    exact latPow_mono D d.lattice (by omega)
      (kprime_rho (cand_decomposition Q s ν (tameKernel_decomposition s ν hn)) hx)
  rw [prefixAct_mul, prefixAct_of_fix hchi htw f]

variable (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
  (hBR : Algebra.BooleanExpansion)
include hBC hOC hBR

theorem jv_gamma_inflated {Cl : decomposition D.L (.inl (Q.cand s ν)) → Cube.BoolVal D m}
    (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q (.inl (Q.cand s ν)) Cl)
    (htame : ∀ g n, n.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν) →
      CubeCong d (m + 1) (Cl (g * n)) (Cl g))
    (hcol : ∀ g ∈ decomposition D.L (.inl (Q.cand s ν)), K.ZA g = 0 ∧ K.ZB g = 0)
    (g h k k' : decomposition D.L (.inl (Q.cand s ν)))
    (hk : k.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν))
    (hk' : k'.1 ∈ tameKernel D.p D.F D.L (Q.cand s ν)) :
    Cube.JvValue Q K C (.inl (Q.cand s ν)) Cl (g * k) (h * k') =
      Cube.JvValue Q K C (.inl (Q.cand s ν)) Cl g h := by
  rw [jv_gamma hBC hOC hBR hGL hRH hCl hcol, jv_gamma hBC hOC hBR hGL hRH hCl hcol]
  have e1 : interpolantMixed d (Cl (g * k)) = interpolantMixed d (Cl g) := by
    funext J
    exact boolResidue_tame s ν hCl htame g k hk _
  have e2 : K.F (h * k').1 = K.F h.1 := by
    funext J
    rw [F_low hGL hRH hCl, F_low hGL hRH hCl, boolResidue_tame s ν hCl htame h k' hk']
  rw [e1, e2, Subgroup.coe_mul, prefixAct_tame s ν hk]

end Candidate

end B0199.Moment.Local
