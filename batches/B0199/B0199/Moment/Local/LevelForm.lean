module

public import B0199.Moment.Local.RootValues
public import B0199.Moment.Main.FormScale

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField B0199.Moment

variable (D : Datum)

abbrev EndP := Module.End ℚ_[D.p] (SpaceP D.p D.n)

@[expose] noncomputable def lamInvP : EndP D :=
  ((B0199.Moment.lamUnit D)⁻¹ : (EndP D)ˣ).1

theorem lamInv_eq : Algebra.lamInv D.Z = lamInvP D :=
  Ring.inverse_unit (B0199.Moment.lamUnit D)

theorem lamInvP_mul : lamInvP D * lam D = 1 :=
  Units.inv_mul (B0199.Moment.lamUnit D)

theorem mul_lamInvP : lam D * lamInvP D = 1 :=
  Units.mul_inv (B0199.Moment.lamUnit D)

theorem lamInvP_commute_Z : Commute (lamInvP D) D.Z :=
  B0199.Moment.lamInv_commute_Z D

theorem lamInvP_commute_rho (g : Gal(D.L/D.F)) : Commute (lamInvP D) (D.ρ g) :=
  B0199.Moment.lamInv_commute_rho D g

theorem Z_commute_rho (g : Gal(D.L/D.F)) : Commute D.Z (D.ρ g) := D.commute g

theorem Z_pred_mul : D.Z ^ (D.p - 1) * D.Z = 1 := by
  have hp : D.p.Prime := Fact.out
  rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, B0199.Moment.Z_pow_p]

theorem Z_mul_pred : D.Z * D.Z ^ (D.p - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (Fact.out : D.p.Prime).one_lt.le,
    B0199.Moment.Z_pow_p]

theorem beta_Z_pow (a : ℕ) (x y : SpaceP D.p D.n) : D.β ((D.Z ^ a) x) ((D.Z ^ a) y) = D.β x y := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, D.invariant, ih]

theorem beta_Z_left (w v : SpaceP D.p D.n) : D.β (D.Z w) v = D.β w ((D.Z ^ (D.p - 1)) v) := by
  conv_lhs => rw [show v = D.Z ((D.Z ^ (D.p - 1)) v) by
    rw [← mul_apply_eq_comp, Z_mul_pred, one_apply_eq_self]]
  exact D.invariant _ _

theorem beta_Z_right (w v : SpaceP D.p D.n) : D.β w (D.Z v) = D.β ((D.Z ^ (D.p - 1)) w) v := by
  conv_lhs => rw [show w = D.Z ((D.Z ^ (D.p - 1)) w) by
    rw [← mul_apply_eq_comp, Z_mul_pred, one_apply_eq_self]]
  exact D.invariant _ _

@[expose] noncomputable def adjLam : EndP D := D.Z ^ (D.p - 1) - 1

theorem beta_lam_left (w v : SpaceP D.p D.n) : D.β (lam D w) v = D.β w (adjLam D v) := by
  simp only [lam, adjLam, LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sub_apply,
    beta_Z_left]

theorem beta_lam_right (w v : SpaceP D.p D.n) : D.β w (lam D v) = D.β (adjLam D w) v := by
  simp only [lam, adjLam, LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sub_apply,
    beta_Z_right]

theorem beta_lam_pow_right (j : ℕ) (w v : SpaceP D.p D.n) :
    D.β w ((lam D ^ j) v) = D.β ((adjLam D ^ j) w) v := by
  induction j generalizing w v with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, beta_lam_right, ih, ← mul_apply_eq_comp, ← pow_succ]

theorem adjLam_eq : adjLam D = -(D.Z ^ (D.p - 1)) * lam D := by
  have h := Z_pred_mul D
  unfold adjLam lam
  calc D.Z ^ (D.p - 1) - 1 = -(D.Z ^ (D.p - 1) * D.Z - D.Z ^ (D.p - 1)) := by rw [h]; abel
    _ = -(D.Z ^ (D.p - 1)) * (D.Z - 1) := LinearMap.ext fun x => by
      simp only [LinearMap.neg_apply, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
        map_sub]
      exact neg_sub' _ _

theorem adjLam_pow_mul (j : ℕ) : adjLam D ^ j * lamInvP D ^ j = (-(D.Z ^ (D.p - 1))) ^ j := by
  have h1 : Commute (-(D.Z ^ (D.p - 1))) (lam D) :=
    (((Commute.refl D.Z).sub_left (Commute.one_left D.Z)).pow_right (D.p - 1)).symm.neg_left
  have h2 : Commute (lam D) (lamInvP D) := by
    rw [Commute, SemiconjBy, mul_lamInvP, lamInvP_mul]
  rw [adjLam_eq, h1.mul_pow, mul_assoc, ← h2.mul_pow, mul_lamInvP, one_pow, mul_one]

variable {D}

variable (T : Set (SpaceP D.p D.n))

section Bounds

variable {T} (hT : IsStableLatticeP D.p D.ρ D.Z T)
include hT

theorem formScale_commute_Z : Commute (formScale D T) D.Z :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (B0199.Moment.formScale_spec D hT).1
    (Commute.refl D.Z)).symm

theorem formScale_commute_rho (g : Gal(D.L/D.F)) : Commute (formScale D T) (D.ρ g) :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (B0199.Moment.formScale_spec D hT).1
    (Z_commute_rho D g).symm).symm

theorem formScale_commute_lam : Commute (formScale D T) (lam D) :=
  (formScale_commute_Z hT).sub_right (Commute.one_right _)

theorem formScale_commute_lamInvP : Commute (formScale D T) (lamInvP D) :=
  (formScale_commute_lam hT).units_inv_right (u := B0199.Moment.lamUnit D)

theorem formScale_integral {x y : SpaceP D.p D.n} (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    D.β (formScale D T x) y ∈ PadicInt.subring D.p :=
  (B0199.Moment.formScale_spec D hT).2.2.1 x (B0199.Moment.lat_subset hT hx) y
    (B0199.Moment.lat_subset hT hy)

omit hT in
theorem levelPairing_eq (j : ℕ) (x y : SpaceP D.p D.n) :
    Algebra.levelPairing (scaledForm D T) D.Z j x y =
      QuotientAddGroup.mk (D.β (formScale D T ((lamInvP D ^ j) x)) y) := by
  rw [Algebra.levelPairing, lamInv_eq]
  rfl

omit hT in
theorem lat_neg_Z_pow (j : ℕ) {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    ((-(D.Z ^ (D.p - 1))) ^ j) x ∈ Lat D T := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply]
    exact neg_mem (lat_Z_pow D T _ _ ih)

theorem levelPairing_indep (j : ℕ) {x y a b : SpaceP D.p D.n} (hx : x ∈ Lat D T)
    (hy : y ∈ Lat D T) (ha : a ∈ Lat D T) (hb : b ∈ Lat D T) :
    Algebra.levelPairing (scaledForm D T) D.Z j (x + (lam D ^ j) a) (y + (lam D ^ j) b) =
      Algebra.levelPairing (scaledForm D T) D.Z j x y := by
  have hc : Commute (lamInvP D) (lam D) := by
    rw [Commute, SemiconjBy, lamInvP_mul, mul_lamInvP]
  have hinv : (lamInvP D ^ j) ((lam D ^ j) a) = a := by
    rw [← mul_apply_eq_comp, ← hc.mul_pow, lamInvP_mul, one_pow, one_apply_eq_self]
  have hca : Commute (formScale D T) (adjLam D) :=
    ((formScale_commute_Z hT).pow_right (D.p - 1)).sub_right (Commute.one_right _)
  have t2 : D.β (formScale D T ((lamInvP D ^ j) x)) ((lam D ^ j) b) ∈ PadicInt.subring D.p := by
    rw [beta_lam_pow_right, ← mul_apply_eq_comp, ← (hca.pow_right j).eq, mul_apply_eq_comp,
      ← mul_apply_eq_comp (adjLam D ^ j), adjLam_pow_mul]
    exact formScale_integral hT (lat_neg_Z_pow j hx) hb
  have t1 := formScale_integral hT ha hy
  have t3 := formScale_integral hT ha (lat_lam_pow D T j b hb)
  rw [levelPairing_eq, levelPairing_eq, QuotientAddGroup.eq]
  have hexp : D.β (formScale D T ((lamInvP D ^ j) (x + (lam D ^ j) a))) (y + (lam D ^ j) b) =
      D.β (formScale D T ((lamInvP D ^ j) x)) y +
        (D.β (formScale D T ((lamInvP D ^ j) x)) ((lam D ^ j) b) + D.β (formScale D T a) y +
          D.β (formScale D T a) ((lam D ^ j) b)) := by
    simp only [map_add, LinearMap.add_apply, hinv]
    ring
  rw [hexp]
  show _ ∈ PadicInt.subring D.p
  convert neg_mem (add_mem (add_mem t2 t1) t3) using 1
  ring

end Bounds

section Residues

theorem levelFormP_mk (d : LowDatum D) (m : ℕ) (x y : Lat D d.lattice) :
    levelFormP d m (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      rootOfUnityValue D
        (Algebra.levelPairing (scaledForm D d.lattice) D.Z (m + 1) (x : SpaceP D.p D.n) y) := by
  have hT := B0199.Moment.lattice_stable d
  have hex : ∃ r : Additive D.Lˣ, ∃ x₁ y₁ : Lat D d.lattice,
      (Submodule.Quotient.mk x : Residue D d.lattice (m + 1)) = Submodule.Quotient.mk x₁ ∧
      (Submodule.Quotient.mk y : Residue D d.lattice (m + 1)) = Submodule.Quotient.mk y₁ ∧
      r = rootOfUnityValue D (Algebra.levelPairing (scaledForm D d.lattice) D.Z (m + 1)
        (x₁ : SpaceP D.p D.n) (y₁ : SpaceP D.p D.n)) := ⟨_, x, y, rfl, rfl, rfl⟩
  obtain ⟨x₁, y₁, hx, hy, e⟩ := Classical.epsilon_spec hex
  unfold levelFormP
  rw [e]
  congr 1
  rw [B0199.Moment.mk_eq_mk_iff D d.lattice (m + 1)] at hx hy
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  have hx₁ : (x₁ : SpaceP D.p D.n) = x + (lam D ^ (m + 1)) (-a) := by
    rw [map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    exact ea
  have hy₁ : (y₁ : SpaceP D.p D.n) = y + (lam D ^ (m + 1)) (-b) := by
    rw [map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    exact eb
  rw [hx₁, hy₁, levelPairing_indep hT (m + 1) x.2 y.2 (neg_mem ha) (neg_mem hb)]

end Residues

end B0199.Moment.Local
