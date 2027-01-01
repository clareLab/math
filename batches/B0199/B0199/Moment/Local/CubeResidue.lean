module

public import B0199.Moment.Local.LevelConditions
public import B0199.Moment.Local.ControlConditions
public import B0199.Moment.Cube.MobiusVanishing

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

section Torsion

theorem norm_add_le_one {x y : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

theorem norm_intCast_mul_le_one (n : ℤ) {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) :
    ‖(n : ℚ_[D.p]) * x‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖(n : ℚ_[D.p])‖ * ‖x‖ ≤ 1 * 1 :=
        mul_le_mul (Padic.norm_int_le_one n) hx (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_p_mul_le_one {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) : ‖(D.p : ℚ_[D.p]) * x‖ ≤ 1 := by
  have h := norm_intCast_mul_le_one (D := D) (D.p : ℤ) hx
  push_cast at h
  exact h

theorem toZModP_eq {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) :
    Cube.toZModP D.p x = PadicInt.toZMod ⟨x, hx⟩ := by
  unfold Cube.toZModP
  simp only [hx, ↓reduceDIte]

theorem toZModP_coe (a : ℤ_[D.p]) : Cube.toZModP D.p (a : ℚ_[D.p]) = PadicInt.toZMod a := by
  unfold Cube.toZModP
  split
  · rfl
  · exact absurd a.2 ‹_›

theorem toZModP_zero : Cube.toZModP D.p 0 = 0 := by
  have h := toZModP_coe (D := D) 0
  rw [map_zero] at h
  exact h

theorem toZModP_add {x y : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Cube.toZModP D.p (x + y) = Cube.toZModP D.p x + Cube.toZModP D.p y := by
  have h := toZModP_coe (D := D) ((show ℤ_[D.p] from ⟨x, hx⟩) + (show ℤ_[D.p] from ⟨y, hy⟩))
  rw [map_add, ← toZModP_coe, ← toZModP_coe] at h
  exact h

theorem toZModP_intCast_mul (n : ℤ) {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) :
    Cube.toZModP D.p ((n : ℚ_[D.p]) * x) = (n : ZMod D.p) * Cube.toZModP D.p x := by
  have h := toZModP_coe (D := D) ((n : ℤ_[D.p]) * (show ℤ_[D.p] from ⟨x, hx⟩))
  rw [map_mul, map_intCast, ← toZModP_coe] at h
  exact h

theorem toZModP_p_mul {z : ℚ_[D.p]} (hz : ‖z‖ ≤ 1) :
    Cube.toZModP D.p ((D.p : ℚ_[D.p]) * z) = 0 := by
  have h := toZModP_intCast_mul (D := D) (D.p : ℤ) hz
  push_cast at h
  rw [h, ZMod.natCast_self, zero_mul]

theorem norm_sum_le_one {ι : Type} (s : Finset ι) (f : ι → ℚ_[D.p])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  (PadicInt.mem_subring_iff (p := D.p)).mp
    (Subring.sum_mem _ fun i hi => (PadicInt.mem_subring_iff (p := D.p)).mpr (hf i hi))

theorem toZModP_sum {ι : Type} (s : Finset ι) (f : ι → ℚ_[D.p])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    Cube.toZModP D.p (∑ i ∈ s, f i) = ∑ i ∈ s, Cube.toZModP D.p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, toZModP_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, toZModP_add (hf a (mem_insert_self a s))
      (norm_sum_le_one s f hs), ih hs]

theorem toZModP_congr {a b : ℚ_[D.p]} (hb : ‖(D.p : ℚ_[D.p]) * b‖ ≤ 1)
    (h : (QuotientAddGroup.mk a : Algebra.QpModZp D.p) = QuotientAddGroup.mk b) :
    Cube.toZModP D.p ((D.p : ℚ_[D.p]) * a) = Cube.toZModP D.p ((D.p : ℚ_[D.p]) * b) := by
  rw [QuotientAddGroup.eq] at h
  have hz : ‖a - b‖ ≤ 1 := by
    have h' : ‖-a + b‖ ≤ 1 := (PadicInt.mem_subring_iff (p := D.p)).mp h
    rw [← norm_neg, neg_sub, ← neg_add_eq_sub]
    exact h'
  have e : (D.p : ℚ_[D.p]) * a = (D.p : ℚ_[D.p]) * b + (D.p : ℚ_[D.p]) * (a - b) := by ring
  rw [e, toZModP_add hb (norm_p_mul_le_one hz), toZModP_p_mul hz, add_zero]

theorem torsionValue_mk {x : ℚ_[D.p]} (hx : ‖(D.p : ℚ_[D.p]) * x‖ ≤ 1) :
    Cube.torsionValue D.p (QuotientAddGroup.mk x) = Cube.toZModP D.p ((D.p : ℚ_[D.p]) * x) := by
  unfold Cube.torsionValue
  exact toZModP_congr hx (QuotientAddGroup.out_eq' _)

theorem torsionValue_zero : Cube.torsionValue D.p 0 = 0 := by
  have h := torsionValue_mk (D := D) (x := 0) (by simp)
  rw [mul_zero, toZModP_zero] at h
  exact h

end Torsion

theorem scaledForm_apply {T : Set (SpaceP D.p D.n)} (x y : SpaceP D.p D.n) :
    Cube.scaledForm D T x y = D.β (formScale D T x) y := rfl

theorem cube_scaledForm_eq (T : Set (SpaceP D.p D.n)) :
    Cube.scaledForm D T = scaledForm D T :=
  LinearMap.ext₂ fun _ _ => rfl

theorem levelPairing_cube {T : Set (SpaceP D.p D.n)} (j : ℕ) (x y : SpaceP D.p D.n) :
    Algebra.levelPairing (Cube.scaledForm D T) D.Z j x y =
      QuotientAddGroup.mk (D.β (formScale D T ((lamInvP D ^ j) x)) y) := by
  rw [cube_scaledForm_eq]
  exact levelPairing_eq j x y

section Lattice

variable {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
include hT

theorem latSub_stable : Algebra.IsZStableLattice D.Z (Cube.latSub D T) :=
  lat_toAddSubgroup_stable D T hT

theorem scaledForm_invariant (x y : SpaceP D.p D.n) :
    Cube.scaledForm D T (D.Z x) (D.Z y) = Cube.scaledForm D T x y := by
  rw [scaledForm_apply, scaledForm_apply, ← mul_apply_eq_comp, (formScale_commute_Z hT).eq,
    mul_apply_eq_comp, D.invariant]

theorem scaledForm_integral : ∀ x ∈ Cube.latSub D T, ∀ y ∈ Cube.latSub D T,
    ‖Cube.scaledForm D T x y‖ ≤ 1 := fun _ hx _ hy =>
  (PadicInt.mem_subring_iff (p := D.p)).mp (formScale_integral hT hx hy)

theorem p_scaled_integral (hOC : Algebra.OperatorCoefficients) {x y : SpaceP D.p D.n}
    (hx : x ∈ Lat D T) (hy : y ∈ Lat D T) :
    ‖(D.p : ℚ_[D.p]) * Cube.scaledForm D T (lamInvP D x) y‖ ≤ 1 := by
  have h := formScale_integral hT (scaledInv_lat D hOC T hT x hx) hy
  rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (PadicInt.mem_subring_iff (p := D.p)).mp h

end Lattice

section Comparison

variable (T : Set (SpaceP D.p D.n))

@[expose] noncomputable def ofSpace : Algebra.ResidueSpace D.Z (Cube.latSub D T) →+ Residue D T 1 :=
  QuotientAddGroup.lift _ ((Submodule.mkQ (lamLat D T 1)).toAddMonoidHom.comp
    { toFun := fun x : Cube.latSub D T => (⟨x.1, x.2⟩ : Lat D T)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }) (by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    have hx' : (x : SpaceP D.p D.n) ∈ Algebra.lamPowSet D.Z (Cube.latSub D T) 1 := hx
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.mp hx'
    change Submodule.Quotient.mk (⟨x.1, x.2⟩ : Lat D T) = 0
    rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D T]
    exact ⟨y, hy, e⟩)

theorem ofSpace_mk (x : Cube.latSub D T) :
    ofSpace T (QuotientAddGroup.mk x) = Submodule.Quotient.mk (⟨x.1, x.2⟩ : Lat D T) := rfl

variable {T}

theorem toResidue_of_mem {k : ℕ} {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    Cube.toResidue D T k x = Submodule.Quotient.mk ⟨x, hx⟩ := by
  unfold Cube.toResidue
  simp only [hx, ↓reduceDIte]

theorem toResidue_of_not_mem {k : ℕ} {x : SpaceP D.p D.n} (hx : x ∉ Lat D T) :
    Cube.toResidue D T k x = 0 := by
  unfold Cube.toResidue
  simp only [hx, ↓reduceDIte]

theorem ofSpace_toResidue (x : SpaceP D.p D.n) :
    ofSpace T (Algebra.toResidue D.Z (Cube.latSub D T) x) = Cube.toResidue D T 1 x := by
  by_cases h : x ∈ Lat D T
  · have h' : x ∈ Cube.latSub D T := h
    rw [toResidue_of_mem h]
    unfold Algebra.toResidue
    simp only [h', ↓reduceDIte]
    rfl
  · have h' : x ∉ Cube.latSub D T := h
    rw [toResidue_of_not_mem h]
    unfold Algebra.toResidue
    simp only [h', ↓reduceDIte, map_zero]

theorem boolResidue_eq {m : ℕ} (X : Cube.BoolVal D m) (J : Finset (Cube.Position m)) :
    Cube.boolResidue D T X J = ofSpace T (Algebra.residueB D.Z (Cube.latSub D T) X J) := by
  rw [Algebra.residueB, ofSpace_toResidue]
  rfl

theorem residueLift_mem {k : ℕ} (x : Residue D T k) : Cube.residueLift D T x ∈ Lat D T :=
  (Quotient.out x).2

theorem toResidue_residueLift {k : ℕ} (x : Residue D T k) :
    Cube.toResidue D T k (Cube.residueLift D T x) = x := by
  rw [toResidue_of_mem (residueLift_mem x)]
  exact Quotient.out_eq x

theorem residueLift_sub_mem {k : ℕ} (y : Lat D T) :
    Cube.residueLift D T (Submodule.Quotient.mk y : Residue D T k) - y ∈ latPow D T k := by
  have h : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk y : Residue D T k)) :
      Residue D T k) = Submodule.Quotient.mk y := Quotient.out_eq _
  rw [mk_eq_mk_iff] at h
  exact h

theorem residueForm_mk (hOC : Algebra.OperatorCoefficients) (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (x y : Lat D T) :
    Cube.residueForm D T (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * Cube.scaledForm D T (lamInvP D x) y) := by
  unfold Cube.residueForm
  have hinv : Ring.inverse (lam D) = lamInvP D := lamInv_eq D
  rw [hinv]
  obtain ⟨a, ha, ea⟩ := residueLift_sub_mem (k := 1) x
  obtain ⟨b, hb, eb⟩ := residueLift_sub_mem (k := 1) y
  have hx1 : Cube.residueLift D T (Submodule.Quotient.mk x : Residue D T 1) =
      (x : SpaceP D.p D.n) + (lam D ^ 1) a := by
    rw [eq_comm, ← eq_sub_iff_add_eq']
    exact ea
  have hy1 : Cube.residueLift D T (Submodule.Quotient.mk y : Residue D T 1) =
      (y : SpaceP D.p D.n) + (lam D ^ 1) b := by
    rw [eq_comm, ← eq_sub_iff_add_eq']
    exact eb
  refine toZModP_congr (p_scaled_integral hT hOC x.2 y.2) ?_
  have h := levelPairing_indep hT 1 x.2 y.2 ha hb
  rw [levelPairing_eq, levelPairing_eq, pow_one, pow_one] at h
  rw [hx1, hy1, scaledForm_apply, scaledForm_apply]
  exact h

theorem residueForm_ofSpace (hOC : Algebra.OperatorCoefficients)
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (a b : Algebra.ResidueSpace D.Z (Cube.latSub D T)) :
    Cube.residueForm D T (ofSpace T a) (ofSpace T b) =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * Cube.scaledForm D T
        (lamInvP D (Quotient.out a : Cube.latSub D T)) (Quotient.out b : Cube.latSub D T)) := by
  conv_lhs => rw [← QuotientAddGroup.out_eq' a, ← QuotientAddGroup.out_eq' b, ofSpace_mk,
    ofSpace_mk]
  exact residueForm_mk hOC hT _ _

theorem torsionValue_betaS (hOC : Algebra.OperatorCoefficients)
    (hT : IsStableLatticeP D.p D.ρ D.Z T) {S : Type} [Fintype S] [DecidableEq S]
    (F G : Finset S → Algebra.ResidueSpace D.Z (Cube.latSub D T)) :
    Cube.torsionValue D.p (Algebra.betaS (Cube.scaledForm D T) D.Z (Cube.latSub D T) F G) =
      ∑ J, (-1) ^ (univ \ J).card *
        Cube.residueForm D T (ofSpace T (F J)) (ofSpace T (G (univ \ J))) := by
  set t : Finset S → ℚ_[D.p] := fun J => Cube.scaledForm D T
    (lamInvP D (Quotient.out (F J) : Cube.latSub D T)) (Quotient.out (G (univ \ J)) :
      Cube.latSub D T) with ht
  have hterm : ∀ J, Algebra.residuePairing (Cube.scaledForm D T) D.Z (Cube.latSub D T) (F J)
      (G (univ \ J)) = QuotientAddGroup.mk (t J) := by
    intro J
    unfold Algebra.residuePairing
    rw [levelPairing_cube, pow_one]
    rfl
  have hsum : Algebra.betaS (Cube.scaledForm D T) D.Z (Cube.latSub D T) F G =
      QuotientAddGroup.mk (∑ J, (((-1 : ℤ) ^ (univ \ J).card : ℤ) : ℚ_[D.p]) * t J) := by
    change _ = QuotientAddGroup.mk' _ _
    rw [map_sum]
    unfold Algebra.betaS Algebra.sqPair
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hterm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hpt : ∀ J, ‖(D.p : ℚ_[D.p]) * t J‖ ≤ 1 := fun J =>
    p_scaled_integral hT hOC (Quotient.out (F J)).2 (Quotient.out (G (univ \ J))).2
  have hdist : (D.p : ℚ_[D.p]) * ∑ J, (((-1 : ℤ) ^ (univ \ J).card : ℤ) : ℚ_[D.p]) * t J =
      ∑ J, (((-1 : ℤ) ^ (univ \ J).card : ℤ) : ℚ_[D.p]) * ((D.p : ℚ_[D.p]) * t J) := by
    rw [mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  have hb : ∀ J ∈ (univ : Finset (Finset S)),
      ‖(((-1 : ℤ) ^ (univ \ J).card : ℤ) : ℚ_[D.p]) * ((D.p : ℚ_[D.p]) * t J)‖ ≤ 1 :=
    fun J _ => norm_intCast_mul_le_one _ (hpt J)
  rw [hsum, torsionValue_mk (by rw [hdist]; exact norm_sum_le_one _ _ hb), hdist,
    toZModP_sum _ _ hb]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [toZModP_intCast_mul _ (hpt J), residueForm_ofSpace hOC hT]
  push_cast
  rfl

end Comparison

section Evaluation

variable {T : Set (SpaceP D.p D.n)}

theorem ofSpace_highPart {S : Type} [Fintype S] [DecidableEq S] (k : ℕ)
    (F : Finset S → Algebra.ResidueSpace D.Z (Cube.latSub D T)) (J : Finset S) :
    ofSpace T (Algebra.highPart k F J) = Algebra.highPart k (fun J => ofSpace T (F J)) J := by
  unfold Algebra.highPart
  split_ifs <;> simp

theorem card_position {m : ℕ} (hm : 3 ≤ m) : Fintype.card (Cube.Position m) = m := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem topPairing_evaluation (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
    (hT : IsStableLatticeP D.p D.ρ D.Z T) {m : ℕ}
    (hm : 3 ≤ m) (X Y : Cube.BoolVal D m)
    (hX : ∀ ε, X ε ∈ Lat D T) (hY : ∀ ε, Y ε ∈ Lat D T)
    (hXn : Algebra.NormalisedB D.Z (Cube.latSub D T) X)
    (hXh : Algebra.HighB D.Z (Cube.latSub D T) m X)
    (hYn : Algebra.NormalisedB D.Z (Cube.latSub D T) Y) :
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D T) D.Z m X Y) =
      ∑ J, (-1) ^ (univ \ J).card * Cube.residueForm D T
        (Algebra.highPart (m - 1) (Cube.boolResidue D T X) J)
        (Cube.boolResidue D T Y (univ \ J)) := by
  rw [(hBR D.p D.n D.Z (Cube.latSub D T) (Cube.scaledForm D T) (Cube.Position m) m D.cyclotomic
    (latSub_stable hT) (scaledForm_invariant hT) (scaledForm_integral hT) hm (card_position hm)
    X Y hX hY).2 hXn hXh hYn, torsionValue_betaS hOC hT]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hXr : (fun J => ofSpace T (Algebra.residueB D.Z (Cube.latSub D T) X J)) =
      Cube.boolResidue D T X := funext fun J => (boolResidue_eq X J).symm
  rw [ofSpace_highPart, hXr, boolResidue_eq Y]

theorem topPairing_high (hBR : Algebra.BooleanExpansion) (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {S : Type} [Fintype S] [DecidableEq S] {m : ℕ} (hm : 3 ≤ m) (hS : Fintype.card S = m)
    (X Y : Algebra.Cube S → SpaceP D.p D.n) (hX : ∀ ε, X ε ∈ Lat D T) (hY : ∀ ε, Y ε ∈ Lat D T)
    (hXh : Algebra.HighB D.Z (Cube.latSub D T) m X)
    (hYh : Algebra.HighB D.Z (Cube.latSub D T) m Y) :
    Algebra.topPairing (Cube.scaledForm D T) D.Z m X Y = 0 :=
  (hBR D.p D.n D.Z (Cube.latSub D T) (Cube.scaledForm D T) S m D.cyclotomic
    (latSub_stable hT) (scaledForm_invariant hT) (scaledForm_integral hT) hm hS X Y hX hY).1
    hXh hYh

end Evaluation

end B0199.Moment.Local
