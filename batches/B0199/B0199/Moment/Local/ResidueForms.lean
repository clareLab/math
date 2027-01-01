module

public import B0199.Moment.Local.CubePositions
public import B0199.Moment.Local.SectionAssembly
public import B0199.Moment.Algebra.SquareZero
public import B0199.Moment.Main.LevelSign
public import Mathlib.Algebra.Module.ZMod

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum}

section SquareZero

variable {S R M : Type} [Fintype S] [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]

theorem sqAct_comp (ρ ρ' : M →ₗ[R] M) (η η' : S → R) (X : Finset S → M) :
    Algebra.sqAct ρ η (Algebra.sqAct ρ' η' X) = Algebra.sqAct (ρ ∘ₗ ρ') (η + η') X := by
  funext T
  simp only [Algebra.sqAct_eq, map_sum, map_smul, smul_sum, smul_smul]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← sum_smul]
  congr 1
  by_cases hB : B ⊆ T
  · simp only [hB, ↓reduceIte]
    rw [show (η + η') = fun i => η' i + η i from funext fun i => add_comm _ _, prod_add]
    have e : ∑ A, (if A ⊆ T then ∏ i ∈ T \ A, η i else 0) *
        (if B ⊆ A then ∏ i ∈ A \ B, η' i else 0) =
        ∑ A ∈ univ.filter (fun A => B ⊆ A ∧ A ⊆ T), (∏ i ∈ T \ A, η i) * ∏ i ∈ A \ B, η' i := by
      rw [sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h1 : A ⊆ T <;> by_cases h2 : B ⊆ A <;> simp [h1, h2]
    rw [e]
    refine Finset.sum_nbij' (fun A => A \ B) (fun C => B ∪ C) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      simp only [mem_powerset]
      exact sdiff_subset_sdiff hA.2 le_rfl
    · intro C hC
      simp only [mem_powerset] at hC
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨subset_union_left, union_subset hB (hC.trans sdiff_subset)⟩
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      exact union_sdiff_of_subset hA.1
    · intro C hC
      simp only [mem_powerset] at hC
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hC disjoint_sdiff_self_left)
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      have e1 : T \ A = (T \ B) \ (A \ B) := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun h => h2 (hA.1 h)⟩, fun h => h2 h.1⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      rw [e1, mul_comm]
  · simp only [hB, ↓reduceIte]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases h1 : A ⊆ T
    · have h2 : ¬ B ⊆ A := fun h => hB (h.trans h1)
      simp [h2]
    · simp [h1]

end SquareZero

section Forms

variable {T : Set (SpaceP D.p D.n)}

noncomputable instance residueModule (T : Set (SpaceP D.p D.n)) :
    Module (ZMod D.p) (Residue D T 1) :=
  AddCommGroup.zmodModule (residue_nsmul_eq_zero T)

theorem zmod_smul_residue (a : ZMod D.p) (x : Residue D T 1) : a • x = a.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact Nat.cast_smul_eq_nsmul (ZMod D.p) a.val x

theorem toZModP_padic_mul (a : ℤ_[D.p]) {x : ℚ_[D.p]} (hx : ‖x‖ ≤ 1) :
    Cube.toZModP D.p ((a : ℚ_[D.p]) * x) = PadicInt.toZMod a * Cube.toZModP D.p x := by
  have h := toZModP_coe (D := D) (a * (show ℤ_[D.p] from ⟨x, hx⟩))
  have h2 := toZModP_coe (D := D) (show ℤ_[D.p] from ⟨x, hx⟩)
  rw [map_mul, ← h2] at h
  exact h

variable (hOC : Algebra.OperatorCoefficients) (hT : IsStableLatticeP D.p D.ρ D.Z T)
include hOC hT

theorem rf_mk (x y : Lat D T) :
    Cube.residueForm D T (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Cube.toZModP D.p ((D.p : ℚ_[D.p]) * Cube.scaledForm D T (lamInvP D x) y) :=
  residueForm_mk hOC hT x y

theorem rf_add_left (x x' y : Residue D T 1) :
    Cube.residueForm D T (x + x') y = Cube.residueForm D T x y + Cube.residueForm D T x' y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_add, rf_mk hOC hT, rf_mk hOC hT, rf_mk hOC hT,
    ← toZModP_add (p_scaled_integral hT hOC a.2 b.2) (p_scaled_integral hT hOC a'.2 b.2)]
  congr 1
  rw [Submodule.coe_add, map_add, map_add, LinearMap.add_apply]
  ring

theorem rf_add_right (x y y' : Residue D T 1) :
    Cube.residueForm D T x (y + y') = Cube.residueForm D T x y + Cube.residueForm D T x y' := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ y'
  rw [← Submodule.Quotient.mk_add, rf_mk hOC hT, rf_mk hOC hT, rf_mk hOC hT,
    ← toZModP_add (p_scaled_integral hT hOC a.2 b.2) (p_scaled_integral hT hOC a.2 b'.2)]
  congr 1
  rw [Submodule.coe_add, map_add]
  ring

theorem rf_zero_left (y : Residue D T 1) : Cube.residueForm D T 0 y = 0 := by
  have h := rf_add_left hOC hT 0 0 y
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem rf_zero_right (x : Residue D T 1) : Cube.residueForm D T x 0 = 0 := by
  have h := rf_add_right hOC hT x 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem rf_nsmul_left (n : ℕ) (x y : Residue D T 1) :
    Cube.residueForm D T (n • x) y = n * Cube.residueForm D T x y := by
  induction n with
  | zero => rw [zero_smul, rf_zero_left hOC hT, Nat.cast_zero, zero_mul]
  | succ n ih => rw [succ_nsmul, rf_add_left hOC hT, ih]; push_cast; ring

theorem rf_nsmul_right (n : ℕ) (x y : Residue D T 1) :
    Cube.residueForm D T x (n • y) = n * Cube.residueForm D T x y := by
  induction n with
  | zero => rw [zero_smul, rf_zero_right hOC hT, Nat.cast_zero, zero_mul]
  | succ n ih => rw [succ_nsmul, rf_add_right hOC hT, ih]; push_cast; ring

theorem rf_smul_left (a : ZMod D.p) (x y : Residue D T 1) :
    Cube.residueForm D T (a • x) y = a * Cube.residueForm D T x y := by
  rw [zmod_smul_residue, rf_nsmul_left hOC hT, ZMod.natCast_zmod_val]

theorem rf_smul_right (a : ZMod D.p) (x y : Residue D T 1) :
    Cube.residueForm D T x (a • y) = a * Cube.residueForm D T x y := by
  rw [zmod_smul_residue, rf_nsmul_right hOC hT, ZMod.natCast_zmod_val]

theorem rf_neg_left (x y : Residue D T 1) :
    Cube.residueForm D T (-x) y = -Cube.residueForm D T x y := by
  rw [eq_neg_iff_add_eq_zero, ← rf_add_left hOC hT, neg_add_cancel, rf_zero_left hOC hT]

theorem rf_sub_left (x x' y : Residue D T 1) :
    Cube.residueForm D T (x - x') y = Cube.residueForm D T x y - Cube.residueForm D T x' y := by
  rw [sub_eq_add_neg, rf_add_left hOC hT, rf_neg_left hOC hT, ← sub_eq_add_neg]

theorem rf_neg_right (x y : Residue D T 1) :
    Cube.residueForm D T x (-y) = -Cube.residueForm D T x y := by
  rw [eq_neg_iff_add_eq_zero, ← rf_add_right hOC hT, neg_add_cancel, rf_zero_right hOC hT]

theorem rf_sub_right (x y y' : Residue D T 1) :
    Cube.residueForm D T x (y - y') = Cube.residueForm D T x y - Cube.residueForm D T x y' := by
  rw [sub_eq_add_neg, rf_add_right hOC hT, rf_neg_right hOC hT, ← sub_eq_add_neg]

@[expose] noncomputable def rfBilin : Residue D T 1 →ₗ[ZMod D.p] Residue D T 1 →ₗ[ZMod D.p]
    ZMod D.p :=
  LinearMap.mk₂ (ZMod D.p) (Cube.residueForm D T) (rf_add_left hOC hT)
    (fun a x y => by rw [rf_smul_left hOC hT, smul_eq_mul]) (rf_add_right hOC hT)
    (fun a x y => by rw [rf_smul_right hOC hT, smul_eq_mul])

theorem rfBilin_apply (x y : Residue D T 1) :
    rfBilin hOC hT x y = Cube.residueForm D T x y := rfl

theorem rf_residueAct (g : Gal(D.L/D.F)) (x y : Residue D T 1) :
    Cube.residueForm D T (residueAct D T 1 g x) (residueAct D T 1 g y) =
      cyclotomicModP D g * Cube.residueForm D T x y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Cube.residueForm D T (Submodule.Quotient.mk ⟨D.ρ g a, lat_rho D T g a a.2⟩)
    (Submodule.Quotient.mk ⟨D.ρ g b, lat_rho D T g b b.2⟩) = _
  have key : D.β (formScale D T (lamInvP D (D.ρ g a))) (D.ρ g b) =
      (cyclotomicP D.p D.L g : ℚ_[D.p]) * D.β (formScale D T (lamInvP D a)) b := by
    rw [← mul_apply_eq_comp (lamInvP D), (lamInvP_commute_rho D g).eq, mul_apply_eq_comp,
      ← mul_apply_eq_comp (formScale D T), (formScale_commute_rho hT g).eq,
      mul_apply_eq_comp, D.cyc]
  rw [rf_mk hOC hT, rf_mk hOC hT, cyclotomicModP, ← toZModP_padic_mul _
    (p_scaled_integral hT hOC a.2 b.2)]
  show Cube.toZModP D.p ((D.p : ℚ_[D.p]) * D.β (formScale D T (lamInvP D (D.ρ g a))) (D.ρ g b)) =
    Cube.toZModP D.p ((cyclotomicP D.p D.L g : ℚ_[D.p]) *
      ((D.p : ℚ_[D.p]) * D.β (formScale D T (lamInvP D a)) b))
  rw [key]
  ring_nf

theorem rf_symm (x y : Residue D T 1) :
    Cube.residueForm D T y x = ((levelSign D T : ℤ) : ZMod D.p) * Cube.residueForm D T x y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [rf_mk hOC hT, rf_mk hOC hT, ← toZModP_intCast_mul _ (p_scaled_integral hT hOC a.2 b.2)]
  have ha : lam D (lamInvP D a) ∈ T := by
    rw [← mul_apply_eq_comp, mul_lamInvP, one_apply_eq_self]
    exact B0199.Moment.lat_subset hT a.2
  have hb : lam D (lamInvP D b) ∈ T := by
    rw [← mul_apply_eq_comp, mul_lamInvP, one_apply_eq_self]
    exact B0199.Moment.lat_subset hT b.2
  have h := B0199.Moment.levelSign_spec D hT (lamInvP D a) (lamInvP D b) ha hb
  rw [← mul_apply_eq_comp (lam D), mul_lamInvP, one_apply_eq_self, ← mul_apply_eq_comp (lam D),
    mul_lamInvP, one_apply_eq_self, zsmul_eq_mul] at h
  set σ : ℚ_[D.p] := ((levelSign D T : ℤ) : ℚ_[D.p])
  set A := D.β (formScale D T (lamInvP D b)) a
  set X := D.β (formScale D T (lamInvP D a)) b
  have hX : ‖(D.p : ℚ_[D.p]) * X‖ ≤ 1 := p_scaled_integral hT hOC a.2 b.2
  have e1 : σ * ((D.p : ℚ_[D.p]) * X) = (D.p : ℚ_[D.p]) * (σ * X) := by ring
  have hσX : ‖(D.p : ℚ_[D.p]) * (σ * X)‖ ≤ 1 := by
    rw [← e1]
    exact norm_intCast_mul_le_one _ hX
  show Cube.toZModP D.p ((D.p : ℚ_[D.p]) * A) = Cube.toZModP D.p (σ * ((D.p : ℚ_[D.p]) * X))
  rw [e1]
  refine toZModP_congr hσX ?_
  rw [QuotientAddGroup.eq]
  have e : -A + σ * X = -(A - σ * X) := by ring
  rw [e]
  exact neg_mem ((PadicInt.mem_subring_iff (p := D.p)).mpr h)

end Forms

section Prefix

variable {T : Set (SpaceP D.p D.n)}

@[expose] noncomputable def residueActLin (g : Gal(D.L/D.F)) :
    Residue D T 1 →ₗ[ZMod D.p] Residue D T 1 :=
  (residueAct D T 1 g).toAddMonoidHom.toZModLinearMap D.p

theorem residueActLin_apply (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    residueActLin g x = residueAct D T 1 g x := rfl

theorem residueAct_mul' (g h : Gal(D.L/D.F)) (x : Residue D T 1) :
    residueAct D T 1 (g * h) x = residueAct D T 1 g (residueAct D T 1 h x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk ⟨D.ρ (g * h) y, _⟩ : Residue D T 1) =
    Submodule.Quotient.mk ⟨D.ρ g (D.ρ h y), _⟩
  congr 2
  rw [map_mul]
  rfl

theorem sqActRes_eq_sqAct {S : Type} [DecidableEq S] (g : Gal(D.L/D.F)) (c : S → ZMod D.p)
    (R : Finset S → Residue D T 1) :
    sqActRes T g c R = Algebra.sqAct (residueActLin g) c R := by
  funext J
  unfold sqActRes Algebra.sqAct
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [zmod_smul_residue]
  rfl

theorem prefixActionP_eq {t : ℕ} (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F))
    (f : PrefixRingP D T t) :
    prefixActionP D T η g f = sqActRes T g (fun i => η i g) f := rfl

variable (hOC : Algebra.OperatorCoefficients) (hT : IsStableLatticeP D.p D.ρ D.Z T)
include hOC hT

theorem prefixForm_eq {t : ℕ} (X Y : PrefixRingP D T t) :
    Cube.prefixForm D T t X Y = Algebra.restrictedPair (rfBilin hOC hT) univ X Y := by
  unfold Cube.prefixForm Algebra.restrictedPair
  rw [LinearMap.mk₂_apply, powerset_univ]
  rfl

theorem prefixForm_eq_betaR {t : ℕ} (X Y : PrefixRingP D T t) :
    Cube.prefixForm D T t X Y = Algebra.betaR (rfBilin hOC hT) X Y := by
  unfold Cube.prefixForm Algebra.betaR Algebra.sqPair
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

theorem prefixForm_sqActRes {t : ℕ} (g : Gal(D.L/D.F)) (c : Fin t → ZMod D.p)
    (X Y : PrefixRingP D T t) :
    Cube.prefixForm D T t (sqActRes T g c X) (sqActRes T g c Y) =
      cyclotomicModP D g * Cube.prefixForm D T t X Y := by
  rw [prefixForm_eq_betaR hOC hT, prefixForm_eq_betaR hOC hT, sqActRes_eq_sqAct,
    sqActRes_eq_sqAct]
  exact (Algebra.squareZeroForm (ZMod D.p) (Residue D T 1) (Fin t) (rfBilin hOC hT)
    (residueActLin g) (cyclotomicModP D g) ((levelSign D T : ℤ) : ZMod D.p) c
    (fun x y => rf_residueAct hOC hT g x y) (fun x y => rf_symm hOC hT x y) X Y).1

theorem prefixForm_symm {t : ℕ} (X Y : PrefixRingP D T t) :
    Cube.prefixForm D T t Y X =
      ((levelSign D T : ℤ) : ZMod D.p) * (-1) ^ t * Cube.prefixForm D T t X Y := by
  rw [prefixForm_eq_betaR hOC hT, prefixForm_eq_betaR hOC hT]
  have h := (Algebra.squareZeroForm (ZMod D.p) (Residue D T 1) (Fin t) (rfBilin hOC hT)
    (residueActLin 1) 1 ((levelSign D T : ℤ) : ZMod D.p) 0
    (fun x y => by
      rw [rfBilin_apply, rfBilin_apply, residueActLin_apply, residueActLin_apply,
        rf_residueAct hOC hT, cyclotomicModP_one])
    (fun x y => rf_symm hOC hT x y) X Y).2
  rw [Fintype.card_fin] at h
  exact h

end Prefix

end B0199.Moment.Local
