module

public import B0199.Moment.Means.LevelSign
public import B0199.Moment.Means.ActionLaws

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable (D : Datum) (T : Set (SpaceP D.p D.n))

def formValue (X Y : SpaceP D.p D.n) : ZMod D.p :=
  toZModP D.p (D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D X)) Y)

theorem toZModP_neg {a : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) : toZModP D.p (-a) = -toZModP D.p a := by
  have h := toZModP_add D ha (by rwa [norm_neg])
  rw [add_neg_cancel] at h
  have h0 : toZModP D.p 0 = 0 := by
    have := toZModP_coe D 0
    rwa [PadicInt.coe_zero, map_zero] at this
  rw [h0] at h
  linear_combination -h

theorem toZModP_sub {a b : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    toZModP D.p (a - b) = toZModP D.p a - toZModP D.p b := by
  rw [sub_eq_add_neg, toZModP_add D ha (by rwa [norm_neg]), toZModP_neg D hb, sub_eq_add_neg]

theorem toZModP_mul {a b : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    toZModP D.p (a * b) = toZModP D.p a * toZModP D.p b := by
  obtain ⟨a, rfl⟩ : ∃ x : ℤ_[D.p], (x : ℚ_[D.p]) = a := ⟨Padic.lift a ha, PadicInt.coe_lift ha⟩
  obtain ⟨b, rfl⟩ : ∃ x : ℤ_[D.p], (x : ℚ_[D.p]) = b := ⟨Padic.lift b hb, PadicInt.coe_lift hb⟩
  rw [← PadicInt.coe_mul, toZModP_coe, toZModP_coe, toZModP_coe, map_mul]

theorem norm_units_smul (σ : ℤˣ) (z : ℚ_[D.p]) : ‖(σ : ℤ) • z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or σ with h | h <;> simp [h]

theorem commute_formScale_rho (hfs : Main.FormScaleSpec) (hT : T ∈ lowLattices D)
    (g : Gal(D.L/D.F)) : Commute (formScale D T) (D.ρ g) := by
  obtain ⟨hc, -⟩ := hfs D T hT
  have hle : Algebra.adjoin ℚ_[D.p] {D.Z} ≤ Subalgebra.centralizer ℚ_[D.p] {D.ρ g} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((Subalgebra.mem_centralizer_iff
      ℚ_[D.p]).mpr fun g' hg' => by rw [Set.mem_singleton_iff.mp hg']; exact (D.commute g).symm))
  exact (((Subalgebra.mem_centralizer_iff ℚ_[D.p]).mp (hle hc)) _ rfl).symm

theorem lamInv_rho (g : Gal(D.L/D.F)) (y : SpaceP D.p D.n) :
    lamInv D (D.ρ g y) = D.ρ g (lamInv D y) := by
  apply lam_injective D
  rw [lam_lamInv]
  have h := (rho_commute_lam D g).eq
  have e := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (lamInv D y)) h
  simp only [mul_apply_eq_comp] at e
  rw [← e, lam_lamInv]

variable {D T}

section Laws

variable (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) (hT : T ∈ lowLattices D)
include hfs hll hT

theorem formValue_norm {X Y : SpaceP D.p D.n} (hX : X ∈ Lat D T) (hY : Y ∈ Lat D T) :
    ‖D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D X)) Y‖ ≤ 1 := by
  obtain ⟨-, -, hint, -, -⟩ := hfs D T hT
  have hstab := (hll D).1 T hT
  exact hint _ (lat_subset D T hstab (p_smul_lamInv_mem D T hX)) _ (lat_subset D T hstab hY)

theorem formValue_lam_left {X Y v : SpaceP D.p D.n} (hX : X ∈ Lat D T) (hY : Y ∈ Lat D T)
    (hv : v ∈ Lat D T) : formValue D T (X + lam D v) Y = formValue D T X Y := by
  obtain ⟨-, -, hint, -, -⟩ := hfs D T hT
  have hstab := (hll D).1 T hT
  have hv1 : ‖D.β (formScale D T v) Y‖ ≤ 1 :=
    hint _ (lat_subset D T hstab hv) _ (lat_subset D T hstab hY)
  have e : D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (X + lam D v))) Y =
      D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D X)) Y +
        (D.p : ℚ_[D.p]) * D.β (formScale D T v) Y := by
    rw [map_add, lamInv_lam, smul_add, map_add, map_add, LinearMap.add_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold formValue
  rw [e, toZModP_add D (formValue_norm hfs hll hT hX hY) (norm_p_mul_le D hv1),
    toZModP_p_mul D hv1, add_zero]

theorem formValue_lam_right (hls : Main.LevelSignSpec) {X Y w : SpaceP D.p D.n}
    (hX : X ∈ Lat D T) (hY : Y ∈ Lat D T) (hw : w ∈ Lat D T) :
    formValue D T X (Y + lam D w) = formValue D T X Y := by
  obtain ⟨-, -, hint, -, -⟩ := hfs D T hT
  have hstab := (hll D).1 T hT
  have hs := hls D T hT (lamInv D X) w (by rw [lam_lamInv]; exact lat_subset D T hstab hX)
    (lat_subset D T hstab (lat_lam D T w hw))
  rw [lam_lamInv] at hs
  have h1 : ‖D.β (formScale D T w) X‖ ≤ 1 :=
    hint _ (lat_subset D T hstab hw) _ (lat_subset D T hstab hX)
  have hz : ‖D.β (formScale D T (lamInv D X)) (lam D w)‖ ≤ 1 := by
    rw [← norm_units_smul D (levelSign D T)]
    have e : ((levelSign D T : ℤ) • D.β (formScale D T (lamInv D X)) (lam D w)) =
        D.β (formScale D T w) X + -(D.β (formScale D T w) X -
          (levelSign D T : ℤ) • D.β (formScale D T (lamInv D X)) (lam D w)) := by ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le h1 ?_)
    rwa [norm_neg]
  have e : D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D X)) (Y + lam D w) =
      D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D X)) Y +
        (D.p : ℚ_[D.p]) * D.β (formScale D T (lamInv D X)) (lam D w) := by
    rw [map_add]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold formValue
  rw [e, toZModP_add D (formValue_norm hfs hll hT hX hY) (norm_p_mul_le D hz),
    toZModP_p_mul D hz, add_zero]

end Laws

theorem exists_lam_of_mk_eq {a b : Lat D T}
    (h : (Submodule.Quotient.mk a : Residue D T 1) = Submodule.Quotient.mk b) :
    ∃ v ∈ Lat D T, (a : SpaceP D.p D.n) = b + lam D v := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v, hv⟩ := h
  refine ⟨v, v.2, ?_⟩
  have e := congrArg Subtype.val hv
  rw [pow_one] at e
  change lam D v = (a : SpaceP D.p D.n) - b at e
  rw [e]
  abel

theorem levelSign_sq :
    ((levelSign D T : ℤ) : ZMod D.p) * ((levelSign D T : ℤ) : ZMod D.p) = 1 := by
  rcases Int.units_eq_one_or (levelSign D T) with h | h <;> simp [h]

theorem mk_residueLift (x : Residue D T 1) :
    (Submodule.Quotient.mk (Quotient.out x) : Residue D T 1) = x :=
  Quotient.out_eq' x

section Laws

variable (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) (hls : Main.LevelSignSpec)
  (hT : T ∈ lowLattices D)
include hfs hll hls hT

theorem residueForm_mk (a b : Lat D T) :
    residueForm D T (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      formValue D T a b := by
  rw [residueForm_eq]
  obtain ⟨v, hv, ev⟩ := exists_lam_of_mk_eq (T := T)
    (mk_residueLift (Submodule.Quotient.mk a : Residue D T 1))
  obtain ⟨w, hw, ew⟩ := exists_lam_of_mk_eq (T := T)
    (mk_residueLift (Submodule.Quotient.mk b : Residue D T 1))
  change formValue D T (residueLift D T (Submodule.Quotient.mk a : Residue D T 1))
    (residueLift D T (Submodule.Quotient.mk b : Residue D T 1)) = _
  unfold residueLift
  rw [ev, ew, formValue_lam_left hfs hll hT a.2 (add_mem b.2 (lat_lam D T _ hw)) hv,
    formValue_lam_right hfs hll hT hls a.2 b.2 hw]

theorem residueForm_symm (x y : Residue D T 1) :
    residueForm D T y x = ((levelSign D T : ℤ) : ZMod D.p) * residueForm D T x y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [residueForm_mk hfs hll hls hT, residueForm_mk hfs hll hls hT]
  have hstab := (hll D).1 T hT
  have hs := hls D T hT (lamInv D a) (lamInv D b)
    (by rw [lam_lamInv]; exact lat_subset D T hstab a.2)
    (by rw [lam_lamInv]; exact lat_subset D T hstab b.2)
  rw [lam_lamInv, lam_lamInv, zsmul_eq_mul] at hs
  set σ : ℚ_[D.p] := ((levelSign D T : ℤ) : ℚ_[D.p]) with hσ
  set A := D.β (formScale D T (lamInv D b)) a with hA
  set B := D.β (formScale D T (lamInv D a)) b with hB
  have eA : D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D b)) a = (D.p : ℚ_[D.p]) * A := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have eB : D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D a)) b = (D.p : ℚ_[D.p]) * B := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have nA : ‖(D.p : ℚ_[D.p]) * A‖ ≤ 1 := eA ▸ formValue_norm hfs hll hT b.2 a.2
  have nB : ‖(D.p : ℚ_[D.p]) * B‖ ≤ 1 := eB ▸ formValue_norm hfs hll hT a.2 b.2
  have nσ : ‖σ‖ ≤ 1 := by
    rcases Int.units_eq_one_or (levelSign D T) with h | h <;> simp [hσ, h]
  have cσ : toZModP D.p σ = ((levelSign D T : ℤ) : ZMod D.p) := by
    have e := toZModP_coe D ((levelSign D T : ℤ) : ℤ_[D.p])
    rw [PadicInt.coe_intCast, map_intCast] at e
    exact e
  have key : (D.p : ℚ_[D.p]) * A = σ * ((D.p : ℚ_[D.p]) * B) +
      (D.p : ℚ_[D.p]) * (A - σ * B) := by ring
  have nσB : ‖σ * ((D.p : ℚ_[D.p]) * B)‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖σ‖ * ‖(D.p : ℚ_[D.p]) * B‖ ≤ 1 * 1 := mul_le_mul nσ nB (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold formValue
  rw [eA, eB, key, toZModP_add D nσB (norm_p_mul_le D hs), toZModP_p_mul D hs, add_zero,
    toZModP_mul D nσ nB, cσ]

theorem residueForm_add_right (x y y' : Residue D T 1) :
    residueForm D T x (y + y') = residueForm D T x y + residueForm D T x y' := by
  rw [residueForm_symm hfs hll hls hT (y + y') x, residueForm_add D T hfs hll hT,
    residueForm_symm hfs hll hls hT x y, residueForm_symm hfs hll hls hT x y']
  linear_combination (residueForm D T x y + residueForm D T x y') * levelSign_sq (D := D) (T := T)

theorem residueForm_act (g : Gal(D.L/D.F)) (x y : Residue D T 1) :
    residueForm D T (residueAct D T 1 g x) (residueAct D T 1 g y) =
      cyclotomicModP D g * residueForm D T x y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [residueAct_mk, residueAct_mk, residueForm_mk hfs hll hls hT,
    residueForm_mk hfs hll hls hT]
  change formValue D T (D.ρ g a) (D.ρ g b) = _
  have hc := commute_formScale_rho D T hfs hT g
  have e1 : formScale D T ((D.p : ℚ_[D.p]) • lamInv D (D.ρ g a)) =
      D.ρ g (formScale D T ((D.p : ℚ_[D.p]) • lamInv D a)) := by
    rw [lamInv_rho, ← map_smul]
    have := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) =>
      f ((D.p : ℚ_[D.p]) • lamInv D a)) hc.eq
    simpa only [mul_apply_eq_comp] using this
  unfold formValue
  rw [e1, D.cyc g, toZModP_mul D (PadicInt.norm_le_one _) (formValue_norm hfs hll hT a.2 b.2),
    toZModP_coe]
  rfl

end Laws

end B0199.Moment.Means
