module

public import B0199.Moment.Means.ControlReduction
public import B0199.Moment.Means.InactiveLabels
public import B0199.Moment.Means.ResidueFinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable (D : Datum)

theorem inverse_lam : Ring.inverse (lam D) = lamInv D := by
  let U : (Module.End ℚ_[D.p] (SpaceP D.p D.n))ˣ :=
    ⟨lam D, lamInv D, LinearMap.ext fun y => lam_lamInv D y,
      LinearMap.ext fun y => lamInv_lam D y⟩
  exact Ring.inverse_unit U

theorem p_smul_lamInv (y : SpaceP D.p D.n) :
    (D.p : ℚ_[D.p]) • lamInv D y = -∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y := by
  have hp : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
  rw [lamInv, LinearMap.neg_apply, LinearMap.smul_apply, smul_neg, smul_smul,
    mul_inv_cancel₀ hp, one_smul]
  simp only [LinearMap.sum_apply]

theorem norm_p_le_one : ‖(D.p : ℚ_[D.p])‖ ≤ 1 := by
  rw [Padic.norm_p]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast D.prime.out.one_lt.le)

variable (T : Set (SpaceP D.p D.n))

theorem p_smul_lamInv_mem {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    (D.p : ℚ_[D.p]) • lamInv D y ∈ Lat D T := by
  rw [p_smul_lamInv]
  exact neg_mem (sum_mem fun i _ => sum_mem fun j _ => lat_Z_pow D T j y hy)

theorem toZModP_coe (x : ℤ_[D.p]) : toZModP D.p (x : ℚ_[D.p]) = PadicInt.toZMod x := by
  unfold toZModP
  split
  · rfl
  · exact absurd x.norm_le_one ‹_›

theorem toZModP_add {a b : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    toZModP D.p (a + b) = toZModP D.p a + toZModP D.p b := by
  obtain ⟨a, rfl⟩ : ∃ x : ℤ_[D.p], (x : ℚ_[D.p]) = a := ⟨Padic.lift a ha, PadicInt.coe_lift ha⟩
  obtain ⟨b, rfl⟩ : ∃ x : ℤ_[D.p], (x : ℚ_[D.p]) = b := ⟨Padic.lift b hb, PadicInt.coe_lift hb⟩
  rw [← PadicInt.coe_add, toZModP_coe, toZModP_coe, toZModP_coe, map_add]

theorem norm_p_mul_le {a : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) : ‖(D.p : ℚ_[D.p]) * a‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖(D.p : ℚ_[D.p])‖ * ‖a‖ ≤ 1 * 1 :=
        mul_le_mul (norm_p_le_one D) ha (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem toZModP_p_mul {a : ℚ_[D.p]} (ha : ‖a‖ ≤ 1) : toZModP D.p ((D.p : ℚ_[D.p]) * a) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ x : ℤ_[D.p], (x : ℚ_[D.p]) = a := ⟨Padic.lift a ha, PadicInt.coe_lift ha⟩
  have e : (D.p : ℚ_[D.p]) * (a : ℚ_[D.p]) = (((D.p : ℤ_[D.p]) * a : ℤ_[D.p]) : ℚ_[D.p]) := by
    push_cast
    ring
  rw [e, toZModP_coe, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem residueForm_eq (x y : Residue D T 1) :
    residueForm D T x y = toZModP D.p (D.β (formScale D T ((D.p : ℚ_[D.p]) •
      lamInv D (residueLift D T x))) (residueLift D T y)) := by
  unfold residueForm
  rw [inverse_lam]
  congr 1
  show (D.p : ℚ_[D.p]) * D.β (formScale D T (lamInv D (residueLift D T x))) (residueLift D T y) =
    _
  rw [map_smul, LinearMap.map_smul₂, smul_eq_mul]

theorem residueForm_add (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec)
    (hT : T ∈ lowLattices D) (x x' y : Residue D T 1) :
    residueForm D T (x + x') y = residueForm D T x y + residueForm D T x' y := by
  obtain ⟨-, -, hint, -, -⟩ := hfs D T hT
  have hstab := (hll D).1 T hT
  have hsub : ∀ z ∈ Lat D T, z ∈ T := fun z hz => lat_subset D T hstab hz
  have hlift : ∀ z : Residue D T 1, residueLift D T z ∈ Lat D T :=
    fun z => (Quotient.out z : Lat D T).2
  have hw : ∃ v ∈ Lat D T, lam D v =
      residueLift D T x + residueLift D T x' - residueLift D T (x + x') := by
    have hmk : (Submodule.Quotient.mk (Quotient.out x + Quotient.out x' -
        Quotient.out (x + x')) : Residue D T 1) = 0 := by
      have h1 : (Submodule.Quotient.mk (Quotient.out x) : Residue D T 1) = x := Quotient.out_eq' x
      have h2 : (Submodule.Quotient.mk (Quotient.out x') : Residue D T 1) = x' :=
        Quotient.out_eq' x'
      have h3 : (Submodule.Quotient.mk (Quotient.out (x + x')) : Residue D T 1) = x + x' :=
        Quotient.out_eq' (x + x')
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, h1, h2, h3, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨v, hv⟩ := hmk
    refine ⟨v, v.2, ?_⟩
    have e := congrArg Subtype.val hv
    rw [pow_one] at e
    exact e
  obtain ⟨v, hv, hvw⟩ := hw
  have hterm : ∀ z : Residue D T 1, ‖D.β (formScale D T ((D.p : ℚ_[D.p]) •
      lamInv D (residueLift D T z))) (residueLift D T y)‖ ≤ 1 :=
    fun z => hint _ (hsub _ (p_smul_lamInv_mem D T (hlift z))) _ (hsub _ (hlift y))
  have hv1 : ‖D.β (formScale D T v) (residueLift D T y)‖ ≤ 1 :=
    hint _ (hsub _ hv) _ (hsub _ (hlift y))
  have e : lamInv D (residueLift D T x) + lamInv D (residueLift D T x') =
      lamInv D (residueLift D T (x + x')) + v := by
    rw [← map_add, ← lamInv_lam D v, hvw, ← map_add]
    congr 1
    abel
  have e2 : (D.p : ℚ_[D.p]) • lamInv D (residueLift D T x) +
      (D.p : ℚ_[D.p]) • lamInv D (residueLift D T x') =
      (D.p : ℚ_[D.p]) • lamInv D (residueLift D T (x + x')) + (D.p : ℚ_[D.p]) • v := by
    rw [← smul_add, e, smul_add]
  have hsplit : D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (residueLift D T x)))
        (residueLift D T y) +
      D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (residueLift D T x')))
        (residueLift D T y) =
      D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (residueLift D T (x + x'))))
        (residueLift D T y) + (D.p : ℚ_[D.p]) * D.β (formScale D T v) (residueLift D T y) := by
    calc _ = D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (residueLift D T x) +
          (D.p : ℚ_[D.p]) • lamInv D (residueLift D T x'))) (residueLift D T y) := by
          rw [map_add, map_add, LinearMap.add_apply]
      _ = D.β (formScale D T ((D.p : ℚ_[D.p]) • lamInv D (residueLift D T (x + x')) +
          (D.p : ℚ_[D.p]) • v)) (residueLift D T y) := by rw [e2]
      _ = _ := by
          rw [map_add, map_add, LinearMap.add_apply, map_smul (formScale D T) (D.p : ℚ_[D.p]) v,
            LinearMap.map_smul₂, smul_eq_mul]
  have hpv := norm_p_mul_le D hv1
  rw [residueForm_eq, residueForm_eq, residueForm_eq, ← toZModP_add D (hterm x) (hterm x'),
    hsplit, toZModP_add D (hterm (x + x')) hpv, toZModP_p_mul D hv1, add_zero]

theorem residueFormAdditive_of (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) :
    ResidueFormAdditive :=
  fun D T hT x x' y => residueForm_add D T hfs hll hT x x' y

end B0199.Moment.Means
