module

public import B0199.Moment.Means.FormScale
public import B0198.RamifiedCharacters.Algebra.IrreducibleLattices
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Polynomial

variable (D : Datum)

def intOp : ℤ_[D.p][X] →+* Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
  (aeval (lam D)).toRingHom.comp (mapRingHom PadicInt.Coe.ringHom)

theorem intOp_apply (P : ℤ_[D.p][X]) :
    intOp D P = aeval (lam D) (P.map PadicInt.Coe.ringHom) := rfl

theorem intOp_X : intOp D X = lam D := by
  rw [intOp_apply, map_X, aeval_X]

theorem intOp_C (a : ℤ_[D.p]) : intOp D (C a) = (a : ℚ_[D.p]) • 1 := by
  rw [intOp_apply, map_C, aeval_C]
  exact Algebra.algebraMap_eq_smul_one _

theorem intOp_comp (P Q : ℤ_[D.p][X]) :
    intOp D (P.comp Q) = aeval (intOp D Q) (P.map PadicInt.Coe.ringHom) := by
  rw [intOp_apply, Polynomial.map_comp, aeval_comp]
  rfl

theorem Z_eq_intOp : D.Z = intOp D (X + 1) := by
  rw [map_add, map_one, intOp_X, lam, sub_add_cancel]

theorem natCast_coe (k : ℕ) : (((k : ℤ_[D.p])) : ℚ_[D.p]) = (k : ℚ_[D.p]) := by
  simp

variable (T : Set (SpaceP D.p D.n))

theorem coe_smul_mem_lat (a : ℤ_[D.p]) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    (a : ℚ_[D.p]) • y ∈ Lat D T := by
  rw [show (a : ℚ_[D.p]) • y = a • y from algebraMap_smul ℚ_[D.p] a y]
  exact Submodule.smul_mem _ a hy

theorem lat_intOp (P : ℤ_[D.p][X]) : ∀ y ∈ Lat D T, intOp D P y ∈ Lat D T := by
  intro y hy
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hP hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, intOp_C, intOp_X, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    exact coe_smul_mem_lat D T a (lat_lam_pow D T n y hy)

theorem lat_eq_of_stable (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (Lat D T : Set (SpaceP D.p D.n)) = T :=
  Set.Subset.antisymm (fun _ hx => lat_subset D T hT hx) fun _ hx => mem_lat_of_mem D T hx

theorem intOp_cyclotomic_shift :
    intOp D (((cyclotomic D.p ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[D.p])) = 0 := by
  rw [intOp_apply, Polynomial.map_map,
    show PadicInt.Coe.ringHom.comp (Int.castRingHom ℤ_[D.p]) = algebraMap ℤ ℚ_[D.p] from
      RingHom.ext_int _ _, aeval_map_algebraMap, aeval_comp]
  have hZ : aeval (lam D) (X + 1 : ℤ[X]) = D.Z := by
    simp [lam]
  rw [hZ, aeval_cyclotomic_Z]

theorem p_eq_intOp_X_mul : ∃ F : ℤ_[D.p][X],
    intOp D (C (D.p : ℤ_[D.p])) = intOp D (X * F) := by
  have hev : ((cyclotomic D.p ℤ).comp (X + 1)).coeff 0 = D.p := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime]
  have hsplit := X_mul_divX_add ((cyclotomic D.p ℤ).comp (X + 1))
  rw [hev] at hsplit
  have e := congrArg (Polynomial.map (Int.castRingHom ℤ_[D.p])) hsplit
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_natCast] at e
  refine ⟨-(divX ((cyclotomic D.p ℤ).comp (X + 1))).map (Int.castRingHom ℤ_[D.p]), ?_⟩
  have hpoly : C (D.p : ℤ_[D.p]) =
      ((cyclotomic D.p ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[D.p]) +
        X * -(divX ((cyclotomic D.p ℤ).comp (X + 1))).map (Int.castRingHom ℤ_[D.p]) := by
    rw [← e]
    ring
  rw [hpoly, map_add, intOp_cyclotomic_shift, zero_add]

theorem lam_pow_pred_intOp : ∃ G : ℤ_[D.p][X],
    intOp D (X ^ (D.p - 1)) = intOp D (C (D.p : ℤ_[D.p]) * G) := by
  obtain ⟨h, hh⟩ := cyclotomic_shift_eq D
  have e := congrArg (Polynomial.map (Int.castRingHom ℤ_[D.p])) hh
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    map_natCast] at e
  refine ⟨-h.map (Int.castRingHom ℤ_[D.p]), ?_⟩
  have hpoly : (X ^ (D.p - 1) : ℤ_[D.p][X]) =
      ((cyclotomic D.p ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[D.p]) +
        C (D.p : ℤ_[D.p]) * -h.map (Int.castRingHom ℤ_[D.p]) := by
    rw [e]
    ring
  rw [hpoly, map_add, intOp_cyclotomic_shift, zero_add]

theorem intOp_descent (R : ℤ_[D.p][X]) (N : ℕ) :
    (∃ k U, IsUnit (U.coeff 0) ∧ intOp D R = intOp D (X ^ k * U)) ∨
      ∃ R', intOp D R = intOp D (X ^ N * R') := by
  obtain ⟨F, hF⟩ := p_eq_intOp_X_mul D
  induction N with
  | zero => exact Or.inr ⟨R, by rw [pow_zero, one_mul]⟩
  | succ N ih =>
    rcases ih with h | ⟨R', hR'⟩
    · exact Or.inl h
    by_cases hu : IsUnit (R'.coeff 0)
    · exact Or.inl ⟨N, R', hu, hR'⟩
    right
    have hn : ‖R'.coeff 0‖ < 1 := lt_of_le_of_ne (R'.coeff 0).norm_le_one
      (fun h => hu (PadicInt.isUnit_iff.2 h))
    obtain ⟨e', he'⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hn
    refine ⟨divX R' + C e' * F, ?_⟩
    have key : intOp D R' = intOp D (X * (divX R' + C e' * F)) := by
      conv_lhs => rw [← X_mul_divX_add R', he', C_mul, map_add,
        map_mul (intOp D) (C _) (C e'), hF]
      rw [← map_mul, ← map_add]
      congr 1
      ring
    rw [hR', map_mul, key, ← map_mul]
    congr 1
    ring

variable {D T}

theorem lat_inter_zero (hT : IsStableLatticeP D.p D.ρ D.Z T) {z : SpaceP D.p D.n}
    (hz : ∀ j : ℕ, ∃ w ∈ Lat D T, z = ((D.p : ℚ_[D.p]) ^ j) • w) : z = 0 := by
  obtain ⟨M, hM⟩ := hT.1
  have hcoord : ∀ i, M.symm z i = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < ‖M.symm z i‖ := norm_pos_iff.mpr hne
    have pinv : (D.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast D.prime.out.one_lt)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos pinv
    obtain ⟨w, hw, rfl⟩ := hz j
    have hw' : w ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
      rw [← hM, ← lat_eq_of_stable D T hT]
      exact hw
    obtain ⟨v, hv, rfl⟩ := hw'
    rw [map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow,
      Padic.norm_p] at hj
    have h1 : ‖v i‖ ≤ 1 := hv i
    have h2 : 0 ≤ ((D.p : ℝ)⁻¹) ^ j := by positivity
    nlinarith
  have : M.symm z = 0 := funext hcoord
  simpa using congrArg M this

theorem exists_pow_smul_mem (hT : IsStableLatticeP D.p D.ρ D.Z T) (v : SpaceP D.p D.n) :
    ∃ a : ℕ, ((D.p : ℚ_[D.p]) ^ a) • v ∈ Lat D T := by
  obtain ⟨M, hM⟩ := hT.1
  obtain ⟨a, ha⟩ := B0198.RamifiedCharacters.exists_pow_smul_mem_ball (M.symm v)
  refine ⟨a, ?_⟩
  rw [← SetLike.mem_coe, lat_eq_of_stable D T hT, hM]
  refine ⟨((D.p : ℚ_[D.p]) ^ a) • M.symm v, fun i => ?_, by simp⟩
  rw [Pi.smul_apply, smul_eq_mul]
  exact ha i

theorem intOp_decomposition (hT : IsStableLatticeP D.p D.ρ D.Z T) (R : ℤ_[D.p][X])
    (hR : Function.Injective (intOp D R)) :
    ∃ k U, IsUnit (U.coeff 0) ∧ intOp D R = intOp D (X ^ k * U) := by
  by_contra hno
  have hall : ∀ N, ∃ R', intOp D R = intOp D (X ^ N * R') := fun N =>
    (intOp_descent D R N).resolve_left hno
  obtain ⟨G, hG⟩ := lam_pow_pred_intOp D
  have hzero : ∀ y ∈ Lat D T, intOp D R y = 0 := by
    intro y hy
    refine lat_inter_zero hT fun j => ?_
    obtain ⟨R', hR'⟩ := hall ((D.p - 1) * j)
    refine ⟨intOp D (G ^ j * R') y, lat_intOp D T _ y hy, ?_⟩
    have hXj : intOp D (X ^ ((D.p - 1) * j)) = intOp D (C ((D.p : ℤ_[D.p]) ^ j) * G ^ j) := by
      rw [pow_mul, map_pow, hG, ← map_pow, mul_pow, C_pow]
    have hop : intOp D R = ((D.p : ℚ_[D.p]) ^ j) • intOp D (G ^ j * R') := by
      rw [hR', map_mul, hXj, map_mul (intOp D) (C _) (G ^ j), intOp_C, mul_assoc,
        ← map_mul (intOp D) (G ^ j) R', smul_mul_assoc, one_mul, PadicInt.coe_pow, natCast_coe]
    rw [hop, LinearMap.smul_apply]
  have hR0 : intOp D R = 0 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, ha⟩ := exists_pow_smul_mem hT v
    have h := hzero _ ha
    rw [map_smul] at h
    have p0 : ((D.p : ℚ_[D.p]) ^ a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast D.prime.out.ne_zero)
    simpa [p0] using h
  have hsub : ∀ v : SpaceP D.p D.n, v = 0 := fun v => hR (by rw [hR0]; simp)
  exact hno ⟨0, 1, by simp, LinearMap.ext fun v => by rw [hsub v]; simp⟩

theorem intOp_surjective_of_unit (hT : IsStableLatticeP D.p D.ρ D.Z T) (U : ℤ_[D.p][X])
    (hU : IsUnit (U.coeff 0)) : ∀ y ∈ Lat D T, ∃ y' ∈ Lat D T, intOp D U y' = y := by
  obtain ⟨G, hG⟩ := lam_pow_pred_intOp D
  set e := hU.unit with he
  have hc : U.coeff 0 = (e : ℤ_[D.p]) := hU.unit_spec.symm
  set t : ℤ_[D.p][X] := -(C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * X * divX U) with ht
  set A : ℤ_[D.p][X] := C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) *
    ∑ i ∈ Finset.range (D.p - 1), t ^ i with hA
  set W : ℤ_[D.p][X] := (-(C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * divX U)) ^ (D.p - 1) * G with hW
  have hee : C (e : ℤ_[D.p]) * C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) = 1 := by
    rw [← C_mul, Units.mul_inv, C_1]
  have hU' : U = C (e : ℤ_[D.p]) * (1 - t) := by
    conv_lhs => rw [← X_mul_divX_add U, hc]
    rw [ht]
    linear_combination (-(X * divX U)) * hee
  have hid : U * A = 1 - t ^ (D.p - 1) := by
    rw [hU', hA]
    calc C (e : ℤ_[D.p]) * (1 - t) * (C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) *
          ∑ i ∈ Finset.range (D.p - 1), t ^ i) =
        (C (e : ℤ_[D.p]) * C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p])) *
          ((1 - t) * ∑ i ∈ Finset.range (D.p - 1), t ^ i) := by ring
      _ = 1 - t ^ (D.p - 1) := by rw [hee, one_mul, mul_neg_geom_sum]
  have htp : intOp D (t ^ (D.p - 1)) = (D.p : ℚ_[D.p]) • intOp D W := by
    have e1 : t ^ (D.p - 1) =
        (-(C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * divX U)) ^ (D.p - 1) * X ^ (D.p - 1) := by
      rw [ht, ← mul_pow]
      ring
    rw [e1, map_mul, hG, ← map_mul, hW, show (-(C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * divX U)) ^
      (D.p - 1) * (C (D.p : ℤ_[D.p]) * G) = C (D.p : ℤ_[D.p]) *
        ((-(C ((e⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * divX U)) ^ (D.p - 1) * G) by ring,
      map_mul, intOp_C, natCast_coe, smul_mul_assoc, one_mul]
  have hfg : (Lat D T).FG := by
    obtain ⟨M, hM⟩ := hT.1
    obtain ⟨L, hL, fg, -⟩ := B0198.RamifiedCharacters.ball_lattice M
    have : Lat D T = L := SetLike.ext' (by rw [lat_eq_of_stable D T hT, hL, hM])
    rw [this]
    exact fg
  have pmem : (D.p : ℤ_[D.p]) ∈ IsLocalRing.maximalIdeal ℤ_[D.p] :=
    (IsLocalRing.mem_maximalIdeal _).2 PadicInt.p_nonunit
  have hle := Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal ℤ_[D.p])
    (N := (Lat D T).map ((intOp D U).restrictScalars ℤ_[D.p])) hfg
    ((IsLocalRing.maximalIdeal_le_jacobson ⊥).trans (Ideal.jacobson_bot).le) (by
      intro y hy
      rw [Submodule.mem_sup]
      refine ⟨intOp D U (intOp D A y),
        Submodule.mem_map.2 ⟨intOp D A y, lat_intOp D T A y hy, rfl⟩,
        (D.p : ℤ_[D.p]) • intOp D W y, Submodule.smul_mem_smul pmem (lat_intOp D T W y hy), ?_⟩
      have h1 : intOp D U (intOp D A y) = y - intOp D (t ^ (D.p - 1)) y := by
        rw [← mul_apply_eq_comp, ← map_mul, hid, map_sub, map_one, LinearMap.sub_apply,
          one_apply_eq_self]
      rw [h1, htp, LinearMap.smul_apply, ← natCast_coe D D.p,
        show (((D.p : ℤ_[D.p])) : ℚ_[D.p]) • intOp D W y = (D.p : ℤ_[D.p]) • intOp D W y from
          algebraMap_smul ℚ_[D.p] (D.p : ℤ_[D.p]) (intOp D W y), sub_add_cancel])
  intro y hy
  obtain ⟨y', hy', e'⟩ := Submodule.mem_map.1 (hle hy)
  exact ⟨y', hy', e'⟩

variable (D)

def lamAdjPoly : ℤ_[D.p][X] := (X + 1) ^ (D.p - 1) - 1

theorem intOp_lamAdjPoly : intOp D (lamAdjPoly D) = D.Z ^ (D.p - 1) - 1 := by
  rw [lamAdjPoly, map_sub, map_pow, map_one, ← Z_eq_intOp]

theorem beta_Z_left (a b : SpaceP D.p D.n) :
    D.β (D.Z a) b = D.β a ((D.Z ^ (D.p - 1)) b) := by
  have h : D.Z ((D.Z ^ (D.p - 1)) b) = b := by
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel D.prime.out.one_le, Z_pow_p,
      one_apply_eq_self]
  rw [← D.invariant a ((D.Z ^ (D.p - 1)) b), h]

theorem beta_lam_left (a b : SpaceP D.p D.n) :
    D.β (lam D a) b = D.β a (intOp D (lamAdjPoly D) b) := by
  rw [intOp_lamAdjPoly, LinearMap.sub_apply, one_apply_eq_self, map_sub, lam,
    LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sub_apply, beta_Z_left]

theorem beta_lam_pow_left (n : ℕ) (a b : SpaceP D.p D.n) :
    D.β ((lam D ^ n) a) b = D.β a ((intOp D (lamAdjPoly D) ^ n) b) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, beta_lam_left, pow_succ', mul_apply_eq_comp]

theorem beta_intOp_left (P : ℤ_[D.p][X]) (a b : SpaceP D.p D.n) :
    D.β (intOp D P a) b = D.β a (intOp D (P.comp (lamAdjPoly D)) b) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hP, hQ, add_comp, map_add,
      LinearMap.add_apply, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, map_mul, map_mul, map_pow,
      map_pow, intOp_C, intOp_X, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul,
      beta_lam_pow_left]

theorem beta_lam_right (a b : SpaceP D.p D.n) :
    D.β a (lam D b) = D.β (intOp D (lamAdjPoly D) a) b := by
  rw [D.symm, beta_lam_left, D.symm (intOp D (lamAdjPoly D) a) b, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem lamAdjPoly_eq : ∃ B : ℤ_[D.p][X], lamAdjPoly D = X * B ∧
    B.coeff 0 = ((D.p : ℤ_[D.p]) - 1) := by
  refine ⟨divX (lamAdjPoly D), ?_, ?_⟩
  · have h := X_mul_divX_add (lamAdjPoly D)
    have h0 : (lamAdjPoly D).coeff 0 = 0 := by
      rw [lamAdjPoly, coeff_sub, coeff_X_add_one_pow, coeff_one, ite_eq_left rfl,
        Nat.choose_zero_right, Nat.cast_one, sub_self]
    rw [h0, C_0, add_zero] at h
    exact h.symm
  · rw [coeff_divX, zero_add, lamAdjPoly, coeff_sub, coeff_X_add_one_pow, coeff_one,
      Nat.choose_one_right,
      ite_eq_right one_ne_zero, sub_zero, Nat.cast_sub D.prime.out.one_le, Nat.cast_one]

variable {D}

theorem exists_intOp_smul {c : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (hc : c ∈ Algebra.adjoin ℚ_[D.p] {D.Z}) :
    ∃ (m : ℕ) (R : ℤ_[D.p][X]), ((D.p : ℚ_[D.p]) ^ m) • c = intOp D R := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hc
  obtain ⟨m, hm⟩ := B0198.RamifiedCharacters.exists_pow_smul_mem_ball
    (p := D.p) (fun i : Fin (Q.natDegree + 1) => Q.coeff i)
  have hl : C ((D.p : ℚ_[D.p]) ^ m) * Q ∈ lifts PadicInt.Coe.ringHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul]
    by_cases hi : i ≤ Q.natDegree
    · exact ⟨⟨_, hm ⟨i, Nat.lt_succ_of_le hi⟩⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), mul_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨R₀, hR₀⟩ := (mem_lifts _).1 hl
  refine ⟨m, R₀.comp (X + 1), ?_⟩
  rw [intOp_comp, hR₀, ← Z_eq_intOp, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

theorem levelSign_exists {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {c : Module.End ℚ_[D.p] (SpaceP D.p D.n)} (hc : c ∈ Algebra.adjoin ℚ_[D.p] {D.Z})
    (hbij : Function.Bijective c) (hint : ∀ x ∈ T, ∀ y ∈ T, ‖D.β (c x) y‖ ≤ 1) :
    ∃ σ : ℤˣ, ∀ x y, lam D x ∈ T → lam D y ∈ T →
      ‖D.β (c y) (lam D x) - (σ : ℤ) • D.β (c x) (lam D y)‖ ≤ 1 := by
  obtain ⟨m, R, hR⟩ := exists_intOp_smul hc
  have p0 : ((D.p : ℚ_[D.p]) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast D.prime.out.ne_zero)
  have hRinj : Function.Injective (intOp D R) := by
    intro a b h
    rw [← hR, LinearMap.smul_apply, LinearMap.smul_apply] at h
    exact hbij.1 (smul_right_injective _ p0 h)
  obtain ⟨k, U, hU, hRU⟩ := intOp_decomposition hT R hRinj
  obtain ⟨B, hAB, hB0⟩ := lamAdjPoly_eq D
  obtain ⟨F, hF⟩ := p_eq_intOp_X_mul D
  obtain ⟨s, hs⟩ : ∃ s : ℚ_[D.p], s = ((D.p : ℚ_[D.p]) ^ m)⁻¹ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[D.p][X], u = X ^ k * U := ⟨_, rfl⟩
  have hcu : ∀ z, c z = s • intOp D u z := by
    intro z
    rw [hu, ← hRU, ← hR, LinearMap.smul_apply, hs, smul_smul, inv_mul_cancel₀ p0, one_smul]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, σ = D.sign * (-1) ^ (k + 1) := ⟨_, rfl⟩
  refine ⟨σ, fun x y hx hy => ?_⟩
  obtain ⟨Rp, hRp⟩ : ∃ Rp : ℤ_[D.p][X], Rp = C ((D.sign : ℤ) : ℤ_[D.p]) * B * U -
      C ((σ : ℤ) : ℤ_[D.p]) * B ^ k * U.comp (lamAdjPoly D) := ⟨_, rfl⟩
  have hWp : C ((D.sign : ℤ) : ℤ_[D.p]) * lamAdjPoly D * u -
      C ((σ : ℤ) : ℤ_[D.p]) * (u.comp (lamAdjPoly D) * X) = X ^ (k + 1) * Rp := by
    rw [hu, mul_comp, X_pow_comp, hRp]
    generalize U.comp (lamAdjPoly D) = V'
    rw [hAB]
    ring
  have hRp0 : Rp.coeff 0 = U.coeff 0 * ((((D.sign : ℤ) * ((D.p : ℤ) - 1) -
      (σ : ℤ) * ((D.p : ℤ) - 1) ^ k : ℤ)) : ℤ_[D.p]) := by
    have hA0 : (lamAdjPoly D).eval 0 = 0 := by
      rw [hAB]
      simp
    have hB0' : B.eval 0 = (D.p : ℤ_[D.p]) - 1 := by rw [← coeff_zero_eq_eval_zero, hB0]
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hRp]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_comp, hA0, hB0']
    push_cast
    ring
  obtain ⟨N', hN'⟩ : (D.p : ℤ) ∣ (D.sign : ℤ) * ((D.p : ℤ) - 1) -
      (σ : ℤ) * ((D.p : ℤ) - 1) ^ k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hε : ((-1 : ZMod D.p) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hσ]
    push_cast
    rw [ZMod.natCast_self, pow_succ]
    linear_combination ((D.sign : ℤ) : ZMod D.p) * hε
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℤ_[D.p][X],
      W0 = divX Rp + C (U.coeff 0 * (N' : ℤ_[D.p])) * F := ⟨_, rfl⟩
  have hRpX : intOp D Rp = intOp D (X * W0) := by
    conv_lhs => rw [← X_mul_divX_add Rp, hRp0, hN',
      show U.coeff 0 * (((D.p : ℤ) * N' : ℤ) : ℤ_[D.p]) =
        (D.p : ℤ_[D.p]) * (U.coeff 0 * (N' : ℤ_[D.p])) by push_cast; ring,
      C_mul, map_add, map_mul (intOp D) (C _) (C _), hF]
    rw [← map_mul, ← map_add, hW0]
    congr 1
    ring
  have hX' : lam D x ∈ Lat D T := mem_lat_of_mem D T hx
  have hY : lam D y ∈ Lat D T := mem_lat_of_mem D T hy
  obtain ⟨Y', hY'L, hY'⟩ := intOp_surjective_of_unit hT U hU (intOp D W0 (lam D y))
    (lat_intOp D T _ _ hY)
  have hcY' : c Y' = s • (lam D ^ k) (intOp D W0 (lam D y)) := by
    rw [hcu, hu, map_mul, map_pow, intOp_X, mul_apply_eq_comp, hY']
  have hpoly : intOp D (C ((D.sign : ℤ) : ℤ_[D.p]) * lamAdjPoly D * u -
      C ((σ : ℤ) : ℤ_[D.p]) * (u.comp (lamAdjPoly D) * X)) y =
      lam D ((lam D ^ k) (intOp D W0 (lam D y))) := by
    rw [hWp, map_mul, hRpX, ← map_mul,
      show X ^ (k + 1) * (X * W0) = X * (X ^ k * (W0 * X)) by ring,
      map_mul, map_mul, map_mul, map_pow, intOp_X, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp]
  have hlin : intOp D (C ((D.sign : ℤ) : ℤ_[D.p]) * lamAdjPoly D * u -
      C ((σ : ℤ) : ℤ_[D.p]) * (u.comp (lamAdjPoly D) * X)) y =
      ((D.sign : ℤ) : ℚ_[D.p]) • intOp D (lamAdjPoly D) (intOp D u y) -
        ((σ : ℤ) : ℚ_[D.p]) • intOp D (u.comp (lamAdjPoly D)) (lam D y) := by
    simp only [map_sub, map_mul, intOp_C, intOp_X, smul_mul_assoc, one_mul,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
    norm_cast
  have hT1 : D.β (c y) (lam D x) =
      ((D.sign : ℤ) : ℚ_[D.p]) * (s * D.β x (intOp D (lamAdjPoly D) (intOp D u y))) := by
    rw [D.symm (lam D x) (c y), beta_lam_left, hcu y, map_smul, map_smul, smul_eq_mul,
      zsmul_eq_mul]
  have hT2 : D.β (c x) (lam D y) = s * D.β x (intOp D (u.comp (lamAdjPoly D)) (lam D y)) := by
    rw [hcu x, map_smul, LinearMap.smul_apply, smul_eq_mul, beta_intOp_left]
  have hdiff : D.β (c y) (lam D x) - (σ : ℤ) • D.β (c x) (lam D y) =
      s * D.β x (lam D ((lam D ^ k) (intOp D W0 (lam D y)))) := by
    rw [hT1, hT2, zsmul_eq_mul, ← hpoly, hlin, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have hfin : D.β x (lam D ((lam D ^ k) (intOp D W0 (lam D y)))) =
      D.β (intOp D B (lam D x)) ((lam D ^ k) (intOp D W0 (lam D y))) := by
    rw [beta_lam_right, hAB, mul_comm X B, map_mul, intOp_X, mul_apply_eq_comp]
  have hb := hint Y' (lat_subset D T hT hY'L) (intOp D B (lam D x))
    (lat_subset D T hT (lat_intOp D T B _ hX'))
  rw [hdiff, hfin, ← smul_eq_mul, ← map_smul, ← hcY', D.symm (c Y') _]
  rcases Int.units_eq_one_or D.sign with h | h <;> simpa [h] using hb

theorem levelSignSpec_of (hll : Main.LowLatticesSpec) : Main.LevelSignSpec := by
  intro D T hT
  obtain ⟨h1, h2, h3, -, -⟩ := formScaleSpec_of hll D T hT
  exact Classical.epsilon_spec (levelSign_exists ((hll D).1 T hT) h1 h2 h3)

end B0199.Moment.Means
