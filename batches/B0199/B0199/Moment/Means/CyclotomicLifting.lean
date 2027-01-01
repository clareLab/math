module

public import B0198.RamifiedCharacters.Arithmetic.CyclotomicKummerLifting
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.KrullTopology

@[expose] public section

namespace B0199.Moment.Means

open B0198.RamifiedCharacters

variable (p : ℕ) [hp : Fact p.Prime]

theorem cyclotomic_cocycle_lift (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (D : Subgroup Gal(Ω/F)) (m k : ℕ) (b : D → ZMod (p ^ m))
    (hb : IsLocallyConstant b)
    (hcoc : ∀ g h, b (g * h) = b g +
      PadicInt.toZModPow m (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]) * b h) :
    ∃ e : D → ZMod (p ^ (m + k)), IsLocallyConstant e ∧
      (∀ g h, e (g * h) = e g +
        PadicInt.toZModPow (m + k) (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]) * e h) ∧
      ∀ g, ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m k)) (ZMod (p ^ m)) (e g) = b g := by
  classical
  have p0 : p ≠ 0 := hp.out.ne_zero
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := F)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero ((p : ℕ) : Ω) := ⟨by exact_mod_cast p0⟩
  have : ∀ i, HasEnoughRootsOfUnity Ω (p ^ i) := fun i => inferInstance
  have : ∀ i : ℕ, NeZero (p ^ i : ℕ) := fun i => ⟨pow_ne_zero _ p0⟩
  have act (n : ℕ) (g : Gal(Ω/F)) (t : Ω) (ht : t ^ p ^ n = 1) :
      g t = t ^ (PadicInt.toZModPow n (cyclotomicCharacter Ω p g.toRingEquiv : ℤ_[p])).val :=
    cyclotomicCharacter.spec p g.toRingEquiv t ht
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ (m + k))
  have hη : IsPrimitiveRoot (ζ ^ p ^ k) (p ^ m) :=
    hζ.pow (Nat.pos_of_ne_zero (pow_ne_zero _ p0)) (by rw [pow_add, mul_comm])
  have ζ1 : ζ ^ p ^ (m + k) = 1 := hζ.pow_eq_one
  have η1 : (ζ ^ p ^ k) ^ p ^ m = 1 := hη.pow_eq_one
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ p0)
  have η0 : ζ ^ p ^ k ≠ 0 := pow_ne_zero _ ζ0
  let f : D → Ωˣ := fun g => Units.mk0 (ζ ^ p ^ k) η0 ^ (b g).val
  have fval (g : D) : (f g : Ω) = (ζ ^ p ^ k) ^ (b g).val := by
    simp only [f, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hf (g h : D) : f (g * h) = f g * (g.val • f h) := by
    apply Units.ext
    change (f (g * h) : Ω) = (f g : Ω) * g.val (f h : Ω)
    rw [fval, fval, fval, hcoc, pow_val_add η1, map_pow, act m g.val _ η1, ← pow_val_mul η1]
  have hfl : IsLocallyConstant f :=
    hb.comp (fun a : ZMod (p ^ m) => Units.mk0 (ζ ^ p ^ k) η0 ^ a.val)
  obtain ⟨u, hu⟩ := subgroup_hilbert_ninety D f hfl hf
  have u0 : (u : Ω) ≠ 0 := u.ne_zero
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Ω)⁻¹)
    (Nat.pos_of_ne_zero (pow_ne_zero k p0))
  have β0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ p0)] at hβ
    exact inv_ne_zero u0 hβ.symm
  have gβ0 (g : D) : g.val β ≠ 0 := (map_ne_zero g.val).mpr β0
  have fu (g : D) : (f g : Ω) = (u : Ω) / g.val (u : Ω) := by
    rw [hu g, Units.val_div_eq_div_val]
    rfl
  have ξk (g : D) : (g.val β / β) ^ p ^ k = (f g : Ω) := by
    rw [div_pow, ← map_pow, hβ, fu, map_inv₀]
    have : g.val (u : Ω) ≠ 0 := (map_ne_zero g.val).mpr u0
    field_simp
  have ξ1 (g : D) : (g.val β / β) ^ p ^ (m + k) = 1 := by
    rw [pow_add, mul_comm, pow_mul, ξk, fval, ← pow_mul, mul_comm, pow_mul, η1, one_pow]
  let lg : Ω → ZMod (p ^ (m + k)) := fun t =>
    if h : t ^ p ^ (m + k) = 1 then (Classical.choose (hζ.eq_pow_of_pow_eq_one h) : ℕ) else 0
  have lgs (t : Ω) (h : t ^ p ^ (m + k) = 1) : ζ ^ (lg t).val = t := by
    obtain ⟨hi, e⟩ := Classical.choose_spec (hζ.eq_pow_of_pow_eq_one h)
    simp only [lg, dite_eq_left h]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e]
  have inj (a c : ZMod (p ^ (m + k))) (e : ζ ^ a.val = ζ ^ c.val) : a = c :=
    ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt c) e)
  have injη (a c : ZMod (p ^ m)) (e : (ζ ^ p ^ k) ^ a.val = (ζ ^ p ^ k) ^ c.val) : a = c :=
    ZMod.val_injective _ (hη.pow_inj (ZMod.val_lt a) (ZMod.val_lt c) e)
  let e : D → ZMod (p ^ (m + k)) := fun g => lg (g.val β / β)
  have he (g : D) : ζ ^ (e g).val = g.val β / β := lgs _ (ξ1 g)
  have lcβ : IsLocallyConstant (fun g : D => g.val β) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g0
    refine ⟨(fun g : D => g0.val⁻¹ * g.val) ⁻¹' (MulAction.stabilizer Gal(Ω/F) β), ?_, ?_, ?_⟩
    · exact (stabilizer_isOpen_of_isIntegral β).preimage
        (continuous_const.mul continuous_subtype_val)
    · simp
    · intro g hg
      have s := MulAction.mem_stabilizer_iff.mp hg
      rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at s
      exact (AlgEquiv.symm_apply_eq _).mp s
  refine ⟨e, lcβ.comp (fun t => lg (t / β)), fun g h => ?_, fun g => ?_⟩
  · apply inj
    rw [he, pow_val_add ζ1, pow_val_mul ζ1, ← act (m + k) g.val _ ζ1, ← map_pow, he, he,
      map_div₀]
    change (g.val * h.val) β / β = _
    rw [AlgEquiv.mul_apply]
    have := gβ0 g
    field_simp
  · apply injη
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, pow_val_natCast η1, ← pow_mul, mul_comm,
      pow_mul, he, ξk, fval]

theorem coboundary_div_prime_pow (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (D : Subgroup Gal(Ω/F)) (m k : ℕ) (Y : D → D → ℤ_[p])
    (b : D → ZMod (p ^ (m + k))) (hb : IsLocallyConstant b)
    (hY : ∀ g h, PadicInt.toZModPow (m + k) ((p : ℤ_[p]) ^ m * Y g h) = b g +
      PadicInt.toZModPow (m + k) (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]) * b h -
        b (g * h)) :
    ∃ c : D → ZMod (p ^ k), IsLocallyConstant c ∧ ∀ g h,
      PadicInt.toZModPow k (Y g h) = c g +
        PadicInt.toZModPow k (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]) * c h -
          c (g * h) := by
  have p0 : p ≠ 0 := hp.out.ne_zero
  have : ∀ i : ℕ, NeZero (p ^ i : ℕ) := fun i => ⟨pow_ne_zero _ p0⟩
  have red (n : ℕ) (h : n ≤ m + k) (x : ℤ_[p]) :
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) (PadicInt.toZModPow (m + k) x) =
        PadicInt.toZModPow n x :=
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (m + k) h) x
  have val (n : ℕ) (h : n ≤ m + k) (x : ℤ_[p]) :
      PadicInt.toZModPow n x = ((PadicInt.toZModPow (m + k) x).val : ZMod (p ^ n)) := by
    rw [← red n h, ZMod.castHom_apply, ZMod.cast_eq_val]
  obtain ⟨π, hπ⟩ : ∃ π : ZMod (p ^ (m + k)) →+* ZMod (p ^ m),
      π = ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m k)) (ZMod (p ^ m)) := ⟨_, rfl⟩
  have redm (x : ℤ_[p]) : π (PadicInt.toZModPow (m + k) x) = PadicInt.toZModPow m x := by
    rw [hπ]
    exact red m (Nat.le_add_right m k) x
  have pm : (p : ZMod (p ^ m)) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (p ^ m)
  have hcoc (g h : D) : π (b (g * h)) = π (b g) +
      PadicInt.toZModPow m (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]) * π (b h) := by
    have e := congrArg π (hY g h)
    simp only [redm, map_sub, map_add, map_mul, map_pow, map_natCast, pm, zero_mul] at e
    linear_combination e
  obtain ⟨e, hel, hec, her⟩ :=
    cyclotomic_cocycle_lift p F Ω D m k (fun g => π (b g)) (hb.comp π) hcoc
  rw [← hπ] at her
  have hdvd (g : D) : p ^ m ∣ (b g - e g).val := by
    have h0 : π (b g - e g) = 0 := by rw [map_sub, her, sub_self]
    rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨P, hPd⟩ : ∃ P : D → ℕ, ∀ g, P g = (b g - e g).val / p ^ m := ⟨_, fun _ => rfl⟩
  have hP (g : D) : b g = ((p ^ m * P g : ℕ) : ZMod (p ^ (m + k))) + e g := by
    rw [hPd, Nat.mul_div_cancel' (hdvd g), ZMod.natCast_zmod_val, sub_add_cancel]
  have hPl : IsLocallyConstant (fun g => (P g : ZMod (p ^ k))) := by
    have eq : (fun g => (P g : ZMod (p ^ k))) =
        (fun x : ZMod (p ^ (m + k)) => ((x.val / p ^ m : ℕ) : ZMod (p ^ k))) ∘
          (fun g => b g - e g) := funext fun g => by simp only [hPd, Function.comp_apply]
    rw [eq]
    exact (hb.comp₂ hel (· - ·)).comp _
  refine ⟨fun g => (P g : ZMod (p ^ k)), hPl, fun g h => ?_⟩
  set A := (PadicInt.toZModPow (m + k) (Y g h)).val with hA
  set X := (PadicInt.toZModPow (m + k)
    (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p])).val with hX
  have key : (((p ^ m * ((A : ℤ) - P g - X * P h + P (g * h)) : ℤ)) :
      ZMod (p ^ (m + k))) = 0 := by
    have e1 := hY g h
    rw [map_mul, map_pow, map_natCast, hP g, hP h, hP (g * h), hec g h,
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + k) (Y g h)),
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + k)
        (cyclotomicCharacter Ω p g.1.toRingEquiv : ℤ_[p]))] at e1
    rw [← hA, ← hX] at e1
    push_cast at e1 ⊢
    linear_combination e1
  have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp key
  have d2 : (p ^ m : ℤ) * p ^ k ∣ p ^ m * ((A : ℤ) - P g - X * P h + P (g * h)) := by
    have : ((p ^ (m + k) : ℕ) : ℤ) = p ^ m * p ^ k := by push_cast; ring
    rwa [this] at d1
  have d3 := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast p0)) d2
  have z : (((A : ℤ) - P g - X * P h + P (g * h) : ℤ) : ZMod (p ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast d3)
  rw [val k (Nat.le_add_left k m), val k (Nat.le_add_left k m), ← hA, ← hX]
  push_cast at z
  linear_combination z

end B0199.Moment.Means
