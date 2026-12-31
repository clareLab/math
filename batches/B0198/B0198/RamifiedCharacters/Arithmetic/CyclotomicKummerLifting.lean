module

public import B0198.RamifiedCharacters.Arithmetic.SubgroupHilbertNinety
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.KrullTopology

public section

namespace B0198.RamifiedCharacters

theorem pow_mod_of_pow_eq_one {M : Type} [Monoid M] {x : M} {n : ℕ} (h : x ^ n = 1)
    (t : ℕ) : x ^ (t % n) = x ^ t := by
  conv_rhs => rw [← Nat.mod_add_div t n, pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_val_add {M : Type} [Monoid M] {x : M} {n : ℕ} [NeZero n] (h : x ^ n = 1)
    (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_of_pow_eq_one h, pow_add]

theorem pow_val_mul {M : Type} [Monoid M] {x : M} {n : ℕ} [NeZero n] (h : x ^ n = 1)
    (a b : ZMod n) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, pow_mod_of_pow_eq_one h, pow_mul]

theorem pow_val_natCast {M : Type} [Monoid M] {x : M} {n : ℕ} (h : x ^ n = 1) (t : ℕ) :
    x ^ (t : ZMod n).val = x ^ t := by
  rw [ZMod.val_natCast, pow_mod_of_pow_eq_one h]

theorem kummer_lifting : Statements.KummerLifting := by
  classical
  intro F Ω _ _ _ _ _ D m k b hb hcoc
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := F)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero ((2 : ℕ) : Ω) := ⟨by norm_num⟩
  have : ∀ i, HasEnoughRootsOfUnity Ω (2 ^ i) := fun i => inferInstance
  have : ∀ i : ℕ, NeZero (2 ^ i : ℕ) := fun i => ⟨by positivity⟩
  have act (n : ℕ) (g : Gal(Ω/F)) (t : Ω) (ht : t ^ 2 ^ n = 1) :
      g t = t ^ (PadicInt.toZModPow n (cyclotomicCharacter Ω 2 g.toRingEquiv : ℤ_[2])).val :=
    cyclotomicCharacter.spec 2 g.toRingEquiv t ht
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (2 ^ (m + k))
  have hη : IsPrimitiveRoot (ζ ^ 2 ^ k) (2 ^ m) :=
    hζ.pow (by positivity) (by rw [pow_add, mul_comm])
  have ζ1 : ζ ^ 2 ^ (m + k) = 1 := hζ.pow_eq_one
  have η1 : (ζ ^ 2 ^ k) ^ 2 ^ m = 1 := hη.pow_eq_one
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have η0 : ζ ^ 2 ^ k ≠ 0 := pow_ne_zero _ ζ0
  let f : D → Ωˣ := fun g => Units.mk0 (ζ ^ 2 ^ k) η0 ^ (b g).val
  have fval (g : D) : (f g : Ω) = (ζ ^ 2 ^ k) ^ (b g).val := by
    simp only [f, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hf (g h : D) : f (g * h) = f g * (g.val • f h) := by
    apply Units.ext
    change (f (g * h) : Ω) = (f g : Ω) * g.val (f h : Ω)
    rw [fval, fval, fval, hcoc, pow_val_add η1, map_pow, act m g.val _ η1, ← pow_val_mul η1]
  have hfl : IsLocallyConstant f :=
    hb.comp (fun a : ZMod (2 ^ m) => Units.mk0 (ζ ^ 2 ^ k) η0 ^ a.val)
  obtain ⟨u, hu⟩ := subgroup_hilbert_ninety D f hfl hf
  have u0 : (u : Ω) ≠ 0 := u.ne_zero
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Ω)⁻¹) (pow_pos two_pos k)
  have β0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ two_ne_zero)] at hβ
    exact inv_ne_zero u0 hβ.symm
  have gβ0 (g : D) : g.val β ≠ 0 := (map_ne_zero g.val).mpr β0
  have fu (g : D) : (f g : Ω) = (u : Ω) / g.val (u : Ω) := by
    rw [hu g, Units.val_div_eq_div_val]
    rfl
  have ξk (g : D) : (g.val β / β) ^ 2 ^ k = (f g : Ω) := by
    rw [div_pow, ← map_pow, hβ, fu, map_inv₀]
    have : g.val (u : Ω) ≠ 0 := (map_ne_zero g.val).mpr u0
    field_simp
  have ξ1 (g : D) : (g.val β / β) ^ 2 ^ (m + k) = 1 := by
    rw [pow_add, mul_comm, pow_mul, ξk, fval, ← pow_mul, mul_comm, pow_mul, η1, one_pow]
  let lg : Ω → ZMod (2 ^ (m + k)) := fun t =>
    if h : t ^ 2 ^ (m + k) = 1 then (Classical.choose (hζ.eq_pow_of_pow_eq_one h) : ℕ) else 0
  have lgs (t : Ω) (h : t ^ 2 ^ (m + k) = 1) : ζ ^ (lg t).val = t := by
    obtain ⟨hi, e⟩ := Classical.choose_spec (hζ.eq_pow_of_pow_eq_one h)
    simp only [lg, dite_eq_left h]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e]
  have inj (a c : ZMod (2 ^ (m + k))) (e : ζ ^ a.val = ζ ^ c.val) : a = c :=
    ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt c) e)
  have injη (a c : ZMod (2 ^ m)) (e : (ζ ^ 2 ^ k) ^ a.val = (ζ ^ 2 ^ k) ^ c.val) : a = c :=
    ZMod.val_injective _ (hη.pow_inj (ZMod.val_lt a) (ZMod.val_lt c) e)
  let e : D → ZMod (2 ^ (m + k)) := fun g => lg (g.val β / β)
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

end B0198.RamifiedCharacters
