module

public import B0199.Moment.Main.BasicSpecs
public import B0199.Moment.DetectionDefs

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField B0199.Moment

variable (D : Datum)

theorem rootSystem_primitive (N : ℕ) : IsPrimitiveRoot (rootSystemP D N) (D.p ^ N) :=
  ((B0199.Moment.rootSystemP_spec D).2 N).1

theorem rootSystem_pow_eq_pow {N a b : ℕ} :
    rootSystemP D N ^ a = rootSystemP D N ^ b ↔ (a : ZMod (D.p ^ N)) = b := by
  rw [ZMod.natCast_eq_natCast_iff, (rootSystem_primitive D N).eq_orderOf]
  exact pow_eq_pow_iff_modEq

theorem rootSystem_pow_shift (N k : ℕ) :
    rootSystemP D (N + k) ^ (D.p ^ k) = rootSystemP D N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul, ← add_assoc, ((B0199.Moment.rootSystemP_spec D).2 (N + k)).2, ih]

@[expose] noncomputable def rootValue (N : ℕ) (z : ℤ_[D.p]) : Additive D.Lˣ :=
  Additive.ofMul (rootSystemP D N ^ (PadicInt.toZModPow N z).val)

theorem rootValue_shift (N k : ℕ) (z : ℤ_[D.p]) :
    rootValue D (N + k) ((D.p : ℤ_[D.p]) ^ k * z) = rootValue D N z := by
  have hp : D.p.Prime := Fact.out
  have : NeZero (D.p ^ (N + k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold rootValue
  congr 1
  rw [← rootSystem_pow_shift D N k, ← pow_mul, rootSystem_pow_eq_pow]
  have hb : (PadicInt.toZModPow N z).val = (PadicInt.toZModPow (N + k) z).val % D.p ^ N := by
    rw [← PadicInt.cast_toZModPow N (N + k) (by omega) z, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hb, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
  set y := PadicInt.toZModPow (N + k) z
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (D.p ^ N)]
  push_cast
  have h0 : ((D.p : ZMod (D.p ^ (N + k)))) ^ (N + k) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination ((y.val / D.p ^ N : ℕ) : ZMod (D.p ^ (N + k))) * h0

theorem rootValue_add_pow (N : ℕ) (z w : ℤ_[D.p]) :
    rootValue D N (z + (D.p : ℤ_[D.p]) ^ N * w) = rootValue D N z := by
  unfold rootValue
  rw [show PadicInt.toZModPow N (z + (D.p : ℤ_[D.p]) ^ N * w) = PadicInt.toZModPow N z by
    rw [map_add, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
      add_zero]]

theorem norm_pow_mul_le (N : ℕ) {s : ℚ_[D.p]} (h : ‖s‖ ≤ 1) :
    ‖(D.p : ℚ_[D.p]) ^ N * s‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(D.p : ℚ_[D.p]) ^ N‖ ≤ 1 := PadicInt.norm_le_one ((D.p : ℤ_[D.p]) ^ N)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem rootValue_add (N : ℕ) (z w : ℤ_[D.p]) :
    rootValue D N (z + w) = rootValue D N z + rootValue D N w := by
  unfold rootValue
  rw [← ofMul_mul, ← pow_add]
  congr 1
  rw [rootSystem_pow_eq_pow, map_add]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem exists_pow_mul_integral (s : ℚ_[D.p]) : ∃ N : ℕ, ‖(D.p : ℚ_[D.p]) ^ N * s‖ ≤ 1 := by
  have hp : D.p.Prime := Fact.out
  have hp1 : (1 : ℝ) < D.p := by exact_mod_cast hp.one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖s‖ hp1
  refine ⟨N, ?_⟩
  rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  have hpos : (0 : ℝ) < (D.p : ℝ) ^ N := pow_pos (by linarith) N
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hN.le

theorem rootOfUnityValue_eq (a : Algebra.QpModZp D.p) (N : ℕ) (z : ℤ_[D.p])
    (h : (D.p : ℚ_[D.p]) ^ N * Quotient.out a = z) : rootOfUnityValue D a = rootValue D N z := by
  have key : ∀ N' (z' : ℤ_[D.p]), (D.p : ℚ_[D.p]) ^ N' * Quotient.out a = z' →
      rootValue D N' z' = rootValue D N z := by
    intro N' z' h'
    rw [← rootValue_shift D N N' z, ← rootValue_shift D N' N z', add_comm N' N]
    congr 1
    apply PadicInt.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    rw [← h, ← h']
    ring
  have hex : ∃ r : Additive D.Lˣ, ∃ (N : ℕ) (z : ℤ_[D.p]),
      (D.p : ℚ_[D.p]) ^ N * Quotient.out a = z ∧
        r = Additive.ofMul (rootSystemP D N ^ (PadicInt.toZModPow N z).val) :=
    ⟨_, N, z, h, rfl⟩
  obtain ⟨N', z', h', e⟩ := Classical.epsilon_spec hex
  unfold rootOfUnityValue
  rw [e]
  exact key N' z' h'

theorem rootOfUnityValue_mk (t : ℚ_[D.p]) (N : ℕ) (z : ℤ_[D.p])
    (h : (D.p : ℚ_[D.p]) ^ N * t = z) :
    rootOfUnityValue D (QuotientAddGroup.mk t) = rootValue D N z := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk t : Algebra.QpModZp D.p)) :
      Algebra.QpModZp D.p) = QuotientAddGroup.mk t := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  set o := Quotient.out (QuotientAddGroup.mk t : Algebra.QpModZp D.p)
  let w : ℤ_[D.p] := ⟨-o + t, h1⟩
  have hw : (w : ℚ_[D.p]) = -o + t := rfl
  rw [rootOfUnityValue_eq D _ N (z + (D.p : ℤ_[D.p]) ^ N * (-w)), rootValue_add_pow]
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    PadicInt.coe_neg, hw, ← h]
  ring

theorem rootOfUnityValue_add (a b : Algebra.QpModZp D.p) :
    rootOfUnityValue D (a + b) = rootOfUnityValue D a + rootOfUnityValue D b := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨N₁, h₁⟩ := exists_pow_mul_integral D s
  obtain ⟨N₂, h₂⟩ := exists_pow_mul_integral D t
  have hs : ‖(D.p : ℚ_[D.p]) ^ (N₁ + N₂) * s‖ ≤ 1 := by
    rw [pow_add, mul_comm ((D.p : ℚ_[D.p]) ^ N₁), mul_assoc]
    exact norm_pow_mul_le D N₂ h₁
  have ht : ‖(D.p : ℚ_[D.p]) ^ (N₁ + N₂) * t‖ ≤ 1 := by
    rw [pow_add, mul_assoc]
    exact norm_pow_mul_le D N₁ h₂
  obtain ⟨zs, hzs⟩ : ∃ z : ℤ_[D.p], (z : ℚ_[D.p]) = (D.p : ℚ_[D.p]) ^ (N₁ + N₂) * s :=
    ⟨⟨_, hs⟩, rfl⟩
  obtain ⟨zt, hzt⟩ : ∃ z : ℤ_[D.p], (z : ℚ_[D.p]) = (D.p : ℚ_[D.p]) ^ (N₁ + N₂) * t :=
    ⟨⟨_, ht⟩, rfl⟩
  rw [← QuotientAddGroup.mk_add, rootOfUnityValue_mk D (s + t) (N₁ + N₂) (zs + zt)
    (by rw [PadicInt.coe_add, hzs, hzt, mul_add]), rootValue_add,
    rootOfUnityValue_mk D s (N₁ + N₂) zs hzs.symm, rootOfUnityValue_mk D t (N₁ + N₂) zt hzt.symm]

theorem rootValue_smul (g : Gal(D.L/D.F)) (N : ℕ) (z : ℤ_[D.p]) :
    Additive.ofMul (g • Additive.toMul (rootValue D N z)) =
      rootValue D N (cyclotomicP D.p D.L g * z) := by
  have hp : D.p.Prime := Fact.out
  have : Fact (1 < D.p) := ⟨hp.one_lt⟩
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ := rootSystem_primitive D N
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := N) g.toRingEquiv
    (rootSystemP D N : D.L) (by rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])
  unfold rootValue
  congr 1
  apply Units.ext
  change g ((rootSystemP D N ^ (PadicInt.toZModPow N z).val : D.Lˣ) : D.L) = _
  rw [Units.val_pow_eq_pow_val, map_pow]
  change g.toRingEquiv (rootSystemP D N : D.L) ^ _ = _
  rw [hs, ← pow_mul, ← Units.val_pow_eq_pow_val]
  congr 1
  rw [rootSystem_pow_eq_pow, map_mul]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rfl

end B0199.Moment.Local
