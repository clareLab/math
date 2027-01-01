module

public import B0199.Moment.Arith.TameRoots

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem ord_mul' {K : Type} [Field K] [NumberField K] (Q : PrimeIdeal K) (a b : Kˣ) :
    ord Q (a * b) = ord Q a + ord Q b := by
  simp only [ord, map_mul, toAdd_mul]
  ring

theorem ord_zpow' {K : Type} [Field K] [NumberField K] (Q : PrimeIdeal K) (a : Kˣ) (n : ℤ) :
    ord Q (a ^ n) = n * ord Q a := by
  simp only [ord, map_zpow, toAdd_zpow, smul_eq_mul]
  ring

theorem zpow_pow_comm {M : Type} [DivisionMonoid M] (a : M) (m : ℤ) (n : ℕ) :
    (a ^ m) ^ n = (a ^ n) ^ m := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

omit [NumberField F] in
theorem fixes_adjoin_of_fixes (ζ : L) (σ : Gal(L/F)) (h : σ ζ = ζ) :
    σ ∈ (adjoin F {ζ}).fixingSubgroup := by
  have hle : adjoin F {ζ} ≤ fixedField (MulAction.stabilizer Gal(L/F) ζ) := by
    rw [adjoin_le_iff, Set.singleton_subset_iff]
    exact (mem_fixedField_iff _ _).mpr fun g hg => hg
  rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup] at hle
  exact hle h

variable [IsAlgClosure F L]

theorem inertia_character_multiple (χ : PChar p F L) (q : PrimeIdeal F)
    (hq : (p : 𝓞 F) ∉ q.asIdeal) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (x : Fˣ) (hx : ord q x = 1)
    (y : L) (hy : y ^ p = algebraMap F L x.val) :
    ∃ a : ZMod p, ∀ σ ∈ (primeAbove L q).inertia Gal(L/F), ∀ k : ℕ, σ y = ζ ^ k * y →
      Multiplicative.toAdd (χ.1 σ) = a * k := by
  classical
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q with hPdef
  have hpP : (p : 𝓞 L) ∉ P := p_notMem_of_liesOver p q hq P
  have hpos := (Fact.out : p.Prime).pos
  have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set K := adjoin F {ζ} with hKdef
  have hint : IsIntegral F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional F K := adjoin.finiteDimensional hint
  have : NumberField K := NumberField.of_module_finite F K
  have hζK : ζ ∈ K := mem_adjoin_simple_self F ζ
  have hIK : ∀ σ ∈ P.inertia Gal(L/F), σ ∈ K.fixingSubgroup := fun σ hσ =>
    fixes_adjoin_of_fixes ζ σ (inertia_fixes_root_of_unity p P hpP σ hσ ζ hζ.pow_eq_one)
  obtain ⟨r, hr0, hrK, hσr⟩ := exists_kummer_root χ K ζ hζ hζK
  let Q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have : P.LiesOver Q.asIdeal := ⟨rfl⟩
  have hqK : (p : 𝓞 K) ∉ Q.asIdeal := by
    intro h
    apply hpP
    have h' := Ideal.mem_comap.mp h
    rwa [map_natCast] at h'
  have hK : ∀ σ ∈ P.inertia Gal(L/F), ∀ z : K, σ (algebraMap K L z) = algebraMap K L z :=
    fun σ hσ z => (mem_fixingSubgroup_iff _ _).mp (hIK σ hσ) z z.2
  set βK : K := ⟨r ^ p, hrK⟩
  have hβ0 : βK ≠ 0 := by
    intro h
    have h' : r ^ p = 0 := congrArg Subtype.val h
    exact hr0 (pow_eq_zero_iff hpos.ne' |>.mp h')
  set β : Kˣ := Units.mk0 βK hβ0
  have hβL : algebraMap K L β.val = r ^ p := rfl
  set xK : Kˣ := Units.map (algebraMap F K).toMonoidHom x
  have hxK : algebraMap K L xK.val = algebraMap F L x.val :=
    (IsScalarTower.algebraMap_apply F K L x.val).symm
  set A := ord Q β with hA
  set B := ord Q xK with hB
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne', eq_comm, map_eq_zero_iff _ (algebraMap F L).injective] at hy
    exact x.ne_zero hy
  have hκ : ¬ ∀ σ ∈ P.inertia Gal(L/F), σ y = y := by
    intro hfix
    have hd := B0198.RamifiedCharacters.inertia_divisibility F L q P hP hlies p hpos x y hy hfix
    rw [hx] at hd
    have h1 := Int.eq_one_of_dvd_one (by positivity) hd
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h1)
  have hrσ : ∀ σ ∈ P.inertia Gal(L/F), σ r = ζ ^ (Multiplicative.toAdd (χ.1 σ)).val * r :=
    fun σ hσ => hσr σ (hIK σ hσ)
  have hval : ∀ σ ∈ P.inertia Gal(L/F), ∀ k : ℕ, σ y = ζ ^ k * y →
      (B : ZMod p) * Multiplicative.toAdd (χ.1 σ) = (A : ZMod p) * k := by
    intro σ hσ k hk
    set cv := (Multiplicative.toAdd (χ.1 σ)).val
    set c : Kˣ := β ^ B * xK ^ (-A)
    have hc : ord Q c = 0 := by
      rw [ord_mul', ord_zpow', ord_zpow', ← hA, ← hB]
      ring
    set w : L := r ^ B * y ^ (-A)
    have hw : w ^ p = algebraMap K L c.val := by
      simp only [w, c, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hβL, hxK]
      rw [mul_pow, zpow_pow_comm, zpow_pow_comm, hy]
    have hτw := inertia_fixes_root_of_dvd p Q hqK P σ hσ (hK σ hσ) c
      (by rw [hc]; exact dvd_zero _) w hw
    have hw0 : w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hr0) (zpow_ne_zero _ hy0)
    have hσw : σ w = ζ ^ ((cv : ℤ) * B - k * A) * w := by
      have e1 : σ w = (ζ ^ cv * r) ^ B * (ζ ^ k * y) ^ (-A) := by
        simp only [w, map_mul, map_zpow₀, hrσ σ hσ, hk]
        rfl
      rw [e1, mul_zpow, mul_zpow, ← zpow_natCast ζ cv, ← zpow_natCast ζ k, ← zpow_mul, ← zpow_mul,
        mul_neg, sub_eq_add_neg, zpow_add₀ hζ0]
      ring
    rw [hσw] at hτw
    have h1 : ζ ^ ((cv : ℤ) * B - k * A) = 1 := by
      have := mul_right_cancel₀ hw0 (hτw.trans (one_mul w).symm)
      exact this
    have hdvd := (hζ.zpow_eq_one_iff_dvd _).mp h1
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    linear_combination hz
  by_cases hA0 : (A : ZMod p) = 0
  · refine ⟨0, fun σ hσ k hk => ?_⟩
    have hpA : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
    have hτr := inertia_fixes_root_of_dvd p Q hqK P σ hσ (hK σ hσ) β hpA r hβL.symm
    rw [hrσ σ hσ] at hτr
    have h1 : ζ ^ (Multiplicative.toAdd (χ.1 σ)).val = 1 := by
      have := mul_right_cancel₀ hr0 (hτr.trans (one_mul r).symm)
      exact this
    have hdvd := (hζ.pow_eq_one_iff_dvd _).mp h1
    have hlt := ZMod.val_lt (Multiplicative.toAdd (χ.1 σ))
    have h0 : (Multiplicative.toAdd (χ.1 σ)).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [ZMod.val_eq_zero] at h0
    rw [h0, zero_mul]
  · have hB0 : (B : ZMod p) ≠ 0 := by
      intro hB0
      apply hκ
      intro σ hσ
      have hξ : (σ y / y) ^ p = 1 := by
        rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]
        rw [← hy]
        exact pow_ne_zero _ hy0
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ
      have hk' : σ y = ζ ^ k * y := by rw [hk, div_mul_cancel₀ _ hy0]
      have h := hval σ hσ k hk'
      rw [hB0, zero_mul, eq_comm] at h
      have hk0 : (k : ZMod p) = 0 := (mul_eq_zero.mp h).resolve_left hA0
      rw [ZMod.natCast_eq_zero_iff] at hk0
      rw [hk', (hζ.pow_eq_one_iff_dvd k).mpr hk0, one_mul]
    refine ⟨(A : ZMod p) / B, fun σ hσ k hk => ?_⟩
    have h := hval σ hσ k hk
    field_simp
    linear_combination h

end B0199.Moment.Arith
