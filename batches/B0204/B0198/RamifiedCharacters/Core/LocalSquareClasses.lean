module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0198.RamifiedCharacters

open NumberField Polynomial B0198.RamifiedCharacters B0198.Arithmetic
open scoped Pointwise

section Root

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]

omit [CharZero L] in
theorem integral_of_quadratic {u : L} {s y : 𝓞 L}
    (h : u ^ 2 + (s : L) * u - (s : L) * y = 0) : IsIntegral ℤ u := by
  have hA : IsIntegral (integralClosure ℤ L) u := by
    refine ⟨X ^ 2 + C (⟨(s : L), RingOfIntegers.isIntegral_coe s⟩ : integralClosure ℤ L) * X -
      C (⟨(s : L) * y, mul_mem (RingOfIntegers.isIntegral_coe s)
        (RingOfIntegers.isIntegral_coe y)⟩ : integralClosure ℤ L), by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact h
  exact isIntegral_trans u hA

omit [CharZero L] in
theorem coe_smul_ringOfIntegers (g : Gal(L/K)) (x : 𝓞 L) : ((g • x : 𝓞 L) : L) = g x := rfl

theorem stabilizer_fixes_root (g : Gal(L/K)) {P : Ideal (𝓞 L)} (hP : P.IsPrime)
    (hg : g • P = P) {z : L} {s y : 𝓞 L} (hs : s ∉ P) (hgs : g (s : L) = s) (hy : y ∈ P)
    (hz : (s : L) * (z ^ 2 - 1) = 4 * y) (hgz : g (z ^ 2) = z ^ 2) : g z = z := by
  have hq : ((s : L) * (z - 1) / 2) ^ 2 + (s : L) * ((s : L) * (z - 1) / 2) - (s : L) * y = 0 := by
    linear_combination ((s : L) / 4) * hz
  let u : 𝓞 L := ⟨(s : L) * (z - 1) / 2, integral_of_quadratic hq⟩
  have hu : (u : L) = (s : L) * (z - 1) / 2 := rfl
  have hprod : u * (u + s) = s * y := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 L) L (u * (u + s)) = algebraMap (𝓞 L) L (s * y)
    rw [map_mul, map_add, map_mul]
    change (u : L) * ((u : L) + s) = s * y
    rw [hu]
    linear_combination hq
  have hmem : u * (u + s) ∈ P := hprod ▸ P.mul_mem_left s hy
  have hsq : (g z) ^ 2 = z ^ 2 := by rw [← map_pow, hgz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  exfalso
  have hgs' : g • s = s := RingOfIntegers.ext hgs
  have hgu : g • u = -s - u := by
    apply RingOfIntegers.ext
    rw [coe_smul_ringOfIntegers]
    change g ((s : L) * (z - 1) / 2) = algebraMap (𝓞 L) L (-s - u)
    rw [map_sub, map_neg]
    change g ((s : L) * (z - 1) / 2) = -(s : L) - (u : L)
    rw [hu, map_div₀, map_mul, map_sub, hgs, h, map_one, map_ofNat]
    ring
  have hstab : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    have := Ideal.smul_mem_pointwise_smul g x P hx
    rwa [hg] at this
  rcases hP.mem_or_mem hmem with h1 | h1
  · have h2 := hstab u h1
    rw [hgu] at h2
    have h3 : -s ∈ P := by
      have := P.add_mem h2 h1
      rwa [sub_add_cancel] at this
    exact hs (by simpa using h3)
  · have h2 := hstab (u + s) h1
    rw [smul_add, hgu, hgs', show -s - u + s = -u by ring] at h2
    have h3 := P.add_mem h1 h2
    rw [add_neg_cancel_comm] at h3
    exact hs h3

end Root

section Counting

variable {K : Type} [Field K] [NumberField K] (w : Ideal (𝓞 K)) [w.IsMaximal]

theorem two_le_absNorm (hw : w ≠ ⊥) : 2 ≤ Ideal.absNorm w := by
  have h0 : Ideal.absNorm w ≠ 0 := fun h => hw (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm w ≠ 1 := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem two_pow_le_absNorm (hw : w ≠ ⊥) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {a : ℕ}
    (h : I ≤ w ^ a) : 2 ^ a ≤ Ideal.absNorm I := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le h
  rw [map_pow] at hd
  have hpos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  calc 2 ^ a ≤ Ideal.absNorm w ^ a := Nat.pow_le_pow_left (two_le_absNorm w hw) a
    _ ≤ Ideal.absNorm I := Nat.le_of_dvd hpos hd

theorem exists_order (hw : w ≠ ⊥) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ a, I ≤ w ^ a ∧ ¬ I ≤ w ^ (a + 1) := by
  classical
  have hlt : ∀ n : ℕ, n < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hex : ∃ a, ¬ I ≤ w ^ (a + 1) := by
    refine ⟨Ideal.absNorm I, fun h => ?_⟩
    have h1 := two_pow_le_absNorm w hw hI h
    have h2 := hlt (Ideal.absNorm I + 1)
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | a
  · simp
  · have hmin := Nat.find_min hex (show a < Nat.find hex by omega)
    exact not_not.mp hmin

theorem exists_factor (hw : w ≠ ⊥) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ a, ∃ J : Ideal (𝓞 K), I = w ^ a * J ∧ ¬ J ≤ w := by
  obtain ⟨a, ha, ha'⟩ := exists_order w hw hI
  obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr ha
  refine ⟨a, J, rfl, fun hJ => ha' ?_⟩
  rw [pow_succ]
  exact Ideal.mul_mono_right hJ

theorem order_four_le (hw : w ≠ ⊥) {b : ℕ} (h : Ideal.span {(4 : 𝓞 K)} ≤ w ^ b) :
    b ≤ 2 * Module.finrank ℚ K := by
  have h4 : Ideal.span {(4 : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    norm_num
  have h1 := two_pow_le_absNorm w hw h4 h
  rw [Ideal.absNorm_span_singleton] at h1
  have hn : Algebra.norm ℤ (4 : 𝓞 K) = 4 ^ Module.finrank ℚ K := by
    rw [show (4 : 𝓞 K) = algebraMap ℤ (𝓞 K) 4 from (map_ofNat _ 4).symm,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
  rw [hn, Int.natAbs_pow] at h1
  have h2 : 2 ^ b ≤ 2 ^ (2 * Module.finrank ℚ K) := by
    rw [pow_mul]
    simpa using h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

theorem exists_congruence (hw : w ≠ ⊥) {r r' : 𝓞 K} (hr' : r' ∉ w ^ 2)
    (hrr : r - r' ∈ w ^ (2 * Module.finrank ℚ K + 2)) :
    ∃ s ∉ w, ∃ y ∈ w, s * (r - r') = 4 * r' * y := by
  have hr0 : r' ≠ 0 := fun h => hr' (h ▸ zero_mem _)
  have h4 : Ideal.span {(4 : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    norm_num
  have hr0' : Ideal.span {r'} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hr0
  obtain ⟨b, J₁, hJ₁, hJ₁w⟩ := exists_factor w hw h4
  obtain ⟨c, J₂, hJ₂, hJ₂w⟩ := exists_factor w hw hr0'
  have hb : b ≤ 2 * Module.finrank ℚ K := order_four_le w hw (by
    rw [hJ₁]
    exact ((Ideal.mul_mono_right le_top).trans_eq (Ideal.mul_top _)))
  have hc : c ≤ 1 := by
    by_contra hc
    apply hr'
    have : Ideal.span {r'} ≤ w ^ 2 := by
      rw [hJ₂]
      exact ((Ideal.mul_mono_right le_top).trans_eq (Ideal.mul_top _)).trans
        (Ideal.pow_le_pow_right (by omega))
    exact this (Ideal.mem_span_singleton_self r')
  have hJ : ¬ J₁ * J₂ ≤ w := by
    rw [(Ideal.IsMaximal.isPrime ‹_›).mul_le]
    exact not_or.mpr ⟨hJ₁w, hJ₂w⟩
  obtain ⟨s, hsJ, hsw⟩ := IsConcreteLE.not_le_iff_exists.mp hJ
  refine ⟨s, hsw, ?_⟩
  have hmem : s * (r - r') ∈ Ideal.span {4 * r'} * w := by
    have e : Ideal.span {4 * r'} * w = w ^ (b + c + 1) * (J₁ * J₂) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hJ₁, hJ₂, pow_succ, pow_add]
      ring
    rw [e, mul_comm s]
    refine Ideal.mul_mem_mul ?_ hsJ
    exact Ideal.pow_le_pow_right (by omega) hrr
  obtain ⟨y, hy, e⟩ := Ideal.mem_span_singleton_mul.mp hmem
  exact ⟨y, hy, e.symm⟩

theorem exists_uniformizer (hw : w ≠ ⊥) : ∃ π ∈ w, π ∉ w ^ 2 := by
  by_contra h
  have h' : w ≤ w ^ 2 := fun π hπ => by
    by_contra h2
    exact h ⟨π, hπ, h2⟩
  have e : w ^ 2 = w := le_antisymm (Ideal.pow_le_self two_ne_zero) h'
  have hn := congrArg Ideal.absNorm e
  rw [map_pow] at hn
  have h2 := two_le_absNorm w hw
  nlinarith

theorem exists_square_reduction (hw : w ≠ ⊥) {x : 𝓞 K} (hx : x ≠ 0) :
    ∃ σ ∉ w, ∃ π ∈ w, π ≠ 0 ∧
      ∃ q : ℕ, ∃ r : 𝓞 K, r ∉ w ^ 2 ∧ σ ^ 2 * x = π ^ (2 * q) * r := by
  have hwp : w.IsPrime := Ideal.IsMaximal.isPrime ‹_›
  obtain ⟨π, hπ, hπ2⟩ := exists_uniformizer w hw
  have hπ0 : Ideal.span {π} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact hπ2 (zero_mem _)
  obtain ⟨c, E, hE, hEw⟩ := exists_factor w hw hπ0
  have hc : c = 1 := by
    rcases Nat.lt_or_ge c 1 with h | h
    · exfalso
      obtain rfl : c = 0 := by omega
      have hu : Ideal.span {π} ≤ w := (Ideal.span_singleton_le_iff_mem w).mpr hπ
      rw [hE, pow_zero, one_mul] at hu
      exact hEw hu
    · by_contra h'
      apply hπ2
      have : Ideal.span {π} ≤ w ^ 2 := by
        rw [hE]
        exact ((Ideal.mul_mono_right le_top).trans_eq (Ideal.mul_top _)).trans
          (Ideal.pow_le_pow_right (by omega))
      exact this (Ideal.mem_span_singleton_self π)
  subst hc
  rw [pow_one] at hE
  have hx0 : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hx
  obtain ⟨m, hm, hm'⟩ := exists_order w hw hx0
  have hxm : x ∈ w ^ m := hm (Ideal.mem_span_singleton_self x)
  have hxm' : x ∉ w ^ (m + 1) := fun h =>
    hm' ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have hEq : ¬ E ^ (m / 2) ≤ w := fun h => hEw (hwp.le_of_pow_le h)
  obtain ⟨σ, hσE, hσw⟩ := IsConcreteLE.not_le_iff_exists.mp hEq
  refine ⟨σ, hσw, π, hπ, fun h => hπ2 (h ▸ zero_mem _), m / 2, ?_⟩
  have hmem : σ ^ 2 * x ∈ Ideal.span {π ^ (2 * (m / 2))} := by
    rw [← Ideal.span_singleton_pow, hE, mul_pow, mul_comm (w ^ _)]
    refine Ideal.mul_mem_mul ?_ ?_
    · have := Ideal.pow_mem_pow hσE 2
      rwa [← pow_mul, mul_comm] at this
    · exact Ideal.pow_le_pow_right (by omega) hxm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨r, fun hr2 => hxm' ?_, hr⟩
  have hrm : r ∈ w ^ (m % 2 + 1) := Ideal.pow_le_pow_right (by omega) hr2
  have hprod : x * σ ^ 2 ∈ w ^ (m + 1) := by
    rw [mul_comm, hr]
    have e : m + 1 = 2 * (m / 2) + (m % 2 + 1) := by omega
    rw [e, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ _) hrm
  have hrad : (w ^ (m + 1)).radical = w := by
    refine le_antisymm ((hwp.radical_le_iff).mpr (Ideal.pow_le_self (by omega))) ?_
    intro y hy
    exact ⟨m + 1, Ideal.pow_mem_pow hy _⟩
  have hprim : (w ^ (m + 1)).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; infer_instance)
  rcases (Ideal.isPrimary_iff.mp hprim).2 hprod with h | h
  · exact h
  · rw [hrad] at h
    exact absurd (hwp.mem_of_pow_mem 2 h) hσw

theorem exists_integral_square_class (hw : w ≠ ⊥) (α : Kˣ) :
    ∃ γ : Kˣ, ∃ r : 𝓞 K, r ∉ w ^ 2 ∧ (α : K) * (γ : K) ^ 2 = r := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (α : K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact α.ne_zero hab.symm
  obtain ⟨σ, hσ, π, -, hπ0, q, r, hr, e⟩ :=
    exists_square_reduction w hw (mul_ne_zero ha0 hb0)
  have hσ0 : σ ≠ 0 := fun h => hσ (h ▸ zero_mem _)
  have hσK : algebraMap (𝓞 K) K σ ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hσ0
  have hπK : algebraMap (𝓞 K) K π ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hπ0
  have hγ : algebraMap (𝓞 K) K b * algebraMap (𝓞 K) K σ / algebraMap (𝓞 K) K π ^ q ≠ 0 :=
    div_ne_zero (mul_ne_zero hbK hσK) (pow_ne_zero q hπK)
  refine ⟨Units.mk0 _ hγ, r, hr, ?_⟩
  have e' := congrArg (algebraMap (𝓞 K) K) e
  simp only [map_mul, map_pow] at e'
  rw [Units.val_mk0, ← hab]
  change _ = algebraMap (𝓞 K) K r
  field_simp
  rw [pow_mul] at e'
  linear_combination e'

omit [w.IsMaximal] in
theorem card_quotient_pow (n : ℕ) : Nat.card (𝓞 K ⧸ w ^ n) = Ideal.absNorm w ^ n := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]

end Counting

section Characters

theorem coe_algebraMap_ringOfIntegers {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : 𝓞 K) : ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) = algebraMap K L x := rfl

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [CharZero L] [Normal K L]

theorem exists_character_separation (P : Ideal (𝓞 L)) (hP : P.IsPrime) (w : Ideal (𝓞 K))
    [w.IsMaximal] (hw : w ≠ ⊥) (hPw : P.LiesOver w) :
    ∃ κ : {χ : Gal(L/K) → ZMod 2 // IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h} →
        𝓞 K ⧸ w ^ (2 * Module.finrank ℚ K + 2),
      ∀ χ χ', κ χ = κ χ' → ∀ g : Gal(L/K), g • P = P → χ.val g = χ'.val g := by
  classical
  let _ : TopologicalSpace Binary := ⊥
  have _ : DiscreteTopology Binary := ⟨rfl⟩
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let toQ : {χ : Gal(L/K) → ZMod 2 // IsLocallyConstant χ ∧ ∀ g h, χ (g * h) = χ g + χ h} →
      QuadraticCharacter K L := fun χ =>
    ⟨χ.1, χ.2.1.continuous, χ.2.2, fun g hg => absurd hg (Set.notMem_empty g)⟩
  choose a z hz hzχ using fun χ => quadratic_generator h2 (toQ χ)
  choose γ r hr hγr using fun χ => exists_integral_square_class w hw (a χ)
  refine ⟨fun χ => Ideal.Quotient.mk _ (r χ), fun χ χ' hκ g hg => ?_⟩
  have hrr := Ideal.Quotient.eq.mp hκ
  obtain ⟨s, hs, y, hy, e⟩ := exists_congruence w hw (hr χ') hrr
  let Z := fun ψ => z ψ * algebraMap K L (γ ψ)
  have hZ : ∀ ψ, Z ψ ^ 2 = algebraMap K L (algebraMap (𝓞 K) K (r ψ)) := fun ψ => by
    simp only [Z, mul_pow, hz ψ, ← map_pow, ← map_mul, hγr ψ]
  have hZfix : ∀ ψ, g (Z ψ) = Z ψ ↔ g (z ψ) = z ψ := fun ψ => by
    simp only [Z, map_mul, g.commutes]
    have hγ0 : algebraMap K L (γ ψ) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr (γ ψ).ne_zero
    exact mul_left_inj' hγ0
  have hrne : ∀ ψ, algebraMap K L (algebraMap (𝓞 K) K (r ψ)) ≠ 0 := fun ψ => by
    have hr0' : r ψ ≠ 0 := fun h' => hr ψ (h' ▸ zero_mem _)
    rw [map_ne_zero_iff _ (algebraMap K L).injective]
    exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hr0'
  have hZne : ∀ ψ, Z ψ ≠ 0 := fun ψ h => hrne ψ (by rw [← hZ ψ, h, zero_pow two_ne_zero])
  have hZ0 : Z χ' ≠ 0 := hZne χ'
  have hfix : g (Z χ / Z χ') = Z χ / Z χ' := by
    refine stabilizer_fixes_root g hP hg (s := algebraMap (𝓞 K) (𝓞 L) s)
      (y := algebraMap (𝓞 K) (𝓞 L) y) ?_ ?_ ?_ ?_ ?_
    · rwa [← Ideal.mem_of_liesOver P w]
    · rw [coe_algebraMap_ringOfIntegers, g.commutes]
    · rwa [← Ideal.mem_of_liesOver P w]
    · rw [coe_algebraMap_ringOfIntegers, coe_algebraMap_ringOfIntegers, div_pow, hZ, hZ]
      have e' := congrArg (fun t => algebraMap K L (algebraMap (𝓞 K) K t)) e
      simp only [map_mul, map_sub, map_ofNat] at e'
      have hr' := hrne χ'
      field_simp
      linear_combination e'
    · rw [div_pow, hZ, hZ, ← map_div₀, g.commutes]
  have hq0 : Z χ / Z χ' ≠ 0 := div_ne_zero (hZne χ) hZ0
  have hsplit : Z χ = Z χ / Z χ' * Z χ' := by rw [div_mul_cancel₀ _ hZ0]
  have hgZ : g (Z χ) = Z χ / Z χ' * g (Z χ') := by
    conv_lhs => rw [hsplit]
    rw [map_mul, hfix]
  have hiff : g (z χ) = z χ ↔ g (z χ') = z χ' := by
    rw [← hZfix, ← hZfix, hgZ]
    conv_lhs => rhs; rw [hsplit]
    exact mul_right_inj' hq0
  have hval : ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v := by decide
  exact hval _ _ ((hzχ χ g).symm.trans (hiff.trans (hzχ χ' g)))

end Characters

end B0198.RamifiedCharacters
