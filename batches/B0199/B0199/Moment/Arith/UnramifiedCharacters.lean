module

public import B0199.Moment.Arith.AllowedPrimes
public import B0199.Moment.Arith.Kummer
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.Arithmetic.PowerClasses

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

omit [Fact p.Prime] [NumberField F] in
theorem inv_mul_mul_mem_inertia (P : Ideal (𝓞 L)) (g σ : Gal(L/F))
    (hσ : σ ∈ (g • P).inertia Gal(L/F)) : g⁻¹ * σ * g ∈ P.inertia Gal(L/F) := by
  rw [Ideal.mem_inertia] at hσ ⊢
  intro x
  have h := hσ (g • x)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul, ← mul_smul,
    inv_smul_smul] at h
  exact h

variable [IsAlgClosure F L]

theorem trivial_on_inertia (ψ : PChar p F L) (q : PrimeIdeal F)
    (hψ : ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ψ.1 g = 1) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver q.asIdeal] : ∀ σ ∈ P.inertia Gal(L/F), ψ.1 σ = 1 := by
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨g, hg⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy F L q (primeAbove L q) P
    hP hlies inferInstance inferInstance
  intro σ hσ
  rw [← hg] at hσ
  have h := hψ _ (inv_mul_mul_mem_inertia _ g σ hσ)
  rw [map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h
  exact h

theorem finite_unramified (T : Finset (PrimeIdeal F)) :
    {ψ : PChar p F L | ∀ q : PrimeIdeal F, q ∉ T →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ψ.1 g = 1}.Finite := by
  classical
  set K := muField p F L with hKdef
  set N := K.fixingSubgroup with hN
  have hpos := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  have hroot : ∀ x : L, x ^ p = 1 → x ∈ K := fun x hx => subset_adjoin F _ hx
  have hζK : ζ ∈ K := hroot ζ hζ.pow_eq_one
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  choose r hr0 hrK hσr using fun ψ : PChar p F L => exists_kummer_root ψ K ζ hζ hζK
  have hβ0 : ∀ ψ, (⟨r ψ ^ p, hrK ψ⟩ : K) ≠ 0 := fun ψ h =>
    hr0 ψ (pow_eq_zero_iff hpos.ne' |>.mp (congrArg Subtype.val h))
  let β : PChar p F L → Kˣ := fun ψ => Units.mk0 ⟨r ψ ^ p, hrK ψ⟩ (hβ0 ψ)
  have hβL : ∀ ψ, algebraMap K L (β ψ).val = r ψ ^ p := fun ψ => rfl
  set TK := B0198.Moment.Arith.primesAbove K T with hTK
  set U := {ψ : PChar p F L | ∀ q : PrimeIdeal F, q ∉ T →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ψ.1 g = 1} with hU
  have hval : ∀ ψ ∈ U, ∀ Q : PrimeIdeal K, Q ∉ TK → (p : ℤ) ∣ ord Q (β ψ) := by
    intro ψ hψ Q hQ
    set q := B0198.Moment.Arith.primeBelow K Q with hq
    have hqT : q ∉ T := fun h => hQ ((B0198.Moment.Arith.mem_primesAbove K T Q).mpr h)
    obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) Q
    set P := primeAbove L Q with hPdef
    have : P.LiesOver q.asIdeal := Ideal.LiesOver.trans P Q.asIdeal q.asIdeal
    have htriv := trivial_on_inertia ψ q (hψ q hqT) P
    refine B0198.RamifiedCharacters.inertia_divisibility K L Q P hP hlies p hpos (β ψ) (r ψ)
      (hβL ψ).symm fun g hg => ?_
    set g' : Gal(L/F) := (K.fixingSubgroupEquiv.symm g).1 with hg'
    have hg'N : g' ∈ N := (K.fixingSubgroupEquiv.symm g).2
    have hg'I : g' ∈ P.inertia Gal(L/F) := by
      rw [Ideal.mem_inertia] at hg ⊢
      exact fun x => hg x
    have e := hσr ψ g' hg'N
    rw [htriv g' hg'I] at e
    have e2 : g' (r ψ) = r ψ := by simpa using e
    exact e2
  let Φ : PChar p F L → (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) ×
      (Gal(L/F) ⧸ N → Multiplicative (ZMod p)) := fun ψ =>
    (QuotientGroup.mk (β ψ), fun c => ψ.1 c.out)
  have hP5 := finitePowerClasses K p hpos TK
  have : Finite (Gal(L/F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N K.fixingSubgroup_isOpen
  refine Set.Finite.of_injOn (f := Φ) (t := {a | ∃ x : Kˣ, QuotientGroup.mk x = a ∧
      ∀ Q : PrimeIdeal K, Q ∉ TK → (p : ℤ) ∣ ord Q x} ×ˢ Set.univ) ?_ ?_
    (hP5.prod Set.finite_univ)
  · intro ψ hψ
    exact ⟨⟨β ψ, rfl, hval ψ hψ⟩, Set.mem_univ _⟩
  · intro ψ₁ _ ψ₂ _ he
    simp only [Φ, Prod.mk.injEq] at he
    obtain ⟨hb, hc⟩ := he
    obtain ⟨γ, hγ⟩ := QuotientGroup.eq.mp hb
    have hN' : ∀ σ ∈ N, ψ₁.1 σ = ψ₂.1 σ := by
      intro σ hσ
      have hγL : algebraMap K L (γ ^ p).val = algebraMap K L ((β ψ₁)⁻¹ * β ψ₂).val := by
        rw [← hγ]
        rfl
      set u : L := r ψ₂ / (r ψ₁ * algebraMap K L γ.val) with hu
      have hγ0 : algebraMap K L γ.val ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (algebraMap K L).injective]
        exact γ.ne_zero
      have hu0 : u ≠ 0 := div_ne_zero (hr0 ψ₂) (mul_ne_zero (hr0 ψ₁) hγ0)
      have hup : u ^ p = 1 := by
        have h1 : algebraMap K L γ.val ^ p = (r ψ₁ ^ p)⁻¹ * r ψ₂ ^ p := by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, hγL, Units.val_mul, map_mul,
            Units.val_inv_eq_inv_val, map_inv₀, hβL, hβL]
        rw [hu, div_pow, mul_pow, h1]
        field_simp [pow_ne_zero p (hr0 ψ₁), pow_ne_zero p (hr0 ψ₂)]
      have hσu : σ u = u := by
        have huK : u ∈ K := hroot u hup
        exact (mem_fixingSubgroup_iff _ _).mp hσ u huK
      have hσγ : σ (algebraMap K L γ.val) = algebraMap K L γ.val :=
        (mem_fixingSubgroup_iff _ _).mp hσ _ (γ.val).2
      have e : σ u = ζ ^ (Multiplicative.toAdd (ψ₂.1 σ)).val /
          ζ ^ (Multiplicative.toAdd (ψ₁.1 σ)).val * u := by
        rw [hu, map_div₀, map_mul, hσr ψ₁ σ hσ, hσr ψ₂ σ hσ, hσγ]
        ring
      rw [hσu] at e
      have hz : ζ ^ (Multiplicative.toAdd (ψ₂.1 σ)).val =
          ζ ^ (Multiplicative.toAdd (ψ₁.1 σ)).val := by
        have hz0 := pow_ne_zero (Multiplicative.toAdd (ψ₁.1 σ)).val
          (hζ.ne_zero (Fact.out : p.Prime).ne_zero)
        have h1 : ζ ^ (Multiplicative.toAdd (ψ₂.1 σ)).val /
            ζ ^ (Multiplicative.toAdd (ψ₁.1 σ)).val = 1 := by
          have := mul_right_cancel₀ hu0 (e.symm.trans (one_mul u).symm)
          exact this
        rwa [div_eq_one_iff_eq hz0] at h1
      have hij := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hz
      have := ZMod.val_injective p hij
      exact (congrArg Multiplicative.ofAdd this).symm
    apply Subtype.ext
    refine MonoidHom.ext fun g => ?_
    set c : Gal(L/F) ⧸ N := QuotientGroup.mk g with hcdef
    have hn : c.out⁻¹ * g ∈ N := QuotientGroup.eq.mp ((QuotientGroup.out_eq' c).trans hcdef)
    have h1 : ψ₁.1 c.out = ψ₂.1 c.out := congrFun hc c
    have e1 : ψ₁.1 g = ψ₁.1 c.out * ψ₁.1 (c.out⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
    have e2 : ψ₂.1 g = ψ₂.1 c.out * ψ₂.1 (c.out⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
    rw [e1, e2, h1, hN' _ hn]

end B0199.Moment.Arith
