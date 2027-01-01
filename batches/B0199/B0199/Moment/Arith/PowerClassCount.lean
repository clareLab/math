module

public import B0199.Moment.Arith.SupportPrimes
public import Mathlib.FieldTheory.KrullTopology

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical

theorem continuous_restrictScalars {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] (K : IntermediateField F L) :
    Continuous fun σ : Gal(L/K) => (σ.restrictScalars F : Gal(L/F)) := by
  let φ : Gal(L/K) →* Gal(L/F) :=
    { toFun := fun σ => σ.restrictScalars F
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine continuous_of_continuousAt_one φ ?_
  intro s hs
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff F L s).mp hs
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  let b := Module.finBasis F E
  set B : Set L := Set.range fun i => (b i : L) with hB
  have : Finite B := (Set.finite_range _).to_subtype
  have hint : ∀ x ∈ B, IsIntegral K x := fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : FiniteDimensional K (adjoin K B) := finiteDimensional_adjoin hint
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff K L]
  refine ⟨adjoin K B, inferInstance, fun σ hσ => hsub ((mem_fixingSubgroup_iff E _).mpr
    fun x hx => ?_)⟩
  have hσB : ∀ i, σ (b i : L) = b i := fun i =>
    (mem_fixingSubgroup_iff _ _).mp hσ _ (subset_adjoin K B ⟨i, rfl⟩)
  have hx' : ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : L) = x := by
    have e : ((∑ i, b.repr ⟨x, hx⟩ i • b i : E) : L) = x :=
      congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    refine Eq.trans ?_ e
    push_cast
    rfl
  show σ x = x
  rw [← hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, hσB i, IsScalarTower.algebraMap_apply F K L, AlgEquiv.commutes]

def powerClassSet (p : ℕ) (K : Type) [Field K] [NumberField K] (T : Finset (PrimeIdeal K)) :
    Set (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) :=
  {a | ∃ x : Kˣ, QuotientGroup.mk x = a ∧ ∀ Q : PrimeIdeal K, Q ∉ T → (p : ℤ) ∣ ord Q x}

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] in
theorem ord_dvd_of_mk_eq (Q : PrimeIdeal K) {x y : Kˣ}
    (h : (QuotientGroup.mk x : Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = QuotientGroup.mk y)
    (hx : (p : ℤ) ∣ ord Q x) : (p : ℤ) ∣ ord Q y := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp h
  have e : y = x * c ^ p := by
    have hc' : c ^ p = x⁻¹ * y := hc
    rw [hc', mul_inv_cancel_left]
  rw [e, ord_mul', ← zpow_natCast, ord_zpow']
  exact dvd_add hx (dvd_mul_right _ _)

theorem powerClassSet_finite (T : Finset (PrimeIdeal K)) : (powerClassSet p K T).Finite :=
  finitePowerClasses K p (Fact.out : p.Prime).pos T

theorem ncard_powerClassSet_le (T : Finset (PrimeIdeal K)) :
    (powerClassSet p K T).ncard ≤ (powerClassSet p K ∅).ncard * p ^ T.card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set s := (powerClassSet_finite (p := p) T).toFinset with hs
  rw [Set.ncard_eq_toFinset_card _ (powerClassSet_finite T), ← hs]
  let v : (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) → (T → ZMod p) := fun a Q =>
    ((ord Q.1 (Quotient.out a) : ℤ) : ZMod p)
  have hmem : ∀ a ∈ s, ∀ Q : PrimeIdeal K, Q ∉ T → (p : ℤ) ∣ ord Q (Quotient.out a) := by
    intro a ha Q hQ
    rw [hs, Set.Finite.mem_toFinset] at ha
    obtain ⟨x, hx, hdiv⟩ := ha
    refine ord_dvd_of_mk_eq Q ?_ (hdiv Q hQ)
    rw [hx]
    exact (QuotientGroup.out_eq' a).symm
  have hfib : ∀ c ∈ s.image v, (s.filter fun a => v a = c).card ≤
      (powerClassSet p K ∅).ncard := by
    intro c hc
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hc
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun a => a₀⁻¹ * a) ?_ ?_ (powerClassSet_finite ∅)
    · intro a ha
      rw [Finset.coe_filter] at ha
      obtain ⟨has, hva⟩ := ha
      refine ⟨(Quotient.out a₀)⁻¹ * Quotient.out a, ?_, fun Q _ => ?_⟩
      · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq',
          QuotientGroup.out_eq']
      · rw [ord_mul', ← zpow_neg_one, ord_zpow']
        by_cases hQ : Q ∈ T
        · have e := congrFun hva ⟨Q, hQ⟩
          simp only [v] at e
          have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e.symm
          simpa [sub_eq_add_neg, add_comm] using this
        · exact dvd_add (dvd_mul_of_dvd_right (hmem a₀ ha₀ Q hQ) _) (hmem a has Q hQ)
    · intro a _ a' _ h
      simpa using congrArg (a₀ * ·) h
  have h1 := Finset.card_le_mul_card_image s _ hfib
  have h2 : (s.image v).card ≤ p ^ T.card := by
    refine (Finset.card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

variable {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]

theorem encard_unramified_le (hμ : ∃ ζ : K, IsPrimitiveRoot ζ p) (T : Finset (PrimeIdeal K)) :
    {ψ : PChar p K L | ∀ Q : PrimeIdeal K, Q ∉ T →
      ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), ψ.1 g = 1}.encard ≤
    ((powerClassSet p K T).ncard : ℕ∞) := by
  have hpos := (Fact.out : p.Prime).pos
  obtain ⟨ζK, hζK⟩ := hμ
  set ζ := algebraMap K L ζK with hζdef
  have hζ : IsPrimitiveRoot ζ p := hζK.map_of_injective (algebraMap K L).injective
  have hζbot : ζ ∈ (⊥ : IntermediateField K L) := IntermediateField.algebraMap_mem _ ζK
  have hall : ∀ σ : Gal(L/K), σ ∈ (⊥ : IntermediateField K L).fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact σ.commutes c
  choose r hr0 hrK hσr using fun ψ : PChar p K L => exists_kummer_root ψ ⊥ ζ hζ hζbot
  choose b hb using fun ψ : PChar p K L => IntermediateField.mem_bot.mp (hrK ψ)
  have hb0 : ∀ ψ, b ψ ≠ 0 := by
    intro ψ h
    have := hb ψ
    rw [h, map_zero] at this
    exact hr0 ψ (pow_eq_zero_iff hpos.ne' |>.mp this.symm)
  let β : PChar p K L → Kˣ := fun ψ => Units.mk0 (b ψ) (hb0 ψ)
  have hβL : ∀ ψ, algebraMap K L (β ψ).val = r ψ ^ p := hb
  rw [(powerClassSet_finite (p := p) T).cast_ncard_eq]
  refine Set.encard_le_encard_of_injOn (f := fun ψ => QuotientGroup.mk (β ψ)) ?_ ?_
  · intro ψ hψ
    refine ⟨β ψ, rfl, fun Q hQ => ?_⟩
    obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) Q
    refine B0198.RamifiedCharacters.inertia_divisibility K L Q _ hP hlies p hpos (β ψ) (r ψ)
      (hβL ψ).symm fun g hg => ?_
    have e := hσr ψ g (hall g)
    rw [hψ Q hQ g hg] at e
    simpa using e
  · intro ψ₁ _ ψ₂ _ he
    obtain ⟨γ, hγ⟩ := QuotientGroup.eq.mp he
    apply Subtype.ext
    refine MonoidHom.ext fun σ => ?_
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
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hup
      rw [← hk, hζdef, ← map_pow]
      exact σ.commutes _
    have e : σ u = ζ ^ (Multiplicative.toAdd (ψ₂.1 σ)).val /
        ζ ^ (Multiplicative.toAdd (ψ₁.1 σ)).val * u := by
      rw [hu, map_div₀, map_mul, hσr ψ₁ σ (hall σ), hσr ψ₂ σ (hall σ), σ.commutes]
      ring
    rw [hσu] at e
    have hz0 := pow_ne_zero (Multiplicative.toAdd (ψ₁.1 σ)).val
      (hζ.ne_zero (Fact.out : p.Prime).ne_zero)
    have h1 : ζ ^ (Multiplicative.toAdd (ψ₂.1 σ)).val /
        ζ ^ (Multiplicative.toAdd (ψ₁.1 σ)).val = 1 :=
      mul_right_cancel₀ hu0 (e.symm.trans (one_mul u).symm)
    rw [div_eq_one_iff_eq hz0] at h1
    have hij := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1
    exact (congrArg Multiplicative.ofAdd (ZMod.val_injective p hij)).symm

end B0199.Moment.Arith
