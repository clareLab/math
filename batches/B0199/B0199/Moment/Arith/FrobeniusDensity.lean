module

public import B0199.Moment.Arith.FrobeniusCharacters
public import B0199.Moment.Arith.Ramification
public import B0198.Arithmetic.Mertens

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]
  [IsAlgClosure T L]

omit [Fact p.Prime] in
theorem splitsCompletely_of_decomposition_le (K : IntermediateField T L) [FiniteDimensional T K]
    [IsGalois T K] [NumberField K] (w : PrimeIdeal T)
    (hD : ∀ g ∈ decomposition L (.inl w), g ∈ K.fixingSubgroup) : splitsCompletely K w := by
  classical
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed T, Algebra.IsAlgebraic.tower_top (K := T) K⟩
  have : Normal T L := IsAlgClosure.normal T L
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  set P := primeAbove L w with hPdef
  let Q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot _)⟩
  have hPQ : P.LiesOver Q.asIdeal := ⟨rfl⟩
  have hQw : Q.asIdeal.LiesOver w.asIdeal := Ideal.LiesOver.tower_bot P Q.asIdeal w.asIdeal
  have hQp : Q.asIdeal.IsPrime := Q.isPrime
  have hstab : ∀ σ ∈ MulAction.stabilizer Gal(K/T) Q.asIdeal, σ = 1 := by
    intro σ hσ
    have hσQ : σ • Q.asIdeal = Q.asIdeal := MulAction.mem_stabilizer_iff.mp hσ
    let τ : Gal(L/T) := σ.liftNormal L
    have hτK : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x) :=
      AlgEquiv.liftNormal_commutes σ L
    have hτinv : ∀ x : K, τ⁻¹ (algebraMap K L x) = algebraMap K L (σ⁻¹ x) := by
      intro x
      have h := hτK (σ⁻¹ x)
      rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at h
      rw [← h]
      exact τ.symm_apply_apply _
    have hover : (τ • P).LiesOver Q.asIdeal := by
      constructor
      ext y
      have e : τ⁻¹ • algebraMap (𝓞 K) (𝓞 L) y = algebraMap (𝓞 K) (𝓞 L) (σ⁻¹ • y) := by
        apply RingOfIntegers.ext
        change τ⁻¹ ((algebraMap (𝓞 K) (𝓞 L) y : 𝓞 L) : L) =
          ((algebraMap (𝓞 K) (𝓞 L) (σ⁻¹ • y) : 𝓞 L) : L)
        rw [coe_algebraMap_ringOfIntegers, coe_algebraMap_ringOfIntegers, hτinv]
        rfl
      have h1 : y ∈ σ • Q.asIdeal ↔ σ⁻¹ • y ∈ Q.asIdeal :=
        Ideal.mem_pointwise_smul_iff_inv_smul_mem
      have h2 : algebraMap (𝓞 K) (𝓞 L) y ∈ τ • P ↔ τ⁻¹ • algebraMap (𝓞 K) (𝓞 L) y ∈ P :=
        Ideal.mem_pointwise_smul_iff_inv_smul_mem
      rw [hσQ] at h1
      show y ∈ Q.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L) y ∈ τ • P
      rw [h2, e, h1]
      exact Ideal.mem_of_liesOver P Q.asIdeal _
    obtain ⟨ρ, hρ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy K L Q P (τ • P) hP hPQ
      inferInstance hover
    let ρT : Gal(L/T) := ρ.restrictScalars T
    have hsmul : ∀ I : Ideal (𝓞 L), ρT • I = ρ • I := fun _ => rfl
    have hg : ρT⁻¹ * τ ∈ decomposition L (.inl w) := by
      show _ ∈ MulAction.stabilizer Gal(L/T) P
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hρ, ← hsmul, inv_smul_smul]
    have hρK : ρT ∈ K.fixingSubgroup := (K.fixingSubgroupEquiv.symm ρ).2
    have hτK' : τ ∈ K.fixingSubgroup := by
      have h := mul_mem hρK (hD _ hg)
      rwa [mul_inv_cancel_left] at h
    apply AlgEquiv.ext
    intro x
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτK' (algebraMap K L x) x.2
    rw [hτK] at h
    exact (algebraMap K L).injective h
  have e := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(K/T) Q.asIdeal)
  rw [Nat.card_prod, Algebra.IsInvariant.orbit_eq_primesOver (𝓞 T) (𝓞 K) Gal(K/T) w.asIdeal
    Q.asIdeal, Nat.card_coe_set_eq, IsGalois.card_aut_eq_finrank] at e
  have h1 : Nat.card (MulAction.stabilizer Gal(K/T) Q.asIdeal) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hstab a a.2).trans (hstab b b.2).symm)⟩, ⟨1⟩⟩
  rw [h1, mul_one] at e
  exact e

theorem exists_frobenius_ne {ζ : T} (hζ : IsPrimitiveRoot ζ p) (χ : PChar p T L)
    (hχ1 : χ.1 ≠ 1) (Z : Finset (PrimeIdeal T))
    (hZ : ∀ w : PrimeIdeal T, (p : 𝓞 T) ∈ w.asIdeal → w ∈ Z)
    (hχ : ∀ w, w ∉ Z → ∀ g ∈ (primeAbove L w).inertia Gal(L/T), χ.1 g = 1)
    (φ : PrimeIdeal T → Gal(L/T)) (hφ : ∀ w, IsFrobenius L w (primeAbove L w) (φ w)) :
    ∃ w, w ∉ Z ∧ χ.1 (φ w) ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  let N : Subgroup Gal(L/T) := χ.1.ker
  have hN : IsOpen (N : Set Gal(L/T)) := by
    have h := χ.2.isOpen_fiber 1
    convert h using 1
    ext g
    exact MonoidHom.mem_ker
  let K := fixedField N
  have : FiniteDimensional T K := finiteDimensional_fixedField_of_isOpen N hN
  have : IsGalois T K := isGalois_fixedField_of_isOpen N hN
  have : NumberField K := NumberField.of_module_finite T K
  have hfix : K.fixingSubgroup = N := fixingSubgroup_fixedField_of_isOpen N hN
  have hsplit : ∀ w, w ∉ Z → splitsCompletely K w := fun w hw =>
    splitsCompletely_of_decomposition_le K w (fun g hg => by
      rw [hfix]
      exact character_trivial_on_decomposition hζ χ w (fun h => hw (hZ w h)) (hχ w hw) (φ w)
        (hφ w) (hcon w hw) g hg)
  have h2 : 2 ≤ Module.finrank T K := by
    by_contra h
    have hpos : 0 < Module.finrank T K := Module.finrank_pos
    have h1 : Module.finrank T K = 1 := by omega
    have hK : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    apply hχ1
    ext g
    have hg : g ∈ N := by
      rw [← hfix, hK, IntermediateField.fixingSubgroup_bot]
      exact Subgroup.mem_top g
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hg)
  obtain ⟨C₁, hC₁, hs⟩ := splitReciprocals T K
  obtain ⟨C₂, hC₂, hm⟩ := mertens T
  set D := ∑ q ∈ Z, (primeNorm q)⁻¹ with hD
  have hle : ∀ Y, reciprocalSum (fun _ : PrimeIdeal T => True) Y ≤
      reciprocalSum (K := T) (splitsCompletely K) Y + D := by
    intro Y
    have hR : reciprocalSum (fun _ : PrimeIdeal T => True) Y =
        ∑ q ∈ primesUpTo T Y, (primeNorm q)⁻¹ := by
      unfold reciprocalSum
      congr 1
      ext q
      simp
    rw [hR]
    unfold reciprocalSum
    set s := (primesUpTo T Y).filter (splitsCompletely K)
    have hnn : ∀ q : PrimeIdeal T, 0 ≤ (primeNorm q)⁻¹ := fun q =>
      inv_nonneg.mpr (primeNorm_pos q).le
    have hsub : primesUpTo T Y ⊆ s ∪ Z := by
      intro q hq
      by_cases hqZ : q ∈ Z
      · exact mem_union_right _ hqZ
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, hsplit q hqZ⟩)
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hnn q)
    have h2 := sum_union_inter (s₁ := s) (s₂ := Z) (f := fun q => (primeNorm q)⁻¹)
    have h3 : 0 ≤ ∑ q ∈ s ∩ Z, (primeNorm q)⁻¹ := sum_nonneg fun q _ => hnn q
    linarith
  set t := 2 * (C₁ + C₂ + |D|) + 1 with ht
  have ht1 : 1 ≤ t := by linarith [abs_nonneg D]
  set Y := Real.exp (Real.exp t) with hY
  have hY3 : 3 ≤ Y := by
    have a1 := Real.add_one_le_exp t
    have a2 := Real.add_one_le_exp (Real.exp t)
    linarith
  have hll : Real.log (Real.log Y) = t := by rw [hY, Real.log_exp, Real.log_exp]
  have e1 := (abs_le.mp (hs Y hY3)).2
  have e2 := (abs_le.mp (hm Y hY3)).1
  have e3 := hle Y
  rw [hll] at e1 e2
  have ht0 : 0 ≤ t := by linarith
  have e4 : t / Module.finrank T K ≤ t / 2 :=
    div_le_div_of_nonneg_left ht0 (by norm_num) (by exact_mod_cast h2)
  have e5 : D ≤ |D| := le_abs_self D
  have e6 : C₁ ≤ |C₁| := le_abs_self C₁
  linarith [le_abs_self C₂, abs_nonneg C₁]

end B0199.Moment.Arith
