module

public import B0199.Moment.Arith.PowerCharacters
public import B0199.Moment.Arith.FrobeniusDensity
public import B0199.Moment.Arith.RayRectangle

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]
  [IsAlgClosure T L]

theorem character_frobenius_eq (ψ : Gal(L/T) →* Multiplicative (ZMod p)) (w : PrimeIdeal T)
    (hψ : ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver w.asIdeal →
      ∀ g ∈ P.inertia Gal(L/T), ψ g = 1)
    (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hlP : P.LiesOver w.asIdeal) (φ₁ φ₂ : Gal(L/T))
    (h₁ : IsFrobenius L w P φ₁) (h₂ : IsFrobenius L w (primeAbove L w) φ₂) : ψ φ₁ = ψ φ₂ := by
  obtain ⟨hP0, hl0⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy T L w (primeAbove L w) P
    hP0 hl0 hP hlP
  have hφ : IsFrobenius L w (primeAbove L w) (σ⁻¹ * φ₁ * σ) := by
    intro x
    have e1 : σ⁻¹ • (φ₁ • σ • x) = (σ⁻¹ * φ₁ * σ) • x := by rw [mul_smul, mul_smul]
    have e2 : σ⁻¹ • (σ • x) ^ Nat.card (𝓞 T ⧸ w.asIdeal) = x ^ Nat.card (𝓞 T ⧸ w.asIdeal) := by
      rw [smul_pow', inv_smul_smul]
    rw [← e1, ← e2, ← smul_sub, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]
    exact h₁ (σ • x)
  have hD : φ₂ ∈ decomposition L (.inl w) := frobenius_mem_decomposition L w φ₂ h₂
  have hst : φ₂⁻¹ • primeAbove L w = primeAbove L w := by
    rw [inv_smul_eq_iff]
    exact (MulAction.mem_stabilizer_iff.mp hD).symm
  have hin : φ₂⁻¹ * (σ⁻¹ * φ₁ * σ) ∈ (primeAbove L w).inertia Gal(L/T) := by
    rw [Ideal.mem_inertia]
    intro x
    have h3 := Ideal.sub_mem _ (hφ x) (h₂ x)
    rw [sub_sub_sub_cancel_right] at h3
    have e : (φ₂⁻¹ * (σ⁻¹ * φ₁ * σ)) • x - x = φ₂⁻¹ • ((σ⁻¹ * φ₁ * σ) • x - φ₂ • x) := by
      rw [smul_sub, mul_smul, inv_smul_smul]
    rw [e, ← hst, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_inv_smul]
    exact h3
  have h4 := hψ _ hP0 hl0 _ hin
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, mul_comm (ψ σ)⁻¹ (ψ φ₁),
    inv_mul_cancel_right, inv_mul_eq_one] at h4
  exact h4.symm

theorem galoisRectangleP : GaloisRectangleP := by
  intro p _ hp2 hin n c hc
  obtain ⟨K₀, hK₀, hR⟩ := rayRectangle n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro T L _ _ _ _ _ hn ⟨ζ, hζ⟩ A B C₀ hA hB hC₀ r ψ Z hψc hZ hψ hnorm hdist s P φ hsP hsZ
    hsB hr hs u v hu hv
  classical
  have hφ' : ∀ w : PrimeIdeal T, ∃ φ' : Gal(L/T), IsFrobenius L w (primeAbove L w) φ' :=
    fun w => B0198.RamifiedCharacters.absolute_frobenius T L w _
      (B0198.RamifiedCharacters.primeAbove_spec w).1
      (B0198.RamifiedCharacters.primeAbove_spec w).2
  choose φ' hφ' using hφ'
  have hψ' : ∀ i w, w ∉ Z i → ∀ g ∈ (primeAbove L w).inertia Gal(L/T), ψ i g = 1 :=
    fun i w hw g hg => hψ i w hw _ (B0198.RamifiedCharacters.primeAbove_spec w).1
      (B0198.RamifiedCharacters.primeAbove_spec w).2 g hg
  have hχ : ∀ i, ∃ χ : RayCharacter T, χ.modulus.val = rayModulusP p (Z i) ∧
      ∀ w, w ∉ Z i → χ.value w.asIdeal = charValue p (ψ i (φ' w)) := fun i =>
    exists_powerRayCharacter hp2 hin hζ (ψ i) (hψc i) (Z i) (hZ i) (hψ' i) φ' hφ'
  choose χ hχm hχv using hχ
  have hval : ∀ i, ∀ w ∈ s, (χ i).value w.asIdeal = charValue p (ψ i (φ w)) := by
    intro i w hw
    obtain ⟨hPp, hPl, hPf⟩ := hsP w hw
    rw [hχv i w (hsZ w hw i), character_frobenius_eq (ψ i) w (hψ i w (hsZ w hw i)) (P w) hPp
      hPl (φ w) (φ' w) hPf (hφ' w)]
  have hD : ∀ i j, i ≠ j → (χ i).Distinct (χ j) := by
    intro i j hij
    have hlc : IsLocallyConstant fun g => ψ i g * (ψ j g)⁻¹ := (hψc i).mul (hψc j).inv
    let θ : PChar p T L := ⟨ψ i * (ψ j)⁻¹, hlc⟩
    have hθ1 : θ.1 ≠ 1 := by
      intro h
      apply hdist i j hij
      exact mul_inv_eq_one.mp h
    obtain ⟨w, hw, hθw⟩ := exists_frobenius_ne hζ θ hθ1 (Z i ∪ Z j)
      (fun w h => mem_union_left _ (hZ i w h))
      (fun w hw g hg => by
        rw [mem_union, not_or] at hw
        change ψ i g * (ψ j g)⁻¹ = 1
        rw [hψ' i w hw.1 g hg, hψ' j w hw.2 g hg, inv_one, mul_one])
      φ' hφ'
    rw [mem_union, not_or] at hw
    refine ⟨primeIntegral w, ?_, ?_, ?_⟩
    · rw [hχm]
      exact isCoprime_rayModulusP hw.1
    · rw [hχm]
      exact isCoprime_rayModulusP hw.2
    · change (χ i).value w.asIdeal ≠ (χ j).value w.asIdeal
      rw [hχv i w hw.1, hχv j w hw.2]
      intro h
      apply hθw
      change ψ i (φ' w) * (ψ j (φ' w))⁻¹ = 1
      rw [charValue_injective p h, mul_inv_cancel]
  have he := primeIntegral_injective (T := T)
  let v' : IntegralIdeal T → ℂ := fun I =>
    if h : ∃ w, primeIntegral w = I then v h.choose else 0
  have hv' : ∀ w, v' (primeIntegral w) = v w := fun w => by
    have h : ∃ w', primeIntegral w' = primeIntegral w := ⟨w, rfl⟩
    simp only [v', h, ↓reduceDIte]
    exact congrArg v (he h.choose_spec)
  have hsum : ∑ i, ∑ w ∈ s, u i * v w * charValue p (ψ i (φ w)) =
      ∑ i, ∑ I ∈ s.image primeIntegral, u i * v' I * (χ i).value I.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => he h)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hv', ← hval i w hw]
    rfl
  rw [hsum]
  refine hR T hn A B C₀ (by linarith) (by linarith) (by linarith) r (s.image primeIntegral) χ u v'
    hr ?_ ?_ ?_ hD hu ?_
  · rw [Finset.card_image_of_injective _ he]
    exact hs
  · intro I hI
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hI
    exact hsB w hw
  · intro i
    change (Ideal.absNorm (χ i).modulus.val : ℝ) ≤ _
    rw [hχm]
    exact hnorm i
  · intro I hI
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hI
    rw [hv']
    exact hv w hw

theorem galoisRectangleConditional : GaloisRectangleConditional := fun _ _ => galoisRectangleP

end B0199.Moment.Arith
