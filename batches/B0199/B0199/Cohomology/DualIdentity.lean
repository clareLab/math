module

public import B0199.Cohomology.SelmerFinite
public import B0199.Pieces.Integral

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)
  [NumberField F] [IsAlgClosure F L]

open scoped Classical in
theorem finrank_rationalSelmer_add_eq_of_local (hGW : GreenbergWilesFormula)
    (hLE : LocalEulerCharacteristicFormula) (hUO : UnramifiedOrthogonalFormula) (hp : p ≠ 2)
    {S S₀ : Finset (PrimeIdeal F)} (hS₀ : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S₀)
    (hS₀S : S₀ ⊆ S)
    (hunσ : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hunτ : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), τ.toFun g = 1)
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v))))
    (R' : ∀ v : Place F, Submodule ℚ_[p] (H1P p (τ.restrictTo (decomposition L v))))
    (hRσ : ∀ q ∉ S₀, R (.inl q) = ⊥) (hRτ : ∀ q ∉ S₀, R' (.inl q) = ⊥)
    (hfixσ : ∀ (q : PrimeIdeal F) x,
      (∀ g : decomposition L (.inl q), σ.toFun (g : Gal(L/F)) x = x) → x = 0)
    (hfixτ : ∀ (q : PrimeIdeal F) x,
      (∀ g : decomposition L (.inl q), τ.toFun (g : Gal(L/F)) x = x) → x = 0)
    (c : InfinitePlace F → Gal(L/F))
    (hc : ∀ v, c v ∈ decomposition L (.inr v) ∧ c v * c v = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c v)
    (hdual : ∃ κ : ℕ, ∀ n, ∀ q ∈ S₀,
      (∀ c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
          (levelPairing hσ hτ hP n) (.inl q) (propagated hσ n _ (R (.inl q))),
        p ^ κ • c ∈ propagated hτ n _ (R' (.inl q))) ∧
      ∀ c ∈ propagated hτ n _ (R' (.inl q)),
        p ^ κ • c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
          (levelPairing hσ hτ hP n) (.inl q) (propagated hσ n _ (R (.inl q)))) :
    FiniteDimensional ℚ_[p] (rationalSelmer σ R) ∧ FiniteDimensional ℚ_[p] (rationalSelmer τ R') ∧
    Module.finrank ℚ_[p] (rationalSelmer σ R) +
        ∑ v, Module.finrank ℚ_[p] (LinearMap.ker (σ.toFun (c v) - LinearMap.id)) =
      Module.finrank ℚ_[p] (rationalSelmer τ R') + ∑ q ∈ S₀, Module.finrank ℚ_[p] (R (.inl q)) := by
  have : ∀ v : Place F, CompactSpace (decomposition L v) := compactSpace_decomposition
  have hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S := fun q hq => hS₀S (hS₀ q hq)
  have hpq : ∀ q, q ∉ S₀ → (p : 𝓞 F) ∉ q.asIdeal := fun q hq h => hq (hS₀ q h)
  have hRσ' : ∀ q ∉ S, R (.inl q) = ⊥ := fun q hq => hRσ q fun h => hq (hS₀S h)
  have hRτ' : ∀ q ∉ S, R' (.inl q) = ⊥ := fun q hq => hRτ q fun h => hq (hS₀S h)
  obtain ⟨q₀, -⟩ := exists_prime_above (p := p) (F := F)
  have hinvσ : ∀ x, (∀ g, σ.toFun g x = x) → x = 0 := fun x hx => hfixσ q₀ x fun g => hx g
  have hinvτ : ∀ x, (∀ g, τ.toFun g x = x) → x = 0 := fun x hx => hfixτ q₀ x fun g => hx g
  have hfinσ : ∀ n, (levelSelmer hσ S R n).Finite := fun n =>
    (greenbergWiles_levels hσ hτ hP (R := R) hGW hS hunσ n).1
  have hfinτ : ∀ n, (levelSelmer hτ S R' n).Finite := fun n =>
    (greenbergWiles_levels hτ hσ hP.flip (R := R') hGW hS hunτ n).1
  have hFDσ := finiteDimensional_rationalSelmer hσ hunσ hRσ' hinvσ hfinσ
  have hFDτ := finiteDimensional_rationalSelmer hτ hunτ hRτ' hinvτ hfinτ
  have hF6 : ∀ n, ∀ q ∉ S, (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
      (levelPairing hσ hτ hP n) (.inl q) ((levelModule σ hσ n).unramifiedClasses q) =
        (levelModule τ hτ n).unramifiedClasses q := by
    intro n q hq
    refine hUO p F L n _ _ (levelPairing hσ hτ hP n) (levelPairing_smul hσ hτ hP n)
      (levelPairing_left_perfect hσ hτ hP n) (levelPairing_right_perfect hσ hτ hP n) q
      (hpq q fun h => hq (hS₀S h)) (fun g hg x => ?_) (fun g hg y => ?_)
    · change σ.levelMatrix n g *ᵥ x = x
      rw [levelMatrix_eq_one_of_eq_one (hunσ q hq g hg)]
      exact Matrix.one_mulVec _
    · change τ.levelMatrix n g *ᵥ y = y
      rw [levelMatrix_eq_one_of_eq_one (hunτ q hq g hg)]
      exact Matrix.one_mulVec _
  obtain ⟨κ₁, hκ₁⟩ := hdual
  have hq' : ∀ q, q ∉ S₀ → ∃ κ : ℕ, ∀ n,
      ∀ c : (levelModule τ hτ n).H1 (decomposition L (.inl q)), p ^ κ • c = 0 :=
    fun q hq => exists_pow_nsmul_localH1_eq_zero hτ hσ hP.flip hLE (hpq q hq) (hfixτ q) (hfixσ q)
  choose! κq hκq using hq'
  have hdual' : ∃ κ : ℕ, ∀ n, ∀ q ∈ S,
      (∀ c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q),
        p ^ κ • c ∈ levelConditions hτ S R' n (.inl q)) ∧
      ∀ c ∈ levelConditions hτ S R' n (.inl q),
        p ^ κ • c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q) := by
    refine ⟨κ₁ + ∑ q ∈ S, κq q, fun n q hqS => ?_⟩
    have hlσ : levelConditions hσ S R n (.inl q) = propagated hσ n _ (R (.inl q)) := by
      simp only [levelConditions, hqS, ↓reduceIte]
    have hlτ : levelConditions hτ S R' n (.inl q) = propagated hτ n _ (R' (.inl q)) := by
      simp only [levelConditions, hqS, ↓reduceIte]
    by_cases hqb : q ∈ S₀
    · obtain ⟨h1, h2⟩ := hκ₁ n q hqb
      have e : ∀ c : (levelModule τ hτ n).H1 (decomposition L (.inl q)),
          p ^ (κ₁ + ∑ q ∈ S, κq q) • c = p ^ (∑ q ∈ S, κq q) • (p ^ κ₁ • c) := fun c => by
        rw [← mul_nsmul, ← pow_add, add_comm]
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [hlτ, e]
        refine AddSubgroup.nsmul_mem _ (h1 c ?_) _
        change c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
          (levelPairing hσ hτ hP n) (.inl q) (levelConditions hσ S R n (.inl q)) at hc
        rwa [hlσ] at hc
      · rw [hlτ] at hc
        rw [e]
        refine AddSubgroup.nsmul_mem _ ?_ _
        change p ^ κ₁ • c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
          (levelPairing hσ hτ hP n) (.inl q) (levelConditions hσ S R n (.inl q))
        rw [hlσ]
        exact h2 c hc
    · have hle : κq q ≤ κ₁ + ∑ q ∈ S, κq q :=
        le_add_left (Finset.single_le_sum (fun q _ => Nat.zero_le (κq q)) hqS)
      have h0 : ∀ c : (levelModule τ hτ n).H1 (decomposition L (.inl q)),
          p ^ (κ₁ + ∑ q ∈ S, κq q) • c = 0 := fun c => by
        rw [← Nat.sub_add_cancel hle, pow_add, mul_comm, mul_nsmul, hκq q hqb n c, nsmul_zero]
      exact ⟨fun c _ => (h0 c).symm ▸ zero_mem _, fun c _ => (h0 c).symm ▸ zero_mem _⟩
  have hfrobσ : ∀ q ∉ S, ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0 :=
    fun q hq z _ => localH1_eq_zero hσ hτ hP hLE (hpq q fun h => hq (hS₀S h)) (hfixσ q)
      (hfixτ q) z
  have hfrobτ : ∀ q ∉ S, ∀ z : cocyclesP p (τ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (τ.restrictTo (decomposition L (.inl q)))) = 0 :=
    fun q hq z _ => localH1_eq_zero hτ hσ hP.flip hLE (hpq q fun h => hq (hS₀S h)) (hfixτ q)
      (hfixσ q) z
  have key := finrank_rationalSelmer_add_eq hσ hτ hP hGW hp hS hunσ hunτ R R' hRσ' hRτ' hinvσ
    hinvτ (fun q _ => hfixσ q) (fun q _ => hfixτ q)
    (fun q _ => finiteDimensional_localH1 hσ hτ hP hLE q (hfixσ q) (hfixτ q) _)
    (fun q _ => finiteDimensional_localH1 hτ hσ hP.flip hLE q (hfixτ q) (hfixσ q) _) c hc
    hfrobσ hfrobτ hF6 hdual'
  refine ⟨hFDσ, hFDτ, ?_⟩
  rw [key, Finset.sum_subset hS₀S fun q _ hq => by rw [hRσ q hq, finrank_bot]]

end B0199.Cyclic
