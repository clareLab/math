module

public import Mathlib.FieldTheory.Finite.GaloisField
public import B0169.AdaptedBasis
public import B0169.LinearRank
public import B0169.SecondSyzygies
public import B0169.OrderFiveExpansion
public import B0169.OrderFivePartitionRank
public import B0169.Regularisation
public import B0169.QuadricsRegular
public import B0169.QuadricsRegularOfDimension

@[expose] public section

namespace B0169

open Module Finset Function B0055 B0055.Statements B0169.FixedLength

section

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

def symmetricForms (B : Submodule F (W →ₗ[F] W →ₗ[F] F)) : Submodule F (W →ₗ[F] W →ₗ[F] F) where
  carrier := {β | β ∈ B ∧ β.flip = β}
  zero_mem' := ⟨B.zero_mem, LinearMap.ext fun _ => LinearMap.ext fun _ => rfl⟩
  add_mem' := by
    rintro β γ ⟨hβ, hβ'⟩ ⟨hγ, hγ'⟩
    refine ⟨B.add_mem hβ hγ, LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    have e₁ := LinearMap.congr_fun₂ hβ' x y
    have e₂ := LinearMap.congr_fun₂ hγ' x y
    simp only [LinearMap.flip_apply] at e₁ e₂
    simp only [LinearMap.flip_apply, LinearMap.add_apply, e₁, e₂]
  smul_mem' := by
    rintro c β ⟨hβ, hβ'⟩
    refine ⟨B.smul_mem c hβ, LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    have e₁ := LinearMap.congr_fun₂ hβ' x y
    simp only [LinearMap.flip_apply] at e₁
    simp only [LinearMap.flip_apply, LinearMap.smul_apply, e₁]

def alternatingForms (B : Submodule F (W →ₗ[F] W →ₗ[F] F)) :
    Submodule F (W →ₗ[F] W →ₗ[F] F) where
  carrier := {β | β ∈ symmetricForms B ∧ ∀ x, β x x = 0}
  zero_mem' := ⟨(symmetricForms B).zero_mem, fun _ => rfl⟩
  add_mem' := by
    rintro β γ ⟨hβ, hβ'⟩ ⟨hγ, hγ'⟩
    exact ⟨(symmetricForms B).add_mem hβ hγ, fun x => by simp [hβ' x, hγ' x]⟩
  smul_mem' := by
    rintro c β ⟨hβ, hβ'⟩
    exact ⟨(symmetricForms B).smul_mem c hβ, fun x => by simp [hβ' x]⟩

theorem mem_symmetricForms {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {β : W →ₗ[F] W →ₗ[F] F} :
    β ∈ symmetricForms B ↔ β ∈ B ∧ β.flip = β :=
  Iff.rfl

theorem mem_alternatingForms {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {β : W →ₗ[F] W →ₗ[F] F} :
    β ∈ alternatingForms B ↔ β ∈ symmetricForms B ∧ ∀ x, β x x = 0 :=
  Iff.rfl

end

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

theorem hasSymmetrisedProducts_of_pairExpansion
    {B : Submodule (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)} {L b : ℕ}
    {β : Fin b → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    (hB : HasSlopeGT B L) (hL : 2 ≤ L) (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent (ZMod p) β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → ZMod p, γ = ∑ i, c i • β i) (hfree : FreeCoordinates β)
    (τ : Fin b → Fin b → ZMod p) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {s a : ℕ}
    (has : a ≤ s) (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (hsym : ∀ c : Fin b → ZMod p, (∑ i, c i • β i).flip = ∑ i, c i • β i →
      ∃ c' : Fin b → ZMod p, (∀ j : Fin b, s ≤ j.val → c' j = 0) ∧
        ∑ i, c i • β i = ∑ i, c' i • β i)
    (hβa : ∀ i : Fin b, i.val < a → ∀ x, β i x x = 0)
    (halt : ∀ c : Fin b → ZMod p, (∑ i, c i • β i).flip = ∑ i, c i • β i →
      (∀ x, (∑ i, c i • β i) x x = 0) →
      ∃ c' : Fin b → ZMod p, (∀ j : Fin b, a ≤ j.val → c' j = 0) ∧
        ∑ i, c i • β i = ∑ i, c' i • β i)
    {G : Fin 10 → Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p}
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p) (hT : ∀ h, T h = pairExpansion β G h)
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasSymmetrisedProducts T (5 * b) := by
  have hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h :=
    fun σ h => by rw [← hT, ← hT, hTs]
  obtain ⟨C, hC, hCs, hGC⟩ :=
    exists_symmetric_lifts hB hL hflip hβB hβ hspan hfree τ hτ hβs hsym hG
  have hdiag : ∀ {C' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p}
      {ν : Fin b → Fin b → Dual (ZMod p) V}, (∀ h, pairExpansion β G h =
        pairExpansion β (fun _ => C') h + matchingExpansion β (fun _ => ν) h) →
      p = 2 → IsClassical p T → ∀ x y₀ y₁ y₂ : V,
        pairExpansion β (fun _ => C') ![x, x, y₀, y₁, y₂] +
          matchingExpansion β (fun _ => ν) ![x, x, y₀, y₁, y₂] = 0 := by
    intro C' ν hCν hp2 hTc x y₀ y₁ y₂
    rw [← hCν, ← hT]
    refine hTc {0, 1} _ (by rw [hp2]; decide) ?_
    intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
  by_cases hc : p = 2 ∧ IsClassical p T
  · obtain ⟨ν, hν, -, hGν⟩ := exists_remainder hfree τ hτ hβ hβs hsym hG C hC hCs hGC
    have hmem : ∀ i : Fin b, a ≤ i.val → C i ∈ LinearMap.range (pairSum β) :=
      lift_mem_of_classical (two_eq_zero_of_eq_two hc.1) hβ hβs halt C hCs ν hν
        (hdiag hGν hc.1 hc.2)
    let C' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p := fun i => if i.val < a then C i else 0
    have hC' : ∀ i ρ, permAction (ZMod p) V 3 ρ (C' i) = C' i := fun i ρ => by
      by_cases hi : i.val < a
      · simp only [C', hi, ↓reduceIte]
        exact hC i ρ
      · simp only [C', hi, ↓reduceIte, map_zero]
    have hC'a : ∀ i : Fin b, a ≤ i.val → C' i = 0 := fun i hi => by
      simp [C', not_lt.2 hi]
    have hC's : ∀ i : Fin b, s ≤ i.val → C' i = 0 := fun i hi => hC'a i (has.trans hi)
    have hGC' : ∀ j i, G j i - C' i ∈ LinearMap.range (pairSum β) := fun j i => by
      by_cases hi : i.val < a
      · simp only [C', hi, ↓reduceIte]
        exact hGC j i
      · have e : G j i - C' i = (G j i - C i) + C i := by simp [C', hi]
        rw [e]
        exact add_mem (hGC j i) (hmem i (not_lt.1 hi))
    obtain ⟨ν', hν', hν's, hGν'⟩ :=
      exists_remainder hfree τ hτ hβ hβs hsym hG C' hC' hC's hGC'
    refine hasSymmetrisedProducts_of_expansion β hβs C' hC' hC's ν' hν' hν's T
      (fun h => (hT h).trans (hGν' h)) fun hp2 hTc i x z hx => ?_
    exact diagonal_eq_zero_of_classical (two_eq_zero_of_eq_two hp2) hB hL hβB hβ hβa C' hC'a ν'
      hν' (fun k l hk => hν's k l (Or.inl hk)) (hdiag hGν' hp2 hTc) i x hx z
  · obtain ⟨ν, hν, hνs, hGν⟩ := exists_remainder hfree τ hτ hβ hβs hsym hG C hC hCs hGC
    exact hasSymmetrisedProducts_of_expansion β hβs C hC hCs ν hν hνs T
      (fun h => (hT h).trans (hGν h)) fun hp2 hTc => absurd ⟨hp2, hTc⟩ hc

theorem hasSymmetrisedProducts_of_slope (hfree : FreeCoordinatesOfSlope)
    {B : Submodule (ZMod p) (V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)} (hB : HasSlopeGT B 1280)
    (hflip : IsFlipStable B) {n : ℕ} (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hF : ∀ t, F t ∈ B) (J : Fin n → Fin 10) (G : Fin n → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
      G t (h ∘ pairComplement (J t)))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasSymmetrisedProducts T (5 * finrank (ZMod p) B) := by
  have hPQ : alternatingForms B ≤ symmetricForms B := fun _ hβ => (mem_alternatingForms.1 hβ).1
  have hQR : symmetricForms B ≤ B := fun _ hβ => (mem_symmetricForms.1 hβ).1
  obtain ⟨b, s, a, β, hβB, hβ, hspan, hβQ, hQ, hβP, hP, has, -, hb⟩ :=
    exists_adapted_family (M := V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (alternatingForms B)
      (symmetricForms B) B hPQ hQR
  choose τ hτ using fun i => hspan _ (hflip _ (hβB i))
  have hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i :=
    fun i hi => (mem_symmetricForms.1 (hβQ i hi)).2
  have hβa : ∀ i : Fin b, i.val < a → ∀ x, β i x x = 0 :=
    fun i hi => (mem_alternatingForms.1 (hβP i hi)).2
  have hsum : ∀ c : Fin b → ZMod p, ∑ i, c i • β i ∈ B :=
    fun c => B.sum_mem fun i _ => B.smul_mem _ (hβB i)
  have hfr := hfree p V B b β hB hflip hβB hβ hspan
  choose cF hcF using fun t => hspan _ (hF t)
  let G' : Fin 10 → Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p :=
    fun j i => ∑ t, (if J t = j then cF t i else 0) • G t
  have hT' : ∀ h, T h = pairExpansion β G' h := by
    intro h
    have e₁ : ∀ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
        G t (h ∘ pairComplement (J t)) = ∑ j, ∑ i, β i (h (pairFirst j)) (h (pairSecond j)) *
          ((if J t = j then cF t i else 0) * G t (h ∘ pairComplement j)) := by
      intro t
      rw [Finset.sum_eq_single (J t) (fun j _ hj => sum_eq_zero fun i _ => by
        rw [ite_eq_right (fun h' => absurd h'.symm hj), zero_mul, mul_zero])
        (fun h' => absurd (mem_univ _) h'), hcF t]
      simp only [↓reduceIte, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [hT h, sum_congr rfl fun t _ => e₁ t, sum_comm]
    simp only [pairExpansion, G', _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    refine sum_comm.trans ?_
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  exact (hasSymmetrisedProducts_of_pairExpansion hB (by norm_num) hflip hβB hβ hspan hfr τ hτ has
    hβs (fun c hc => hQ _ (mem_symmetricForms.2 ⟨hsum c, hc⟩)) hβa
    (fun c hc hd => hP _ (mem_alternatingForms.2 ⟨mem_symmetricForms.2 ⟨hsum c, hc⟩, hd⟩)) T hT'
    hTs).mono (Nat.mul_le_mul_left 5 hb)

omit [FiniteDimensional (ZMod p) V] in
theorem isFlipStable_span_append {n : ℕ} (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) :
    IsFlipStable (Submodule.span (ZMod p) (Set.range (Fin.append F fun t => (F t).flip))) := by
  intro β hβ
  refine Submodule.span_induction (p := fun β _ => β.flip ∈ Submodule.span (ZMod p)
    (Set.range (Fin.append F fun t => (F t).flip))) ?_ ?_ ?_ ?_ hβ
  · rintro _ ⟨t, rfl⟩
    refine Fin.addCases (motive := fun t => (Fin.append F (fun t => (F t).flip) t).flip ∈
      Submodule.span (ZMod p) (Set.range (Fin.append F fun t => (F t).flip)))
      (fun t => ?_) (fun t => ?_) t
    · rw [Fin.append_left]
      exact Submodule.subset_span ⟨Fin.natAdd n t, by rw [Fin.append_right]⟩
    · rw [Fin.append_right, LinearMap.flip_flip]
      exact Submodule.subset_span ⟨Fin.castAdd n t, by rw [Fin.append_left]⟩
  · have e : (0 : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p).flip = 0 :=
      LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
    rw [e]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    have e : (x + y).flip = x.flip + y.flip := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
    rw [e]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have e : (c • x).flip = c • x.flip := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
    rw [e]
    exact Submodule.smul_mem _ c hx

theorem hasSymmetrisedProducts_of_pairTerms (hfree : FreeCoordinatesOfSlope) {n : ℕ}
    (F : Fin n → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (J : Fin n → Fin 10)
    (G : Fin n → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
      G t (h ∘ pairComplement (J t)))
    (hTs : ∀ (σ : Equiv.Perm (Fin 5)) h, T (h ∘ σ) = T h) :
    HasSymmetrisedProducts T (20490 * n) := by
  let B₀ := Submodule.span (ZMod p) (Set.range (Fin.append F fun t => (F t).flip))
  have hB₀ : finrank (ZMod p) B₀ ≤ n + n := by
    have h := finrank_range_le_card (R := ZMod p) (Fin.append F fun t => (F t).flip)
    rw [Fintype.card_fin] at h
    exact h
  let _ : Fintype (GaloisField p 3) := Fintype.ofFinite _
  obtain ⟨U, hU, hslope⟩ :=
    exists_hasSlopeGT (E₃ := GaloisField p 3) (GaloisField.finrank p (by norm_num)) B₀ 1280
  have hBU : finrank (ZMod p) (B₀.map (bilinComp U.subtype)) ≤ finrank (ZMod p) B₀ :=
    Submodule.finrank_map_le _ _
  have h1 := hasSymmetrisedProducts_of_slope hfree hslope
    ((isFlipStable_span_append F).map_bilinComp U.subtype) (fun t => bilinComp U.subtype (F t))
    (fun t => Submodule.mem_map_of_mem (Submodule.subset_span ⟨Fin.castAdd n t,
      by rw [Fin.append_left]⟩)) J (fun t => (G t).compLinearMap fun _ => U.subtype)
    (T.compLinearMap fun _ => U.subtype) (fun h => hT fun j => (h j : V))
    (fun σ h => hTs σ fun j => (h j : V))
  exact (HasSymmetrisedProducts.of_subspace T U hU h1).mono (by omega)

theorem symmetrisedProductsBound_five (hfree : FreeCoordinatesOfSlope) :
    SymmetrisedProductsBound 5 (fun r => 20491 * r) := by
  refine symmetrisedProductsBound_of_forall fun p _ V _ _ _ T r hTs hT => ?_
  obtain ⟨ψ, J, F, G, hTe⟩ := exists_pairTerms hT
  let W₀ := B0066.commonKernel ψ
  have h1 := hasSymmetrisedProducts_of_pairTerms hfree (fun t => bilinComp W₀.subtype (F t)) J
    (fun t => (G t).compLinearMap fun _ => W₀.subtype) (T.compLinearMap fun _ => W₀.subtype)
    (fun h => hTe (fun j => (h j : V)) fun x t => B0066.mem_commonKernel.1 (h x).2 t)
    (fun σ h => hTs σ fun j => (h j : V))
  exact (HasSymmetrisedProducts.of_commonKernel T ψ h1).mono (by omega)

theorem linearSymmetrisedProducts_of_freeCoordinatesOfSlope (hfree : FreeCoordinatesOfSlope) :
    LinearSymmetrisedProducts := by
  intro d _ hd5
  rcases Nat.lt_or_ge d 5 with h | h
  · exact SymmetrisedProductsBound.mono (symmetrisedProductsBound_of_le_four (by omega))
      fun r => by omega
  · obtain rfl : d = 5 := by omega
    exact symmetrisedProductsBound_five hfree

theorem RankBound.mono {d : ℕ} {f g : ℕ → ℕ} (h : RankBound d f) (hfg : ∀ R, f R ≤ g R) :
    RankBound d g := by
  intro p n R P T hp hP hT hc
  obtain ⟨m, Q, F, hm, hQ, hPF⟩ := h p n R P T hp hP hT hc
  exact ⟨m, Q, F, hm.trans (hfg R), hQ, hPF⟩

theorem linearNonclassicalPolynomialRank_of_freeCoordinatesOfSlope
    (hfree : FreeCoordinatesOfSlope) : LinearNonclassicalPolynomialRank := by
  have hC := linearSymmetrisedProducts_of_freeCoordinatesOfSlope hfree
  have key : ∀ d, d ≤ 4 → ∃ C', RankBound d (fun R => C' * R + 1) := fun d hd =>
    linearRankOfLinearDecompositions d 20491 fun e he2 he =>
      SymmetrisedProductsBound.mono (hC e he2 (by omega))
      fun r => Nat.mul_le_mul_left 20491 (Nat.le_succ r)
  obtain ⟨C₀, h₀⟩ := key 0 (by norm_num)
  obtain ⟨C₁, h₁⟩ := key 1 (by norm_num)
  obtain ⟨C₂, h₂⟩ := key 2 (by norm_num)
  obtain ⟨C₃, h₃⟩ := key 3 (by norm_num)
  obtain ⟨C₄, h₄⟩ := key 4 (by norm_num)
  have hle : ∀ C' R : ℕ, C' ≤ C₀ + C₁ + C₂ + C₃ + C₄ →
      C' * R + 1 ≤ (C₀ + C₁ + C₂ + C₃ + C₄) * R + 1 :=
    fun C' R h => Nat.add_le_add_right (Nat.mul_le_mul_right R h) 1
  refine ⟨C₀ + C₁ + C₂ + C₃ + C₄, fun d hd => ?_⟩
  interval_cases d
  · exact RankBound.mono h₀ fun R => hle C₀ R (by omega)
  · exact RankBound.mono h₁ fun R => hle C₁ R (by omega)
  · exact RankBound.mono h₂ fun R => hle C₂ R (by omega)
  · exact RankBound.mono h₃ fun R => hle C₃ R (by omega)
  · exact RankBound.mono h₄ fun R => hle C₄ R (by omega)

theorem linearSymmetrisedProducts_of_firstSyzygiesOfSlope (hsyz : FirstSyzygiesOfSlope) :
    LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_freeCoordinatesOfSlope
    (freeCoordinatesOfSlope_of_firstSyzygiesOfSlope hsyz)

theorem linearNonclassicalPolynomialRank_of_firstSyzygiesOfSlope (hsyz : FirstSyzygiesOfSlope) :
    LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_freeCoordinatesOfSlope
    (freeCoordinatesOfSlope_of_firstSyzygiesOfSlope hsyz)

theorem firstSyzygiesOfSlope_of_quadricsRegularOfSlope (hreg : QuadricsRegularOfSlope) :
    FirstSyzygiesOfSlope := by
  intro p _ W _ _ _ B b β hB hflip hβB hβ _ G hG j i
  exact mem_range_pairSum_of_isWeaklyRegular (Module.finBasis (ZMod p) W) β
    (hreg p W B b β hB hflip hβB hβ) G hG j i

theorem linearSymmetrisedProducts_of_quadricsRegularOfSlope (hreg : QuadricsRegularOfSlope) :
    LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_firstSyzygiesOfSlope
    (firstSyzygiesOfSlope_of_quadricsRegularOfSlope hreg)

theorem linearNonclassicalPolynomialRank_of_quadricsRegularOfSlope
    (hreg : QuadricsRegularOfSlope) : LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_firstSyzygiesOfSlope
    (firstSyzygiesOfSlope_of_quadricsRegularOfSlope hreg)

theorem linearSymmetrisedProducts_of_slopeOverAlgebraicClosure (hK : SlopeOverAlgebraicClosure)
    (hreg : QuadricsRegularOverAlgebraicallyClosedField) : LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_quadricsRegularOfSlope
    (quadricsRegularOfSlope_of_slopeOverAlgebraicClosure hK hreg)

theorem linearNonclassicalPolynomialRank_of_slopeOverAlgebraicClosure
    (hK : SlopeOverAlgebraicClosure) (hreg : QuadricsRegularOverAlgebraicallyClosedField) :
    LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_quadricsRegularOfSlope
    (quadricsRegularOfSlope_of_slopeOverAlgebraicClosure hK hreg)

theorem linearSymmetrisedProducts_of_quadricsRegularOverAlgebraicallyClosedField
    (hreg : QuadricsRegularOverAlgebraicallyClosedField) : LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_slopeOverAlgebraicClosure slopeOverAlgebraicClosure hreg

theorem linearNonclassicalPolynomialRank_of_quadricsRegularOverAlgebraicallyClosedField
    (hreg : QuadricsRegularOverAlgebraicallyClosedField) : LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_slopeOverAlgebraicClosure slopeOverAlgebraicClosure hreg

theorem linearSymmetrisedProducts_of_quadricsRegularOfPolarSlope
    (h : QuadricsRegularOfPolarSlope) : LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_quadricsRegularOverAlgebraicallyClosedField
    (quadricsRegularOverAlgebraicallyClosedField_of_polarSlope h)

theorem linearNonclassicalPolynomialRank_of_quadricsRegularOfPolarSlope
    (h : QuadricsRegularOfPolarSlope) : LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_quadricsRegularOverAlgebraicallyClosedField
    (quadricsRegularOverAlgebraicallyClosedField_of_polarSlope h)

theorem linearSymmetrisedProducts_of_quadricsDimensionOfPolarSlope
    (h : QuadricsDimensionOfPolarSlope) : LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_quadricsRegularOfPolarSlope
    (quadricsRegularOfPolarSlope_of_quadricsDimensionOfPolarSlope h)

theorem linearNonclassicalPolynomialRank_of_quadricsDimensionOfPolarSlope
    (h : QuadricsDimensionOfPolarSlope) : LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_quadricsRegularOfPolarSlope
    (quadricsRegularOfPolarSlope_of_quadricsDimensionOfPolarSlope h)

theorem linearSymmetrisedProducts : LinearSymmetrisedProducts :=
  linearSymmetrisedProducts_of_quadricsDimensionOfPolarSlope quadricsDimensionOfPolarSlope

theorem linearNonclassicalPolynomialRank : LinearNonclassicalPolynomialRank :=
  linearNonclassicalPolynomialRank_of_quadricsDimensionOfPolarSlope quadricsDimensionOfPolarSlope

end B0169
