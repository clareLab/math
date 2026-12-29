module

public import B0187.Envelope.Homeomorphism
public import B0187.Rank.Approximation
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Statements

universe u v w

section Pairs

def pairUltrafilter (ω : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  (hyperfilter ℕ).bind fun m => ω.map (Prod.mk m)

def pairedUltrafilter (ω : Ultrafilter ℕ) : Ultrafilter ℕ :=
  (pairUltrafilter ω).map fun p => Nat.pair p.1 p.2

variable {ω : Ultrafilter ℕ}

theorem tendsto_pairUltrafilter {G : ℕ × ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ᶠ i in (ω : Filter ℕ),
      dist (G (m, i)) L < ε) :
    Tendsto G (pairUltrafilter ω) (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have key : {p : ℕ × ℕ | dist (G p) L < ε} ∈
      Filter.bind ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
        fun m => ((ω.map (Prod.mk m) : Ultrafilter (ℕ × ℕ)) : Filter (ℕ × ℕ)) :=
    Filter.mem_bind'.2 ((h ε hε).mono fun m hm => by rw [Ultrafilter.coe_map]; exact hm)
  exact key

theorem tendsto_pairedUltrafilter {G : ℕ × ℕ → ℝ} {L : ℝ}
    (h : Tendsto G (pairUltrafilter ω) (𝓝 L)) :
    Tendsto (fun j => G (Nat.unpair j)) (pairedUltrafilter ω) (𝓝 L) := by
  rw [pairedUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
  convert h using 1
  funext p
  simp [Nat.unpair_pair]

theorem tendsto_zero_of_levels {G : ℕ × ℕ → ℝ} (hG : ∀ p, 0 ≤ G p) (K : ℝ)
    (h : ∀ m, 1 ≤ m → ∃ (U : ℕ → ℝ) (c : ℝ), (∀ i, G (m, i) ≤ U i) ∧
      Tendsto U ω (𝓝 c) ∧ c ≤ K / 2 ^ m) :
    Tendsto G (pairUltrafilter ω) (𝓝 0) := by
  refine tendsto_pairUltrafilter fun ε hε => ?_
  have h₁ : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), K / 2 ^ m < ε / 2 :=
    (tendsto_div_two_pow K).eventually_lt_const (by linarith)
  filter_upwards [h₁, eventually_one_le_hyperfilter] with m hm hm1
  obtain ⟨U, c, hU, hUt, hc⟩ := h m hm1
  filter_upwards [hUt.eventually_lt_const (show c < c + ε / 2 by linarith)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG _)]
  linarith [hU i]

theorem tendsto_of_levels {G : ℕ × ℕ → ℝ} {L : ℝ} {c : ℕ → ℝ}
    (hc : Tendsto c (hyperfilter ℕ) (𝓝 L)) (h : ∀ m, Tendsto (fun i => G (m, i)) ω (𝓝 (c m))) :
    Tendsto G (pairUltrafilter ω) (𝓝 L) := by
  refine tendsto_pairUltrafilter fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hc (ε / 2) (by linarith)] with m hm
  filter_upwards [Metric.tendsto_nhds.1 (h m) (ε / 2) (by linarith)] with i hi
  linarith [dist_triangle (G (m, i)) (c m) L]

end Pairs

theorem isMatrixRealizable_comap {k : Type w} [Field k] {A : Type u} {D : Type v} [Ring A]
    [Ring D] (f : A →+* D) {r : RankFunction D} (h : IsMatrixRealizable k r) :
    IsMatrixRealizable k (RankFunction.comap f r) := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hone, hrank⟩ := h
  refine ⟨ω, n, fun a => θ (f a), hn, fun a b => ?_, fun a b => ?_, ?_, fun m l X => ?_⟩
  · simpa only [map_add] using hadd (f a) (f b)
  · simpa only [map_mul] using hmul (f a) (f b)
  · simpa only [map_one] using hone
  · exact hrank m l (X.map f)

theorem isAlgebraRealizable_comap {k : Type w} [Field k] {A : Type u} {D : Type v} [Ring A]
    [Ring D] [Algebra k A] [Algebra k D] (f : A →ₐ[k] D) {r : RankFunction D}
    (h : IsAlgebraRealizable k r) :
    IsAlgebraRealizable k (RankFunction.comap (f : A →+* D) r) := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, hrank⟩ := h
  refine ⟨ω, n, fun a => θ (f a), hn, fun a b => ?_, fun a b => ?_, fun c a => ?_, ?_,
    fun m l X => ?_⟩
  · simpa only [map_add] using hadd (f a) (f b)
  · simpa only [map_mul] using hmul (f a) (f b)
  · simpa only [map_smul] using hsmul c (f a)
  · simpa only [map_one] using hone
  · exact hrank m l (X.map (f : A →+* D))

section Construction

variable {A : Type u} [Ring A] (S : Subring (Operator A)) (β : ℕ → A)
  (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
  {k : Type w} [Field k] {n : ℕ → ℕ} (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k)

def levelMatrix (d : S) (p : ℕ × ℕ) :
    Matrix (Fin (2 ^ p.1 * n p.2)) (Fin (2 ^ p.1 * n p.2)) k :=
  (expandMatrix θ (truncationHom β p.1 (expressionOf S β hS d)) p.2).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

def pairedSize (n : ℕ → ℕ) (j : ℕ) : ℕ := 2 ^ (Nat.unpair j).1 * n (Nat.unpair j).2

def pairedMap (d : S) (j : ℕ) : Matrix (Fin (pairedSize n j)) (Fin (pairedSize n j)) k :=
  levelMatrix S β hS θ d (Nat.unpair j)

variable {S β hS θ} {ω : Ultrafilter ℕ} {ρ : RankFunction A}

omit [Ring A] in
theorem blockMatrix_eq_expandMatrix_add {q : ℕ} (Z : Matrix (Fin q) (Fin q) A)
    (Q : Fin q → Fin q → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) (i : ℕ) :
    (blockMatrix fun α β => Q α β i) =
      expandMatrix θ Z i + blockMatrix fun α β => Q α β i - θ (Z α β) i := by
  ext ⟨α, x⟩ ⟨β, y⟩
  simp [blockMatrix, expandMatrix]

theorem isNegligible_paired
    (hρrank : ∀ a b (X : Matrix (Fin a) (Fin b) A),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (ρ a b X)))
    (T : (p : ℕ × ℕ) → Matrix (Fin (2 ^ p.1 * n p.2)) (Fin (2 ^ p.1 * n p.2)) k) (K : ℝ)
    (h : ∀ m, 1 ≤ m → ∃ (Z : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)
      (Q : Fin (2 ^ m) → Fin (2 ^ m) → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k),
      ρ (2 ^ m) (2 ^ m) Z ≤ K ∧ (∀ α β, IsNegligible ω fun i => Q α β i - θ (Z α β) i) ∧
      ∀ i, T (m, i) = (blockMatrix fun α β => Q α β i).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm) :
    IsNegligible (n := pairedSize n) (pairedUltrafilter ω) fun j => T (Nat.unpair j) := by
  refine tendsto_pairedUltrafilter
    (G := fun p => ((T p).rank : ℝ) / ((2 ^ p.1 * n p.2 : ℕ) : ℝ))
    (tendsto_zero_of_levels (fun p => by positivity) K fun m hm => ?_)
  obtain ⟨Z, Q, hZ, hQ, hT⟩ := h m hm
  obtain ⟨U, hU, hUt⟩ := exists_upper_of_blockMatrix θ Z (hρrank _ _ Z)
    (fun α β i => Q α β i - θ (Z α β) i) hQ (fun i => blockMatrix fun α β => Q α β i)
    fun i => blockMatrix_eq_expandMatrix_add Z Q i
  refine ⟨fun i => U i / 2 ^ m, ρ (2 ^ m) (2 ^ m) Z / 2 ^ m, fun i => ?_, hUt.div_const _,
    div_le_div_of_nonneg_right hZ (by positivity)⟩
  show ((T (m, i)).rank : ℝ) / ((2 ^ m * n i : ℕ) : ℝ) ≤ U i / 2 ^ m
  rw [hT, Matrix.rank_submatrix, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm,
    ← div_div]
  exact div_le_div_of_nonneg_right (hU i) (by positivity)

omit [Ring A] [Field k] in
theorem expandMatrix_eq_blockMatrix {q : ℕ} (Z : Matrix (Fin q) (Fin q) A) (i : ℕ) :
    expandMatrix θ Z i = blockMatrix fun α β => θ (Z α β) i := rfl

variable (hρ : IsSylvesterRank ρ)
  (hρrank : ∀ a b (X : Matrix (Fin a) (Fin b) A),
    Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (ρ a b X)))
  (hadd : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i)
include hρ hρrank hadd

theorem isNegligible_pairedMap_add (d e x : S) (hx : (x : Operator A) = d + e) :
    IsNegligible (pairedUltrafilter ω) fun j =>
      pairedMap S β hS θ x j - pairedMap S β hS θ d j - pairedMap S β hS θ e j := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β (expressionOf S β hS x)
    (expressionOf S β hS d + expressionOf S β hS e) (by
      rw [map_add, evaluation_expressionOf, evaluation_expressionOf, evaluation_expressionOf]
      exact hx)
  refine isNegligible_paired hρrank (fun p => levelMatrix S β hS θ x p -
    levelMatrix S β hS θ d p - levelMatrix S β hS θ e p) K fun m hm => ?_
  set Y₁ := truncationHom β m (expressionOf S β hS x)
  set Y₂ := truncationHom β m (expressionOf S β hS d)
  set Y₃ := truncationHom β m (expressionOf S β hS e)
  refine ⟨Y₁ - (Y₂ + Y₃), fun x y i => θ (Y₁ x y) i - θ (Y₂ x y) i - θ (Y₃ x y) i,
    ?_, fun x y => ?_, fun i => ?_⟩
  · have := hK m hm ρ hρ
    rwa [map_add] at this
  · refine ((isNegligible_sub_of_add hadd (Y₁ x y) (Y₂ x y + Y₃ x y)).add
      (hadd (Y₂ x y) (Y₃ x y))).congr fun i => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply]
    abel
  · rfl

theorem isNegligible_pairedMap_mul
    (hmul : ∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) (d e x : S)
    (hx : (x : Operator A) = d * e) :
    IsNegligible (pairedUltrafilter ω) fun j =>
      pairedMap S β hS θ x j - pairedMap S β hS θ d j * pairedMap S β hS θ e j := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β (expressionOf S β hS x)
    (expressionOf S β hS d * expressionOf S β hS e) (by
      rw [map_mul, evaluation_expressionOf, evaluation_expressionOf, evaluation_expressionOf]
      exact hx)
  refine isNegligible_paired hρrank (fun p => levelMatrix S β hS θ x p -
    levelMatrix S β hS θ d p * levelMatrix S β hS θ e p) K fun m hm => ?_
  set Y₁ := truncationHom β m (expressionOf S β hS x)
  set Y₂ := truncationHom β m (expressionOf S β hS d)
  set Y₃ := truncationHom β m (expressionOf S β hS e)
  refine ⟨Y₁ - Y₂ * Y₃, fun x y i => θ (Y₁ x y) i - ∑ γ, θ (Y₂ x γ) i * θ (Y₃ γ y) i,
    ?_, fun x y => ?_, fun i => ?_⟩
  · have := hK m hm ρ hρ
    rwa [map_mul] at this
  · refine ((isNegligible_sub_of_add hadd (Y₁ x y) (∑ γ, Y₂ x γ * Y₃ γ y)).add
      (isNegligible_sum_mul_of_add hadd hmul Finset.univ (fun γ => Y₂ x γ)
        (fun γ => Y₃ γ y))).congr fun i => ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    abel
  · show (expandMatrix θ Y₁ i).submatrix _ _ -
      (expandMatrix θ Y₂ i).submatrix _ _ * (expandMatrix θ Y₃ i).submatrix _ _ = _
    have hm : expandMatrix θ Y₂ i * expandMatrix θ Y₃ i =
        blockMatrix fun x y => ∑ γ, θ (Y₂ x γ) i * θ (Y₃ γ y) i :=
      blockMatrix_mul (fun x y => θ (Y₂ x y) i) (fun x y => θ (Y₃ x y) i)
    rw [Matrix.submatrix_mul_equiv, hm]
    rfl

theorem isNegligible_pairedMap_one
    (hone : IsNegligible ω fun i => θ 1 i - 1) (x : S) (hx : (x : Operator A) = 1) :
    IsNegligible (pairedUltrafilter ω) fun j => pairedMap S β hS θ x j - 1 := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β (expressionOf S β hS x) 1 (by
      rw [map_one, evaluation_expressionOf]
      exact hx)
  refine isNegligible_paired hρrank (fun p => levelMatrix S β hS θ x p - 1) K fun m hm => ?_
  set Y₁ := truncationHom β m (expressionOf S β hS x)
  refine ⟨Y₁ - 1, fun x y i => θ (Y₁ x y) i - if x = y then 1 else 0, ?_, fun x y => ?_,
    fun i => ?_⟩
  · have := hK m hm ρ hρ
    rwa [map_one] at this
  · have h₂ : IsNegligible ω fun i => θ ((1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) x y) i -
        if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy
        exact hone.congr fun i => by simp
      · exact (isNegligible_zero_of_add hadd).congr fun i => by simp [hxy]
    refine ((isNegligible_sub_of_add hadd (Y₁ x y)
      ((1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) x y)).add h₂).congr fun i => ?_
    simp only [Matrix.sub_apply]
    abel
  · show (expandMatrix θ Y₁ i).submatrix _ _ - 1 = _
    rw [← Matrix.submatrix_one_equiv finProdFinEquiv.symm, one_eq_blockMatrix]
    rfl

omit hadd in
theorem tendsto_rank_pairedMap {a b : ℕ} (X : Matrix (Fin a) (Fin b) S) :
    Tendsto (fun j => ((expandMatrix (pairedMap S β hS θ) X j).rank : ℝ) / pairedSize n j)
      (pairedUltrafilter ω) (𝓝 (extendedRank S β hS ρ a b X)) := by
  let σ : (m i : ℕ) → Fin a × Fin (2 ^ m * n i) ≃ Fin (a * 2 ^ m) × Fin (n i) := fun m i =>
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))
  let τ : (m i : ℕ) → Fin b × Fin (2 ^ m * n i) ≃ Fin (b * 2 ^ m) × Fin (n i) := fun m i =>
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))
  have hlevel : ∀ m i, (Matrix.of fun (x : Fin a × Fin (2 ^ m * n i))
      (y : Fin b × Fin (2 ^ m * n i)) => levelMatrix S β hS θ (X x.1 y.1) (m, i) x.2 y.2) =
      (expandMatrix θ (blockExpand ((X.map (expressionOf S β hS)).map (truncationHom β m)))
        i).submatrix (σ m i) (τ m i) := by
    intro m i
    ext ⟨s, x⟩ ⟨t, y⟩
    simp [σ, τ, levelMatrix, expandMatrix, blockExpand, -finProdFinEquiv_symm_apply]
  refine tendsto_pairedUltrafilter (G := fun p => ((Matrix.of fun
      (x : Fin a × Fin (2 ^ p.1 * n p.2)) (y : Fin b × Fin (2 ^ p.1 * n p.2)) =>
        levelMatrix S β hS θ (X x.1 y.1) p x.2 y.2).rank : ℝ) / ((2 ^ p.1 * n p.2 : ℕ) : ℝ))
    (tendsto_of_levels (tendsto_limitRank hρ β (X.map (expressionOf S β hS)))
      fun m => ?_)
  have e : (fun i => ((Matrix.of fun (x : Fin a × Fin (2 ^ m * n i))
      (y : Fin b × Fin (2 ^ m * n i)) => levelMatrix S β hS θ (X x.1 y.1) (m, i) x.2 y.2).rank :
        ℝ) / ((2 ^ m * n i : ℕ) : ℝ)) = fun i =>
      ((expandMatrix θ (blockExpand ((X.map (expressionOf S β hS)).map (truncationHom β m)))
        i).rank : ℝ) / n i / 2 ^ m := by
    funext i
    rw [hlevel, Matrix.rank_submatrix, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div,
      mul_comm ((n i : ℕ) : ℝ)]
  show Tendsto (fun i => ((Matrix.of fun (x : Fin a × Fin (2 ^ m * n i))
      (y : Fin b × Fin (2 ^ m * n i)) => levelMatrix S β hS θ (X x.1 y.1) (m, i) x.2 y.2).rank :
        ℝ) / ((2 ^ m * n i : ℕ) : ℝ)) _ _
  rw [e]
  exact (hρrank _ _ _).div_const _

theorem isNegligible_pairedMap_smul [Algebra k A] (S' : Subalgebra k (Operator A))
    (hS' : S'.toSubring ≤
      Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
    (hsmul : ∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i) (c : k) (d : S') :
    IsNegligible (pairedUltrafilter ω) fun j =>
      pairedMap S'.toSubring β hS' θ (c • d) j - c • pairedMap S'.toSubring β hS' θ d j := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β
    (expressionOf S'.toSubring β hS' (c • d))
    (FreeRing.of (Sum.inr (algebraMap k A c)) * expressionOf S'.toSubring β hS' d) (by
      rw [map_mul, evaluation_expressionOf, evaluation_expressionOf]
      simp [evaluation, Algebra.smul_def, algebraMap_operator])
  refine isNegligible_paired hρrank (fun p => levelMatrix S'.toSubring β hS' θ (c • d) p -
    c • levelMatrix S'.toSubring β hS' θ d p) K fun m hm => ?_
  set Y₁ := truncationHom β m (expressionOf S'.toSubring β hS' (c • d))
  set Y₂ := truncationHom β m (expressionOf S'.toSubring β hS' d)
  have hdiag : truncationHom β m (FreeRing.of (Sum.inr (algebraMap k A c)) *
      expressionOf S'.toSubring β hS' d) = c • Y₂ := by
    rw [map_mul]
    ext x y
    simp [truncationHom, Algebra.smul_def, Y₂]
  refine ⟨Y₁ - c • Y₂, fun x y i => θ (Y₁ x y) i - c • θ (Y₂ x y) i, ?_, fun x y => ?_,
    fun i => rfl⟩
  · have := hK m hm ρ hρ
    rwa [hdiag] at this
  · refine ((isNegligible_sub_of_add hadd (Y₁ x y) (c • Y₂ x y)).add
      (hsmul c (Y₂ x y))).congr fun i => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    abel

end Construction

section Subring

variable {A : Type u} [Ring A] (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
  (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
  (β : ℕ → A) (hgen : envelopeGenerators β ⊆ S)
  (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))

include h₁ h₂ hE hgen hS in
theorem eq_extendedRank (r : RankFunction S) (hr : IsSylvesterRank r) :
    r = extendedRank S β hS
      (RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc) r) :=
  rank_eq_of_comap_eq S h₁ h₂ hE hsc β hgen hS _ _ hr
    (isSylvesterRank_extendedRank S β hS (isSylvesterRank_comap _ hr))
    (comap_extendedRank S β hS (isSylvesterRank_comap _ hr) hsc).symm

include h₁ h₂ hE hgen hS in
theorem isMatrixRealizable_iff_subring (k : Type w) [Field k] (r : RankFunction S)
    (hr : IsSylvesterRank r) :
    IsMatrixRealizable k r ↔
      IsMatrixRealizable k
        (RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc) r) := by
  refine ⟨isMatrixRealizable_comap _, fun h => ?_⟩
  have hρ := isSylvesterRank_comap ((scalar : A →+* Operator A).codRestrict S hsc) hr
  obtain ⟨ω, n, θ, hn, hadd, hmul, hone, hrank⟩ := h
  rw [eq_extendedRank S h₁ h₂ hE hsc β hgen hS r hr]
  exact ⟨pairedUltrafilter ω, pairedSize n, pairedMap S β hS θ,
    fun j => Nat.mul_pos (Nat.two_pow_pos _) (hn _),
    fun a b => isNegligible_pairedMap_add hρ hrank hadd a b (a + b) rfl,
    fun a b => isNegligible_pairedMap_mul hρ hrank hadd hmul a b (a * b) rfl,
    isNegligible_pairedMap_one hρ hrank hadd hone 1 rfl,
    fun a b X => tendsto_rank_pairedMap hρ hrank X⟩

end Subring

theorem isMatrixRealizable_iff_envelopeRingHom {A : Type u} [Ring A] (β : ℕ → A)
    (hβ : Function.Surjective β) (k : Type w) [Field k] (r : RankFunction (envelopeSubring β))
    (hr : IsSylvesterRank r) :
    IsMatrixRealizable k r ↔
      IsMatrixRealizable k (RankFunction.comap (envelopeRingHom β hβ) r) := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  exact isMatrixRealizable_iff_subring _ h₁ h₂ hE (scalar_mem_envelopeSubring β hβ) β
    Subring.subset_closure (Subring.closure_mono Set.subset_union_left) k r hr

end

end B0187
