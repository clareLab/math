module

public import B0199.Theorems.Curves
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem exists_le_mul_of_le_sum {k c s : ℕ} (r : Fin k → ℕ) (hs : 0 < s)
    (hsum : s ≤ ∑ i, r i) (hkc : k ≤ c) : ∃ j, s ≤ r j * c := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    omega
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have h1 : ∑ i, r i * c < ∑ _i : Fin k, s := Finset.sum_lt_sum_of_nonempty hne fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul] at h1
  have h2 : (∑ i, r i) * c < s * c :=
    lt_of_lt_of_le h1 (by rw [mul_comm s c]; exact Nat.mul_le_mul_right s hkc)
  have := lt_of_mul_lt_mul_right h2 (Nat.zero_le c)
  omega

theorem rpow_div_le_one_add_sum {k c s : ℕ} (r : Fin k → ℕ) (hsum : s ≤ ∑ i, r i) (hkc : k ≤ c)
    {q a : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (T : Fin k → ℝ) (hT0 : ∀ i, 0 ≤ T i)
    (hT : ∀ i, 0 < r i → q ^ ((r i : ℝ) / a) ≤ T i) :
    q ^ ((s : ℝ) / (a * c)) ≤ 1 + ∑ i, T i := by
  have hsum0 : 0 ≤ ∑ i, T i := Finset.sum_nonneg fun i _ => hT0 i
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs, Nat.cast_zero, zero_div, Real.rpow_zero]
    linarith
  obtain ⟨j, hj⟩ := exists_le_mul_of_le_sum r hs hsum hkc
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hj
      omega
    · exact h0
  have hrj : 0 < r j := by
    rcases Nat.eq_zero_or_pos (r j) with h0 | h0
    · rw [h0, zero_mul] at hj
      omega
    · exact h0
  have hexp : (s : ℝ) / (a * c) ≤ (r j : ℝ) / a := by
    rw [div_le_div_iff₀ (mul_pos ha (by exact_mod_cast hc)) ha]
    have h1 : (s : ℝ) ≤ (r j : ℝ) * c := by exact_mod_cast hj
    calc (s : ℝ) * a ≤ (r j : ℝ) * c * a := mul_le_mul_of_nonneg_right h1 ha.le
      _ = (r j : ℝ) * (a * c) := by ring
  calc q ^ ((s : ℝ) / (a * c)) ≤ q ^ ((r j : ℝ) / a) := Real.rpow_le_rpow_of_exponent_le hq hexp
    _ ≤ T j := hT j hrj
    _ ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hT0 i) (Finset.mem_univ j)
    _ ≤ 1 + ∑ i, T i := by linarith

theorem pow_le_mul_sum {k s : ℕ} (r : Fin k → ℕ) (hsum : s ≤ ∑ i, r i) {h : ℕ} (hh : 1 ≤ h)
    (T : Fin k → ℝ) (hT0 : ∀ i, 0 ≤ T i) (hT : ∀ i, 0 < r i → (1 + (r i : ℝ)) ^ h ≤ T i) :
    (s : ℝ) ^ h ≤ (k : ℝ) ^ h * ∑ i, T i := by
  have hsum0 : 0 ≤ ∑ i, T i := Finset.sum_nonneg fun i _ => hT0 i
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs, Nat.cast_zero, zero_pow (by omega)]
    positivity
  obtain ⟨j, hj⟩ := exists_le_mul_of_le_sum r hs hsum le_rfl
  have hrj : 0 < r j := by
    rcases Nat.eq_zero_or_pos (r j) with h0 | h0
    · rw [h0, zero_mul] at hj
      omega
    · exact h0
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ h := by positivity
  calc (s : ℝ) ^ h ≤ ((r j : ℝ) * k) ^ h :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hj) h
    _ = (k : ℝ) ^ h * (r j : ℝ) ^ h := by ring
    _ ≤ (k : ℝ) ^ h * (1 + (r j : ℝ)) ^ h :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) h) hk
    _ ≤ (k : ℝ) ^ h * T j := mul_le_mul_of_nonneg_left (hT j hrj) hk
    _ ≤ (k : ℝ) ^ h * ∑ i, T i :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hT0 i) (Finset.mem_univ j)) hk

theorem finsum_mem_le_of_le {α : Type} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ᶠ x ∈ s, f x ≤ ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  exact Finset.sum_le_sum fun x hx => h x ((Set.Finite.mem_toFinset hs).mp hx)

theorem finsum_mem_one_add_sum {α : Type} {s : Set α} (hs : s.Finite) {k : ℕ}
    (T : Fin k → α → ℝ) :
    ∑ᶠ x ∈ s, (1 + ∑ i, T i x) = (s.ncard : ℝ) + ∑ i, ∑ᶠ x ∈ s, T i x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_comm, Set.ncard_eq_toFinset_card s hs]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (finsum_mem_eq_finite_toFinset_sum _ hs).symm

theorem finsum_mem_mul_sum {α : Type} {s : Set α} (hs : s.Finite) {k : ℕ} (a : ℝ)
    (T : Fin k → α → ℝ) :
    ∑ᶠ x ∈ s, a * ∑ i, T i x = a * ∑ i, ∑ᶠ x ∈ s, T i x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (finsum_mem_eq_finite_toFinset_sum _ hs).symm

theorem finsum_mem_one {α : Type} {s : Set α} (hs : s.Finite) :
    ∑ᶠ _x ∈ s, (1 : ℝ) = (s.ncard : ℝ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card s hs]

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

theorem finsum_fieldCharacter_le (g : PChar p F L → ℝ) {X : ℝ} {T : Set (PChar p F L)}
    (hT : T.Finite) (hsub : ∀ B ∈ cyclicFields p F L X, fieldCharacter p L B ∈ T)
    (hcyc : (cyclicFields p F L X).Finite) (hg : ∀ χ ∈ T, 0 ≤ g χ) :
    ∑ᶠ B ∈ cyclicFields p F L X, g (fieldCharacter p L B) ≤ ∑ᶠ χ ∈ T, g χ := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hcyc, finsum_mem_eq_finite_toFinset_sum _ hT,
    ← Finset.sum_image (g := fieldCharacter p L) (fun B hB B' hB' h =>
      fieldCharacter_injOn X ((Set.Finite.mem_toFinset hcyc).mp hB)
        ((Set.Finite.mem_toFinset hcyc).mp hB') h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun χ hχ => ?_) fun χ hχ _ =>
    hg χ ((Set.Finite.mem_toFinset hT).mp hχ)
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hχ
  exact (Set.Finite.mem_toFinset hT).mpr (hsub B ((Set.Finite.mem_toFinset hcyc).mp hB))

omit [IsAlgClosure F L] in
theorem finrank_selmerP_le_sum {N : ℕ} {ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p N)}
    {Z : Module.End ℚ_[p] (SpaceP p N)} {S : Finset (PrimeIdeal F)} {C : LocalConditionsP p L ρ Z}
    {k : ℕ} {m : Fin k → ℕ} (σ : ∀ i, Representation ℚ_[p] Gal(L/F) (SpaceP p (m i)))
    (Z' : ∀ i, Module.End ℚ_[p] (SpaceP p (m i))) (C' : ∀ i, LocalConditionsP p L (σ i) (Z' i))
    (f : ∀ i, SpaceP p N →ₗ[ℚ_[p]] SpaceP p (m i)) (e : ∀ i, SpaceP p (m i) →ₗ[ℚ_[p]] SpaceP p N)
    (hf : ∀ i g x, f i (ρ g x) = σ i g (f i x)) (hfZ : ∀ i x, f i (Z x) = Z' i (f i x))
    (he : ∀ i g y, e i (σ i g y) = ρ g (e i y)) (heZ : ∀ i y, e i (Z' i y) = Z (e i y))
    (hC : ∀ i, LocalMapP p ρ Z (σ i) (Z' i) (f i) C (C' i)) (hsum : ∀ x, ∑ i, e i (f i x) = x)
    (χ : PChar p F L) (hfd : ∀ i, FiniteDimensional ℚ_[p] (selmerP p L (σ i) (Z' i) S (C' i) χ)) :
    Module.finrank ℚ_[p] (selmerP p L ρ Z S C χ) ≤
      ∑ i, selmerRankP p L (σ i) (Z' i) S (C' i) χ := by
  let Φ : selmerP p L ρ Z S C χ →ₗ[ℚ_[p]] ((i : Fin k) → selmerP p L (σ i) (Z' i) S (C' i) χ) :=
    LinearMap.pi fun i => selmerMapP p ρ Z (σ i) (Z' i) (f i) (hf i) (hfZ i) S C (C' i) (hC i) χ
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun c hc => ?_
    apply Subtype.ext
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ c.1
    refine hu.symm.trans (mk_eq_zero_of_sum p Finset.univ (fun i => e i ∘ₗ f i)
      (fun x => hsum x) u fun i _ => ?_)
    have hi : h1MapP p _ _ (f i) (twistP_intertwine p (hf i) (hfZ i) χ.1)
        (Submodule.Quotient.mk u) = 0 := by
      rw [hu]
      exact congrArg (fun φ => (φ i).1) hc
    rw [h1MapP_mk, mk_eq_zero_iffP] at hi
    obtain ⟨y, hy⟩ := hi
    refine ⟨e i y, fun g => ?_⟩
    have := congrArg (e i) (hy g)
    rw [map_sub] at this
    refine this.trans ?_
    congr 1
    exact twistP_intertwine p (he i) (heZ i) χ.1 g y
  have hfree : ∀ i, Module.Free ℚ_[p] (selmerP p L (σ i) (Z' i) S (C' i) χ) := fun i =>
    Module.Free.of_divisionRing ℚ_[p] _
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_pi_fintype _)

variable {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

omit [IsAlgClosure F L] in
theorem finrank_selmerP_le (χ : PChar p F L)
    (hfd : ∀ i, FiniteDimensional ℚ_[p]
      (selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ)) :
    Module.finrank ℚ_[p]
        (selmerP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) A.badPrimes A.twistKummer χ) ≤
      ∑ i, selmerRankP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ :=
  finrank_selmerP_le_sum (fun i => partRep A D i) (fun i => partOp A D i)
    (fun i => partConditions A D i) (fun i => partRetraction A D i) (fun i => partInclusion A D i)
    (fun i => partRetraction_rep A D i) (fun i => partRetraction_op A D i)
    (fun i => partInclusion_rep A D i) (fun i => partInclusion_op A D i)
    (fun i => localMap_partRetraction A D i)
    (fun x => by simp only [partInclusion_retraction]; exact D.sum x) χ hfd

omit [IsAlgClosure F L] in
theorem isGenerating_of_selmerRank_pos (i : Fin D.length) (χ : PChar p F L)
    (h : 0 < selmerRankP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ) :
    IsGeneratingP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ := by
  have hne : selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ ≠
      ⊥ := by
    intro hb
    have h0 : selmerRankP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i)
        χ = 0 := (congrArg (fun T : Submodule ℚ_[p] (H1P p (twistP p (partRep A D i)
          (partOp A D i) χ.1)) => Module.finrank ℚ_[p] T) hb).trans (finrank_bot _ _)
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨w, hc, fun e he hZ hee h0 => ?_⟩
  rw [partIdempotent_eq_one A D i e he hZ hee h0]
  rintro ⟨y, hy⟩
  exact hc0 ((mk_eq_zero_iffP p _ w).mpr ⟨y, fun g => by simpa using hy g⟩)

omit [IsAlgClosure F L] in
theorem length_le_constituentCount :
    D.length ≤ constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) := by
  classical
  unfold constituentCount
  refine le_csSup ⟨Module.finrank ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))), ?_⟩
    ⟨D.part, fun i => ⟨(D.simple i).2.1, (part_stable A D i).1, (part_stable A D i).2⟩, ?_, ?_⟩
  · rintro k ⟨W, hW, hind, -⟩
    have h := hind.subtype_ne_bot_le_finrank
    have hc : Fintype.card {i // W i ≠ ⊥} = k := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => (hW i).1, Finset.card_univ,
        Fintype.card_fin]
    rwa [hc] at h
  · intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hker : (⨆ (j) (_ : j ≠ i), D.part j) ≤ LinearMap.ker (D.proj i) :=
      iSup₂_le fun j hj y hy => LinearMap.mem_ker.mpr (D.proj_other i j (Ne.symm hj) y hy)
    rw [← D.proj_self i x hx]
    exact hker hx'
  · refine eq_top_iff.mpr fun x _ => ?_
    rw [← D.sum x]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (D.mem i x)

omit [IsAlgClosure F L] in
theorem newCorank_eq (hSS : SelmerShapiroP A) (χ : PChar p F L) (hχ : χ.1 ≠ 1) :
    (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥ = Module.finrank ℚ_[p] (A.selmerTwist χ) := by
  rw [hSS χ hχ]
  push_cast
  ring

omit [IsAlgClosure F L] in
theorem rpow_newCorank_le (hSS : SelmerShapiroP A) (χ : PChar p F L) (hχ : χ.1 ≠ 1)
    (hfd : ∀ i, FiniteDimensional ℚ_[p]
      (selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ))
    (T : Fin D.length → ℝ) (hT0 : ∀ i, 0 ≤ T i)
    (hT : ∀ i, IsGeneratingP p L (partRep A D i) (partOp A D i) A.badPrimes
      (partConditions A D i) χ → (p : ℝ) ^ ((selmerRankP p L (partRep A D i) (partOp A D i)
        A.badPrimes (partConditions A D i) χ : ℝ) / ((p : ℝ) - 1)) ≤ T i) :
    (p : ℝ) ^ (((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) /
      (((p : ℝ) - 1) * constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension)))) ≤
      1 + ∑ i, T i := by
  rw [newCorank_eq hSS χ hχ]
  exact rpow_div_le_one_add_sum _ (finrank_selmerP_le D χ hfd) (length_le_constituentCount D)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (sub_one_pos_real (p := p)) T hT0
    fun i hi => hT i (isGenerating_of_selmerRank_pos D i χ hi)

omit [IsAlgClosure F L] in
theorem pow_newCorank_le (hSS : SelmerShapiroP A) (χ : PChar p F L) (hχ : χ.1 ≠ 1)
    (hfd : ∀ i, FiniteDimensional ℚ_[p]
      (selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ))
    {h : ℕ} (hh : 1 ≤ h) (T : Fin D.length → ℝ) (hT0 : ∀ i, 0 ≤ T i)
    (hT : ∀ i, IsGeneratingP p L (partRep A D i) (partOp A D i) A.badPrimes
      (partConditions A D i) χ → (1 + (selmerRankP p L (partRep A D i) (partOp A D i)
        A.badPrimes (partConditions A D i) χ : ℝ)) ^ h ≤ T i) :
    ((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) ^ h ≤ (D.length : ℝ) ^ h * ∑ i, T i := by
  rw [newCorank_eq hSS χ hχ]
  exact pow_le_mul_sum _ (finrank_selmerP_le D χ hfd) hh T hT0
    fun i hi => hT i (isGenerating_of_selmerRank_pos D i χ hi)

omit [IsAlgClosure F L] in
theorem selmerTwist_ne_bot_of_newCorank (hSS : SelmerShapiroP A) (χ : PChar p F L)
    (hχ : χ.1 ≠ 1) {t : ℝ} (ht : 0 < t)
    (hn : t ≤ (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) : A.selmerTwist χ ≠ ⊥ := by
  intro hb
  have h0 : Module.finrank ℚ_[p] (A.selmerTwist χ) = 0 :=
    (congrArg (fun T : Submodule ℚ_[p] (H1P p (twistP p (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) χ.1)) => Module.finrank ℚ_[p] T) hb).trans (finrank_bot _ _)
  rw [newCorank_eq hSS χ hχ, h0, Nat.cast_zero] at hn
  linarith

end B0199.Cyclic
