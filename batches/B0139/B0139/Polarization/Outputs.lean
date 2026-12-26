module

public import B0139.Polarization.Words
public import B0139.Statements.Main

@[expose] public section

namespace B0139

open Finset Real Matrix B0061 Filter Topology

section Relabel

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem sideEntropy_equiv (μ : ZMod p × 𝒴 → ℝ) {C : Matrix ι ι (ZMod p)}
    {C' : Matrix ι' ι' (ZMod p)} (σ : ι ≃ ι') (hσ : ∀ i j, C' (σ i) (σ j) = C i j)
    (S : Finset ι) : sideEntropy μ C' (S.map σ.toEmbedding) = sideEntropy μ C S := by
  obtain ⟨τ, hτ⟩ : ∃ τ : (ι → ZMod p × 𝒴) ≃ (ι' → ZMod p × 𝒴), ∀ ω i, τ ω (σ i) = ω i :=
    ⟨Equiv.arrowCongr σ (Equiv.refl _), fun ω i => by simp⟩
  unfold sideEntropy setEntropy
  have h1 := entropyNats_comp_equiv τ (prodLaw fun _ : ι' => μ)
    (fun ω => fun i : ↥((S.map σ.toEmbedding).disjSum (univ : Finset ι')) =>
      sourceFamily C' ω i.1)
  have hP : ∀ ω, prodLaw (fun _ : ι' => μ) (τ ω) = prodLaw (fun _ : ι => μ) ω := fun ω => by
    unfold prodLaw
    exact (Fintype.prod_equiv σ _ _ fun i => by rw [hτ]).symm
  rw [← h1, funext hP]
  have hZ : ∀ (ω : ι → ZMod p × 𝒴) (x : ι),
      (C' *ᵥ fun i => (τ ω i).1) (σ x) = (C *ᵥ fun i => (ω i).1) x := by
    intro ω x
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp σ]
    exact sum_congr rfl fun j _ => by rw [hσ, hτ]
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff, restrict_eq_iff]
  constructor
  · intro h i hi
    rcases i with x | x
    · have := h (Sum.inl (σ x)) (by simpa using hi)
      simpa only [sourceFamily_inl, hZ] using this
    · have := h (Sum.inr (σ x)) (by simp)
      simpa [sourceFamily_inr, hτ] using this
  · intro h i hi
    rcases i with i | i
    · simp only [inl_mem_disjSum, Finset.mem_map, Equiv.coe_toEmbedding] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      have := h (Sum.inl x) (by simpa using hx)
      simpa only [sourceFamily_inl, hZ] using this
    · obtain ⟨x, rfl⟩ := σ.surjective i
      have := h (Sum.inr x) (by simp)
      simpa [sourceFamily_inr, hτ] using this

theorem sideEntropy_submatrix (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (σ τ : ι ≃ ι)
    (S : Finset ι) :
    sideEntropy μ (C.submatrix σ τ) S = sideEntropy μ C (S.map σ.toEmbedding) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ι → ZMod p × 𝒴) ≃ (ι → ZMod p × 𝒴), ∀ ω i, ρ ω (τ i) = ω i :=
    ⟨Equiv.arrowCongr τ (Equiv.refl _), fun ω i => by simp⟩
  unfold sideEntropy setEntropy
  have h1 := entropyNats_comp_equiv ρ (prodLaw fun _ : ι => μ)
    (fun ω => fun i : ↥((S.map σ.toEmbedding).disjSum (univ : Finset ι)) =>
      sourceFamily C ω i.1)
  have hP : ∀ ω, prodLaw (fun _ : ι => μ) (ρ ω) = prodLaw (fun _ : ι => μ) ω := fun ω => by
    unfold prodLaw
    exact (Fintype.prod_equiv τ _ _ fun i => by rw [hρ]).symm
  rw [← h1, funext hP]
  have hZ : ∀ (ω : ι → ZMod p × 𝒴) (x : ι),
      (C *ᵥ fun i => (ρ ω i).1) (σ x) = (C.submatrix σ τ *ᵥ fun i => (ω i).1) x := by
    intro ω x
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Equiv.sum_comp τ]
    exact sum_congr rfl fun j _ => by rw [hρ]
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff, restrict_eq_iff]
  constructor
  · intro h i hi
    rcases i with i | i
    · simp only [inl_mem_disjSum, Finset.mem_map, Equiv.coe_toEmbedding] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      have := h (Sum.inl x) (by simpa using hx)
      simpa only [sourceFamily_inl, hZ] using this
    · obtain ⟨x, rfl⟩ := τ.surjective i
      have := h (Sum.inr x) (by simp)
      simpa [sourceFamily_inr, hρ] using this
  · intro h i hi
    rcases i with x | x
    · have := h (Sum.inl (σ x)) (by simpa using hi)
      simpa only [sourceFamily_inl, hZ] using this
    · have := h (Sum.inr (τ x)) (by simp)
      simpa [sourceFamily_inr, hρ] using this

theorem outputEntropy_equiv (μ : ZMod p × 𝒴 → ℝ) {C : Matrix ι ι (ZMod p)}
    {C' : Matrix ι' ι' (ZMod p)} (σ : ι ≃ ι') (hσ : ∀ i j, C' (σ i) (σ j) = C i j)
    (S : Finset ι) : outputEntropy μ C' (S.map σ.toEmbedding) = outputEntropy μ C S := by
  have h0 := sideEntropy_equiv μ σ hσ ∅
  rw [map_empty] at h0
  unfold outputEntropy
  rw [sideEntropy_equiv μ σ hσ S, h0]

theorem outputEntropy_submatrix (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (σ τ : ι ≃ ι)
    (S : Finset ι) :
    outputEntropy μ (C.submatrix σ τ) S = outputEntropy μ C (S.map σ.toEmbedding) := by
  unfold outputEntropy
  rw [sideEntropy_submatrix, sideEntropy_submatrix, map_empty]

omit [DecidableEq ι] in
theorem meanValue_map (f : Finset ι' → ℝ) (σ : ι ≃ ι') (s : ℝ) :
    meanValue (fun S : Finset ι => f (S.map σ.toEmbedding)) s = meanValue f s := by
  classical
  unfold meanValue
  rw [← bern_finsetCongr σ s f, Fintype.card_congr σ]

theorem meanGradient_map (f : Finset ι' → ℝ) (σ : ι ≃ ι') (s : ℝ) :
    meanGradient (fun S : Finset ι => f (S.map σ.toEmbedding)) s = meanGradient f s := by
  unfold meanGradient
  rw [Fintype.card_congr σ, ← Equiv.sum_comp σ (fun x => bern s univ (grad f x))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [bern_finsetCongr σ s (grad f (σ x))]
  congr 1
  funext S
  simp only [grad, map_insert, map_erase, Equiv.coe_toEmbedding]

theorem meanValue_submatrix (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (σ τ : ι ≃ ι)
    (s : ℝ) :
    meanValue (outputEntropy μ (C.submatrix σ τ)) s = meanValue (outputEntropy μ C) s := by
  have h : outputEntropy μ (C.submatrix σ τ) = fun S => outputEntropy μ C (S.map σ.toEmbedding) :=
    funext fun S => outputEntropy_submatrix μ C σ τ S
  rw [h, meanValue_map]

theorem meanGradient_submatrix (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (σ τ : ι ≃ ι)
    (s : ℝ) :
    meanGradient (outputEntropy μ (C.submatrix σ τ)) s = meanGradient (outputEntropy μ C) s := by
  have h : outputEntropy μ (C.submatrix σ τ) = fun S => outputEntropy μ C (S.map σ.toEmbedding) :=
    funext fun S => outputEntropy_submatrix μ C σ τ S
  rw [h, meanGradient_map]

end Relabel

section Statement

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entropy_eq_entropyNats {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] (b : ℝ)
    (P : Ω → ℝ) (f : Ω → β) : Statements.entropy b P f = entropyNats P f / Real.log b :=
  rfl

theorem sideEntropy_eq_pair (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (S : Finset ι) :
    sideEntropy μ C S = entropyNats (prodLaw fun _ : ι => μ)
      (fun ω => ((fun x : S => (C *ᵥ fun y => (ω y).1) x), fun y => (ω y).2)) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff]
  simp only [Prod.mk.injEq, funext_iff, Subtype.forall]
  constructor
  · intro h
    exact ⟨fun x hx => by simpa [sourceFamily_inl] using h (Sum.inl x) (by simp [hx]),
      fun y => by simpa [sourceFamily_inr] using h (Sum.inr y) (by simp)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases i with x | x
    · simp only [inl_mem_disjSum] at hi
      simp [sourceFamily_inl, h1 x hi]
    · simp [sourceFamily_inr, h2 x]

theorem sideEntropy_empty_eq (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) :
    sideEntropy μ C ∅ = entropyNats (prodLaw fun _ : ι => μ) (fun ω => fun y => (ω y).2) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff]
  simp only [funext_iff]
  constructor
  · intro h y
    simpa [sourceFamily_inr] using h (Sum.inr y) (by simp)
  · intro h i hi
    rcases i with x | x
    · simp at hi
    · simp [sourceFamily_inr, h x]

theorem sideEntropy_insert_eq_pair (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p))
    (S : Finset ι) (x : ι) :
    sideEntropy μ C (insert x S) = entropyNats (prodLaw fun _ : ι => μ)
      (fun ω => ((C *ᵥ fun y => (ω y).1) x,
        ((fun y : S.erase x => (C *ᵥ fun y => (ω y).1) y), fun y => (ω y).2))) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff]
  simp only [Prod.mk.injEq, funext_iff, Subtype.forall, mem_erase]
  constructor
  · intro h
    refine ⟨by simpa [sourceFamily_inl] using h (Sum.inl x) (by simp), fun z hz => ?_,
      fun y => ?_⟩
    · simpa [sourceFamily_inl] using h (Sum.inl z) (by simp [hz.2])
    · simpa [sourceFamily_inr] using h (Sum.inr y) (by simp)
  · rintro ⟨h1, h2, h3⟩ i hi
    rcases i with z | z
    · simp only [inl_mem_disjSum, mem_insert] at hi
      by_cases hzx : z = x
      · subst hzx
        simp [sourceFamily_inl, h1]
      · simp [sourceFamily_inl, h2 z ⟨hzx, hi.resolve_left hzx⟩]
    · simp [sourceFamily_inr, h3 z]

theorem condEntropy_eq_outputEntropy (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p))
    (S : Finset ι) :
    Statements.condEntropy p (prodLaw fun _ : ι => μ)
      (fun ω => fun x : S => (C *ᵥ fun y => (ω y).1) x) (fun ω => fun y => (ω y).2) =
      outputEntropy μ C S := by
  rw [Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, outputEntropy,
    sideEntropy_eq_pair, sideEntropy_empty_eq, sub_div]

theorem condEntropy_eq_grad (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (S : Finset ι)
    (x : ι) :
    Statements.condEntropy p (prodLaw fun _ : ι => μ) (fun ω => (C *ᵥ fun y => (ω y).1) x)
      (fun ω => ((fun y : S.erase x => (C *ᵥ fun y => (ω y).1) y), fun y => (ω y).2)) =
      grad (outputEntropy μ C) x S := by
  rw [Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, grad, outputEntropy,
    outputEntropy, sideEntropy_insert_eq_pair, sideEntropy_eq_pair μ C (S.erase x)]
  ring

theorem kronPow_finFunctionFinEquiv {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod p)) (k : ℕ)
    (i j : Fin k → Fin d) :
    B0061.Statements.kronPow A k (finFunctionFinEquiv i) (finFunctionFinEquiv j) =
      wordKron A k i j := by
  simp [B0061.Statements.kronPow, wordKron]

theorem meanOutputEntropy_eq {d : ℕ} (μ : ZMod p × 𝒴 → ℝ) (A : Matrix (Fin d) (Fin d) (ZMod p))
    (k : ℕ) (s : ℝ) :
    Statements.meanOutputEntropy p A μ k s = meanValue (outputEntropy μ (wordKron A k)) s := by
  have hK : outputEntropy μ (wordKron A k) = fun S => outputEntropy μ
      (B0061.Statements.kronPow A k) (S.map finFunctionFinEquiv.toEmbedding) :=
    funext fun S => (outputEntropy_equiv μ finFunctionFinEquiv
      (kronPow_finFunctionFinEquiv A k) S).symm
  rw [hK, meanValue_map]
  unfold Statements.meanOutputEntropy meanValue bern
  rw [Fintype.card_fin, Nat.cast_pow, powerset_univ, card_univ, Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [show (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x)) = prodLaw fun _ => μ from rfl,
    condEntropy_eq_outputEntropy]
  rfl

theorem meanConditionalOutputEntropy_eq {d : ℕ} (μ : ZMod p × 𝒴 → ℝ)
    (A : Matrix (Fin d) (Fin d) (ZMod p)) (k : ℕ) (s : ℝ) :
    Statements.meanConditionalOutputEntropy p A μ k s =
      meanGradient (outputEntropy μ (wordKron A k)) s := by
  have hK : outputEntropy μ (wordKron A k) = fun S => outputEntropy μ
      (B0061.Statements.kronPow A k) (S.map finFunctionFinEquiv.toEmbedding) :=
    funext fun S => (outputEntropy_equiv μ finFunctionFinEquiv
      (kronPow_finFunctionFinEquiv A k) S).symm
  rw [hK, meanGradient_map]
  unfold Statements.meanConditionalOutputEntropy meanGradient bern
  rw [Fintype.card_fin, Nat.cast_pow]
  congr 1
  simp only [powerset_univ, card_univ, Fintype.card_fin]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x)) = prodLaw fun _ => μ from rfl,
    condEntropy_eq_grad]
  rfl

end Statement

section Reduction

variable {K : Type*} [Field K] {d : ℕ}

theorem isMonomial_of_submatrix {A : Matrix (Fin d) (Fin d) K} (e₁ e₂ : Fin d ≃ Fin d)
    (h : B0034.Statements.IsMonomial (A.submatrix e₁ e₂)) : B0034.Statements.IsMonomial A := by
  obtain ⟨hr, hc⟩ := h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨j', hj', hu⟩ := hr (e₁.symm i)
    refine ⟨e₂ j', by simpa using hj', fun j hj => ?_⟩
    have := hu (e₂.symm j) (by simpa using hj)
    rw [← this, Equiv.apply_symm_apply]
  · obtain ⟨i', hi', hu⟩ := hc (e₂.symm j)
    refine ⟨e₁ i', by simpa using hi', fun i hi => ?_⟩
    have := hu (e₁.symm i) (by simpa using hi)
    rw [← this, Equiv.apply_symm_apply]

theorem isUnit_submatrix_equiv {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (e₁ e₂ : Fin d ≃ Fin d) : IsUnit (A.submatrix e₁ e₂) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h : A.submatrix e₁ e₂ * A⁻¹.submatrix e₂ e₁ = 1 := by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hdet, submatrix_one_equiv]
  refine (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_exists_inv.2 ⟨(A⁻¹.submatrix e₂ e₁).det, ?_⟩)
  rw [← det_mul, h, det_one]

theorem wordKron_submatrix (A : Matrix (Fin d) (Fin d) K) (e₁ e₂ : Fin d ≃ Fin d) (k : ℕ) :
    wordKron (A.submatrix e₁ e₂) k = (wordKron A k).submatrix
      (Equiv.arrowCongr (Equiv.refl (Fin k)) e₁) (Equiv.arrowCongr (Equiv.refl (Fin k)) e₂) := by
  ext x y
  simp [wordKron]

end Reduction

section Main

theorem triangularKroneckerOutputs : Statements.TriangularKroneckerOutputs := by
  rintro p _ d A 𝒴 _ _ μ hA hmono ⟨σ, τ, hBT⟩ hμ
  have hμ' : IsLaw μ := hμ
  have hlow : ∀ i j, i < j →
      A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ) i j = 0 :=
    fun i j hij => hBT (Fin.rev_lt_rev.2 hij)
  have hA' := isUnit_submatrix_equiv hA (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)
  have hmono' : ¬ B0034.Statements.IsMonomial
      (A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)) :=
    fun h => hmono (isMonomial_of_submatrix _ _ h)
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hmono (by
    subst h
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩)
  have hF := isKroneckerFamily_outputEntropy hμ' hA' hlow hmono'
  have hc : (0 : ℝ) < 1 / (256 * (p : ℝ) ^ 5) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hH : Statements.condEntropy p μ Prod.fst Prod.snd = sourceEntropy μ := by
    have h : entropyNats μ (fun ω : ZMod p × 𝒴 => (ω.1, ω.2)) = entropyNats μ id :=
      entropyNats_congr μ fun ω ω' => Iff.rfl
    rw [Statements.condEntropy, entropy_eq_entropyNats, entropy_eq_entropyNats, h, sourceEntropy,
      sub_div]
  have hmean : ∀ k s, Statements.meanOutputEntropy p A μ k s =
      meanValue (outputEntropy μ
        (wordKron (A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)) k)) s := by
    intro k s
    rw [meanOutputEntropy_eq, wordKron_submatrix, meanValue_submatrix]
  have hcond : ∀ k s, Statements.meanConditionalOutputEntropy p A μ k s =
      meanGradient (outputEntropy μ
        (wordKron (A.submatrix (Fin.revPerm.trans σ) (Fin.revPerm.trans τ)) k)) s := by
    intro k s
    rw [meanConditionalOutputEntropy_eq, wordKron_submatrix, meanGradient_submatrix]
  refine ⟨fun ε hε => ?_, fun s hs0 hs => ?_, fun s hs hs1 => ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hF.uniform_meanValue hd hc hε
    exact ⟨k₀, fun k hk s hs0 hs1 => by rw [hmean, hH]; exact hk₀ k hk s hs0 hs1⟩
  · rw [hH] at hs
    simp only [hcond]
    exact hF.tendsto_meanGradient_of_lt hd hc hs0 hs
  · rw [hH] at hs
    simp only [hcond]
    exact hF.tendsto_meanGradient_of_gt hd hc hs hs1

end Main

end B0139
