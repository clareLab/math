module

public import B0169.RankAddition
public import B0169.VanishingRestriction
public import B0169.WeightedBases
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace B0169

open Module Submodule Matrix Polynomial

variable {K : Type*} [Field K]

theorem rank_ratFunc_le [Infinite K] {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] (A B : Matrix m l K) {s : ℕ} (h : ∀ z : K, (z • A + B).rank ≤ s) :
    ((RatFunc.X : RatFunc K) • A.map (algebraMap K (RatFunc K)) +
      B.map (algebraMap K (RatFunc K))).rank ≤ s := by
  classical
  set P : Matrix m l K[X] := (Polynomial.X : K[X]) • A.map Polynomial.C + B.map Polynomial.C
  have hP : (RatFunc.X : RatFunc K) • A.map (algebraMap K (RatFunc K)) +
      B.map (algebraMap K (RatFunc K)) = P.map (algebraMap K[X] (RatFunc K)) := by
    ext i j
    simp [P, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    ring
  have hz : ∀ z : K, P.map (Polynomial.evalRingHom z) = z • A + B := by
    intro z
    ext i j
    simp [P]
    ring
  rw [hP]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, c, hdet⟩ := exists_submatrix_det_ne_zero (P.map (algebraMap K[X] (RatFunc K)))
  have e1 : ((P.map (algebraMap K[X] (RatFunc K))).submatrix r c).det =
      algebraMap K[X] (RatFunc K) (P.submatrix r c).det := by
    rw [RingHom.map_det]
    rfl
  rw [e1] at hdet
  have hq : (P.submatrix r c).det ≠ 0 := fun h0 => hdet (by rw [h0, map_zero])
  obtain ⟨z, hzq⟩ : ∃ z : K, (P.submatrix r c).det.eval z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (Polynomial.funext fun z => by rw [hall z, Polynomial.eval_zero])
  have e2 : ((z • A + B).submatrix r c).det = (P.submatrix r c).det.eval z := by
    rw [← hz z, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  have := le_rank_of_submatrix_det_ne_zero (z • A + B) r c (by rw [e2]; exact hzq)
  have := h z
  omega

variable {n : ℕ}

theorem dotProduct_mulVec_eq_zero_of_rank_le [Infinite K] (A B : Matrix (Fin n) (Fin n) K)
    (h : ∀ z : K, (z • A + B).rank ≤ A.rank) {u w : Fin n → K} (hu : u ᵥ* A = 0)
    (hw : A *ᵥ w = 0) : u ⬝ᵥ (B *ᵥ w) = 0 := by
  classical
  let P₁ : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => u i
  let P₂ : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => w i
  have h₁ : P₁ᵀ * A = 0 := by
    ext j i
    have := congrFun hu i
    simpa [P₁, Matrix.mul_apply, vecMul, dotProduct] using this
  have h₂ : A * P₂ = 0 := by
    ext i j
    have := congrFun hw i
    simpa [P₂, Matrix.mul_apply, mulVec, dotProduct] using this
  have key := add_rank_le_rank_smul_add A B P₁ P₂ h₁ h₂
  have hle := rank_ratFunc_le A B h
  have h0 : (P₁ᵀ * B * P₂).rank = 0 := by omega
  have hz := eq_zero_of_rank_eq_zero _ h0
  have e : (P₁ᵀ * B * P₂) 0 0 = u ⬝ᵥ (B *ᵥ w) := by
    simp only [Matrix.mul_apply, transpose_apply, P₁, P₂, Matrix.of_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← e, hz]
  rfl

theorem exists_basis_zero_one {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank K V) (U : Submodule K V) :
    ∃ (e : Basis ι K V) (x : ι → ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, x i = 0 → e i ∈ U) ∧
      ∑ i, x i + (finrank K U : ℝ) ≤ finrank K V := by
  classical
  obtain ⟨g, hg⟩ := exists_basis_isAdapted (E := K) {U} ∅ (Set.subsingleton_singleton.isChain)
    Set.subsingleton_empty.isChain
  let ε : ι ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq hι
  let e : Basis ι K V := g.reindex ε.symm
  have he : (e : ι → V) = g ∘ ε := by
    simp only [e, Basis.coe_reindex, Equiv.symm_symm]
  have hU : IsAdapted e U := by
    rw [he]
    exact isAdapted_comp_equiv g ε U (hg U (Or.inl rfl))
  refine ⟨e, fun i => if e i ∈ U then 0 else 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : e i ∈ U <;> simp [h]
  · by_contra h
    simp [h] at hi
  · have h1 : finrank K U ≤ Fintype.card {i // e i ∈ U} := by
      have h2 := finrank_span_eq_card (e.linearIndependent.comp
        (Subtype.val : {i // e i ∈ U} → ι) Subtype.val_injective)
      rw [← h2]
      apply Submodule.finrank_mono
      refine hU.trans (le_of_eq ?_)
      rw [Set.range_comp, Subtype.range_coe_subtype]
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i => e i ∈ U)
    rw [Finset.card_univ, hι] at h3
    rw [Fintype.card_subtype] at h1
    have h4 : ∑ i, (if e i ∈ U then (0 : ℝ) else 1) =
        ((Finset.univ.filter fun i => ¬ e i ∈ U).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : e i ∈ U <;> simp [h]
    rw [h4]
    have h5 : ((Finset.univ.filter fun i => e i ∈ U).card : ℝ) +
        ((Finset.univ.filter fun i => ¬ e i ∈ U).card : ℝ) = finrank K V := by
      exact_mod_cast h3
    have h6 : (finrank K U : ℝ) ≤ ((Finset.univ.filter fun i => e i ∈ U).card : ℝ) := by
      exact_mod_cast h1
    linarith

variable {F : Type*} [Field F] {k : ℕ} [Algebra F K]

theorem exists_isFeasible_of_rank_le [Infinite K] (T : Fin k → Matrix (Fin n) (Fin n) F)
    (C : ℕ) (hC : 0 < C) (D : Submodule K (Fin k → K)) (hD : D ≠ ⊥)
    (hrk : ∀ c ∈ D, (specialise T c).rank ≤ C * finrank K D) :
    ∃ Φ : WeightedBases k n K, IsFeasible T (1 / (4 * C)) (k - 1 / 2) Φ := by
  classical
  set t := finrank K D
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.2 fun h => hD (Submodule.finrank_eq_zero.1 h)
  have hbdd : BddAbove {r | ∃ c ∈ D, (specialise T c).rank = r} :=
    ⟨n, fun r ⟨c, _, hr⟩ => hr ▸ (Matrix.rank_le_width _).trans (by simp)⟩
  have hne : {r | ∃ c ∈ D, (specialise T c).rank = r}.Nonempty := ⟨_, 0, D.zero_mem, rfl⟩
  obtain ⟨c₀, hc₀, hs⟩ := Nat.sSup_mem hne hbdd
  set A := specialise T c₀
  have hmax : ∀ c ∈ D, (specialise T c).rank ≤ A.rank := fun c hc => by
    rw [hs]
    exact le_csSup hbdd ⟨c, hc, rfl⟩
  have hpencil : ∀ c ∈ D, ∀ z : K, (z • A + specialise T c).rank ≤ A.rank := by
    intro c hc z
    have e : z • A + specialise T c = specialise T (z • c₀ + c) := by
      rw [specialise_add]
      congr 1
      exact (specialise_mul_left T z c₀).symm
    rw [e]
    exact hmax _ (D.add_mem (D.smul_mem z hc₀) hc)
  have hRk : finrank K (LinearMap.ker A.mulVecLin) + A.rank = n := by
    have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at this
    have e : A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl
    omega
  have hLk : finrank K (LinearMap.ker Aᵀ.mulVecLin) + A.rank = n := by
    have := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at this
    have e : Aᵀ.rank = finrank K (LinearMap.range Aᵀ.mulVecLin) := rfl
    rw [Matrix.rank_transpose] at e
    omega
  have hvan : ∀ c ∈ D, ∀ u ∈ LinearMap.ker Aᵀ.mulVecLin, ∀ w ∈ LinearMap.ker A.mulVecLin,
      u ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
    intro c hc u hu w hw
    have hu' : u ᵥ* A = 0 := by
      rw [← Matrix.mulVec_transpose]
      exact hu
    exact dotProduct_mulVec_eq_zero_of_rank_le A _ (hpencil c hc) hu' hw
  obtain ⟨e, x, hx01, hxD, hxsum⟩ := exists_basis_zero_one (ι := Fin k)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun]) D
  obtain ⟨r, y, hy01, hyL, hysum⟩ := exists_basis_zero_one (ι := Fin n)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun]) (LinearMap.ker Aᵀ.mulVecLin)
  obtain ⟨q, z, hz01, hzR, hzsum⟩ := exists_basis_zero_one (ι := Fin n)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun]) (LinearMap.ker A.mulVecLin)
  rw [Module.finrank_fin_fun] at hxsum hysum hzsum
  have nn : ∀ {ι : Type} (w : ι → ℝ), (∀ i, w i = 0 ∨ w i = 1) → ∀ i, 0 ≤ w i := by
    intro ι w hw i
    rcases hw i with h | h <;> simp [h]
  refine ⟨⟨e, r, q, x, y, z⟩, ?_, ⟨nn x hx01, nn y hy01, nn z hz01⟩, ?_⟩
  · intro i a b hlt
    simp only at hlt ⊢
    have h0 : ∀ (s s' s'' : ℝ), (s = 0 ∨ s = 1) → 0 ≤ s' → 0 ≤ s'' → s + s' + s'' < 1 → s = 0 := by
      intro s s' s'' hs hs' hs'' hlt
      rcases hs with h | h
      · exact h
      · linarith
    have hxi := h0 _ _ _ (hx01 i) (nn y hy01 a) (nn z hz01 b) hlt
    have hya := h0 (y a) (x i) (z b) (hy01 a) (nn x hx01 i) (nn z hz01 b) (by linarith)
    have hzb := h0 (z b) (x i) (y a) (hz01 b) (nn x hx01 i) (nn y hy01 a) (by linarith)
    exact hvan _ (hxD i hxi) _ (hyL a hya) _ (hzR b hzb)
  · simp only [WeightedBases.cost]
    have hAs : (A.rank : ℝ) ≤ C * t := by
      have := hrk c₀ hc₀
      exact_mod_cast this
    have hRk' : (finrank K (LinearMap.ker A.mulVecLin) : ℝ) + A.rank = n := by
      exact_mod_cast hRk
    have hLk' : (finrank K (LinearMap.ker Aᵀ.mulVecLin) : ℝ) + A.rank = n := by
      exact_mod_cast hLk
    have hyz : ∑ a, y a + ∑ b, z b ≤ 2 * C * t := by linarith
    have hCr : (0 : ℝ) < 4 * C := by positivity
    have h1 : 1 / (4 * C) * (∑ a, y a + ∑ b, z b) ≤ 1 / (4 * C) * (2 * C * t) :=
      mul_le_mul_of_nonneg_left hyz (by positivity)
    have h2 : 1 / (4 * (C : ℝ)) * (2 * C * t) = t / 2 := by
      field_simp
      ring
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith

end B0169
