module

public import B0206.Embedding.Target

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base B0206.Statements

theorem countable_of_locallyFinite {A : Type} (δ : A → A → ℝ) (h : IsLocallyFiniteFn δ) :
    Countable A := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨x₀⟩⟩
  · infer_instance
  have hu : (Set.univ : Set A) = ⋃ n : ℕ, {y | δ x₀ y ≤ n} := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_ge _
  have hc : (Set.univ : Set A).Countable := by
    rw [hu]
    exact Set.countable_iUnion fun n => (h x₀ n).countable
  exact Set.countable_univ_iff.1 hc

theorem exists_step_two_model (hAbel : Auxiliary.AbelianCarnotEuclidean)
    (hEucl : Auxiliary.EuclideanIntoCarnot)
    {A : Type} {δ : A → A → ℝ} (h : EmbedsInCarnotGroup δ) :
    ∃ (D : CarnotData) (g : A → D.carrier) (c C : ℝ), 2 ≤ D.strat.step ∧ 0 < c ∧ ∀ x y,
      c * δ x y ≤ carnotCaratheodoryDist D.strat (g x) (g y) ∧
      carnotCaratheodoryDist D.strat (g x) (g y) ≤ C * δ x y := by
  obtain ⟨𝔤, _, _, _, σ, f, c, C, hc, hf⟩ := h
  by_cases h2 : 2 ≤ σ.step
  · exact ⟨{ carrier := 𝔤, strat := σ }, f, c, C, h2, hc, hf⟩
  have h1 : σ.step = 1 := by have := step_ne_zero σ; omega
  obtain ⟨n, f₁, hn, hf₁⟩ := hAbel 𝔤 σ h1
  obtain ⟨𝔥, _, _, _, τ, f₂, hτ, hf₂⟩ := hEucl n hn
  refine ⟨{ carrier := 𝔥, strat := τ }, fun x => f₂ (f₁ (f x)), c, C, hτ, hc, fun x y => ?_⟩
  have e : carnotCaratheodoryDist τ (f₂ (f₁ (f x))) (f₂ (f₁ (f y))) =
      carnotCaratheodoryDist σ (f x) (f y) := by rw [hf₂, hf₁]
  change c * δ x y ≤ carnotCaratheodoryDist τ (f₂ (f₁ (f x))) (f₂ (f₁ (f y))) ∧
    carnotCaratheodoryDist τ (f₂ (f₁ (f x))) (f₂ (f₁ (f y))) ≤ C * δ x y
  rw [e]
  exact hf x y

theorem exists_reflexive_family (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hPerm : Auxiliary.MatrixPermanence)
    (hFSF : Auxiliary.FiniteSetForests)
    (hL2 : Auxiliary.EllTwoSum) (hAbel : Auxiliary.AbelianCarnotEuclidean)
    (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hOst : FiniteDetermination) {p : ℝ} (hp : 1 < p) {K : Type} [Countable K] (A : K → Type)
    (δ : ∀ k, A k → A k → ℝ) (hmet : ∀ k, IsMetricFn (δ k)) (hlf : ∀ k, IsLocallyFiniteFn (δ k))
    (hemb : ∀ k, EmbedsInCarnotGroup (δ k)) :
    ∃ (J : Type) (_ : Countable J) (E : J → Type) (_ : ∀ j, NormedAddCommGroup (E j))
      (_ : ∀ j, NormedSpace ℝ (E j)) (_ : ∀ j, FiniteDimensional ℝ (E j)),
      (∀ j, HasForestBounds p (E j)) ∧ ∀ k, ∃ f : A k → lp E 2, IsBiLipschitz (δ k) f := by
  classical
  have hD := fun k => exists_step_two_model hAbel hEucl (hemb k)
  choose D g c C hD2 hc hgc using hD
  have hF := fun k => exists_finite_model hWN hFC hNC hPerm hFSF (D k).strat (hD2 k) hp
  choose Ak hAk hS using hF
  choose E i1 i2 i3 φ hLip h0 hlow hB using hS
  have : ∀ k, Countable (A k) := fun k => countable_of_locallyFinite (δ k) (hlf k)
  let J := Σ k, Finset (A k)
  let F : J → Type := fun j => E j.1 (j.2.image (g j.1))
  let iF1 : ∀ j, NormedAddCommGroup (F j) := fun j => i1 j.1 _
  let iF2 : ∀ j, NormedSpace ℝ (F j) := fun j => i2 j.1 _
  have iF3 : ∀ j, FiniteDimensional ℝ (F j) := fun j => i3 j.1 _
  have : ∀ j, CompleteSpace (F j) := fun j => FiniteDimensional.completeSpace ℝ (F j)
  refine ⟨J, inferInstance, F, iF1, iF2, iF3, fun j => hB j.1 _, fun k => ?_⟩
  have hk := kappa_pos hp
  have hA := hAk k
  have hM : 0 < 200 * kappa p * Ak k := mul_pos (mul_pos (by norm_num) hk) hA
  refine hOst (A k) (δ k) (hmet k) (hlf k) (lp F 2) (4 * C k * (200 * kappa p * Ak k) / c k)
    fun T => ?_
  refine ⟨fun a => lp.single 2 (⟨k, T⟩ : J) (φ k (T.image (g k)) (g k a)),
    c k / (200 * kappa p * Ak k), div_pos (hc k) hM, fun x hx y hy => ?_⟩
  beta_reduce
  rw [(hL2 J F).2.2.2.1]
  have hgx := Finset.mem_image_of_mem (g k) hx
  have hgy := Finset.mem_image_of_mem (g k) hy
  have hl := hlow k (T.image (g k)) (g k x) hgx (g k y) hgy
  have hu := hLip k (T.image (g k)) (g k x) (g k y)
  have hb := hgc k x y
  have hck := hc k
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    nlinarith
  · have e : 4 * C k * (200 * kappa p * Ak k) / c k * (c k / (200 * kappa p * Ak k)) =
        4 * C k := by
      have hc0 : c k ≠ 0 := hck.ne'
      have hM0 : 200 * kappa p * Ak k ≠ 0 := hM.ne'
      field_simp
    rw [e]
    nlinarith

theorem reflexiveTargetsFor (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hG : ForestInterpolation)
    (hPerm : Auxiliary.MatrixPermanence)
    (hType : Auxiliary.TypeFromMatrix) (hEuclid : Auxiliary.EuclidFromOrtho)
    (hL2 : Auxiliary.EllTwoSum)
    (hAbel : Auxiliary.AbelianCarnotEuclidean) (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hFSF : Auxiliary.FiniteSetForests) (hOst : FiniteDetermination) {K : Type} [Countable K]
    (A : K → Type) (δ : ∀ k, A k → A k → ℝ) (hmet : ∀ k, IsMetricFn (δ k))
    (hlf : ∀ k, IsLocallyFiniteFn (δ k)) (hemb : ∀ k, EmbedsInCarnotGroup (δ k)) :
    ReflexiveTargetsFor A δ := by
  classical
  refine ⟨?_, fun ε hε => ?_, fun ε hε hε1 => ?_⟩
  · obtain ⟨J, hJ, E, _, _, _, hB, hf⟩ := exists_reflexive_family hWN hFC hNC hPerm hFSF hL2
      hAbel hEucl hOst one_lt_two A δ hmet hlf hemb
    obtain ⟨hsep, hrefl⟩ := (hL2 J E).2.2.2.2 hJ inferInstance
    exact ⟨J, hJ, E, inferInstance, inferInstance, inferInstance, hsep, hrefl,
      fun n hn => logTarget_bound hG hEuclid hL2 E hB n hn, hf⟩
  · obtain ⟨J, hJ, E, _, _, _, hB, hf⟩ := exists_reflexive_family hWN hFC hNC hPerm hFSF hL2
      hAbel hEucl hOst (one_lt_pTypeTwo ε) A δ hmet hlf hemb
    obtain ⟨hsep, hrefl⟩ := (hL2 J E).2.2.2.2 hJ inferInstance
    obtain ⟨ht, hct⟩ := typeTwo_of_bounds hG hType hL2 E hε hB
    exact ⟨J, hJ, E, inferInstance, inferInstance, inferInstance, hsep, hrefl, ht, hct, hf⟩
  · obtain ⟨J, hJ, E, _, _, _, hB, hf⟩ := exists_reflexive_family hWN hFC hNC hPerm hFSF hL2
      hAbel hEucl hOst (one_lt_pCotypeTwo hε hε1) A δ hmet hlf hemb
    obtain ⟨hsep, hrefl⟩ := (hL2 J E).2.2.2.2 hJ inferInstance
    obtain ⟨ht, hct⟩ := cotypeTwo_of_bounds hG hType hL2 E hε hε1 hB
    exact ⟨J, hJ, E, inferInstance, inferInstance, inferInstance, hsep, hrefl, ht, hct, hf⟩

end

end B0206.Embedding
