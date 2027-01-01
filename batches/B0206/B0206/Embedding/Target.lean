module

public import B0206.Embedding.FiniteSets
public import B0206.Embedding.Models
public import B0206.Embedding.Estimates

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base B0206.Statements Filter
  Topology

structure GroupModel (p : ℝ) (D : CarnotData) : Type 1 where
  space : Type
  [normed : NormedAddCommGroup space]
  [normedSpace : NormedSpace ℝ space]
  [complete : CompleteSpace space]
  map : D.carrier → space
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ x y, lower * carnotCaratheodoryDist D.strat x y ≤ ‖map x - map y‖
  le_upper : ∀ x y, ‖map x - map y‖ ≤ 4 * carnotCaratheodoryDist D.strat x y
  bounds : HasForestBounds p space

attribute [instance] GroupModel.normed GroupModel.normedSpace GroupModel.complete

theorem nonempty_groupModel (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hPerm : Auxiliary.MatrixPermanence)
    (hFSF : Auxiliary.FiniteSetForests)
    (hUlt : Auxiliary.UltraproductExists) {p : ℝ} (hp : 1 < p) (D : CarnotData)
    (h2 : 2 ≤ D.strat.step) : Nonempty (GroupModel p D) := by
  classical
  obtain ⟨A, hA, hS⟩ := exists_finite_model hWN hFC hNC hPerm hFSF D.strat h2 hp
  choose E i1 i2 i3 φ hLip h0 hlow hB using hS
  have : ∀ S, CompleteSpace (E S) := fun S => FiniteDimensional.completeSpace ℝ (E S)
  let 𝒰 : Ultrafilter (Finset D.carrier) := Ultrafilter.of atTop
  obtain ⟨Y, _, _, _, J, hJsub, hJnorm, hJmat, hJorth⟩ := hUlt (Finset D.carrier) 𝒰 E
  have hbdd : ∀ x, ∃ M, ∀ S, ‖φ S x‖ ≤ M := fun x =>
    ⟨4 * carnotCaratheodoryDist D.strat x 0, fun S => by simpa [h0 S] using hLip S x 0⟩
  have hnorm : ∀ x y, Tendsto (fun S => ‖φ S x - φ S y‖) (𝒰 : Filter (Finset D.carrier))
      (𝓝 ‖J (fun S => φ S x) - J (fun S => φ S y)‖) := by
    intro x y
    rw [← hJsub _ _ (hbdd x) (hbdd y)]
    exact hJnorm _ ⟨4 * carnotCaratheodoryDist D.strat x y, fun S => hLip S x y⟩
  have hk := kappa_pos hp
  have hc : 0 < 200 * kappa p * A := mul_pos (mul_pos (by norm_num) hk) hA
  refine ⟨GroupModel.mk (space := Y) (map := fun x => J (fun S => φ S x))
    (lower := (200 * kappa p * A)⁻¹) (lower_pos := inv_pos.2 hc) (lower_le := fun x y => ?_)
    (le_upper := fun x y => le_of_tendsto' (hnorm x y) fun S => hLip S x y)
    (bounds := ⟨fun r s K hr hs hM => hJmat r s K hr.le hs.le fun S => (hB S).1 r s K hr hs hM,
      fun N K hO => hJorth N K fun S => (hB S).2 N K hO⟩)⟩
  refine ge_of_tendsto (hnorm x y) (Ultrafilter.of_le atTop ?_)
  rw [Filter.mem_atTop_sets]
  refine ⟨{x, y}, fun S hS => ?_⟩
  have hx : x ∈ S := hS (Finset.mem_insert_self x {y})
  have hy : y ∈ S := hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Set.mem_ofPred_eq]
  rw [inv_mul_le_iff₀ hc]
  exact hlow S x hx y hy

theorem step_ne_zero {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤) :
    σ.step ≠ 0 := by
  intro h0
  have hE : IsEmpty (Fin σ.step) := by rw [h0]; infer_instance
  have htop := σ.isInternal.submodule_iSup_eq_top
  rw [iSup_of_empty] at htop
  apply σ.top_ne_bot
  rw [Submodule.eq_bot_iff]
  intro x _
  have hx : x ∈ (⊥ : Submodule ℝ 𝔤) := by rw [htop]; exact Submodule.mem_top
  exact (Submodule.mem_bot ℝ).1 hx

theorem exists_target (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hPerm : Auxiliary.MatrixPermanence)
    (hFSF : Auxiliary.FiniteSetForests)
    (hUlt : Auxiliary.UltraproductExists) (hL2 : Auxiliary.EllTwoSum)
    (hAbel : Auxiliary.AbelianCarnotEuclidean)
    (hEucl : Auxiliary.EuclideanIntoCarnot) {p : ℝ} (hp : 1 < p) :
    ∃ (ι : Type) (Y : ι → Type) (_ : ∀ i, NormedAddCommGroup (Y i))
      (_ : ∀ i, NormedSpace ℝ (Y i)) (_ : ∀ i, CompleteSpace (Y i)) (Φ : CarnotMaps (lp Y 2)),
      (∀ i, HasForestBounds p (Y i)) ∧
      ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
        (σ : Stratification 𝔤), IsCarnotEmbedding4 σ (Φ 𝔤 σ) := by
  classical
  have hne : ∀ μ : ModelIndex, Nonempty (GroupModel p μ.data) := fun μ =>
    nonempty_groupModel hWN hFC hNC hPerm hFSF hUlt hp μ.data μ.two_le_step
  let G : ∀ μ : ModelIndex, GroupModel p μ.data := fun μ => Classical.choice (hne μ)
  let Y : ModelIndex → Type := fun μ => (G μ).space
  have hsingle := fun j x y => (hL2 ModelIndex Y).2.2.2.1 j x y
  have hstep2 : ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      (σ : Stratification 𝔤), 2 ≤ σ.step → ∃ f : 𝔤 → lp Y 2, IsCarnotEmbedding4 σ f := by
    intro 𝔤 _ _ _ σ h2
    obtain ⟨μ, ψ, hψ⟩ := exists_isometry_model σ h2
    refine ⟨fun x => lp.single 2 μ ((G μ).map (ψ x)), (G μ).lower, (G μ).lower_pos,
      fun x y => ?_⟩
    rw [hsingle μ, ← hψ]
    exact ⟨(G μ).lower_le _ _, (G μ).le_upper _ _⟩
  have hiso : ∀ (𝔤 𝔥 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] [LieRing 𝔥]
      [LieAlgebra ℝ 𝔥] [FiniteDimensional ℝ 𝔥] (σ : Stratification 𝔤) (τ : Stratification 𝔥)
      (g : 𝔤 → 𝔥), (∀ x y, carnotCaratheodoryDist τ (g x) (g y) = carnotCaratheodoryDist σ x y) →
      (∃ f : 𝔥 → lp Y 2, IsCarnotEmbedding4 τ f) →
      ∃ f : 𝔤 → lp Y 2, IsCarnotEmbedding4 σ f := by
    rintro 𝔤 𝔥 _ _ _ _ _ _ σ τ g hg ⟨f, c, hc, hf⟩
    exact ⟨f ∘ g, c, hc, fun x y => by simpa only [Function.comp_apply, hg] using hf (g x) (g y)⟩
  have hemb : ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      (σ : Stratification 𝔤), ∃ f : 𝔤 → lp Y 2, IsCarnotEmbedding4 σ f := by
    intro 𝔤 _ _ _ σ
    by_cases h2 : 2 ≤ σ.step
    · exact hstep2 𝔤 σ h2
    have h1 : σ.step = 1 := by have := step_ne_zero σ; omega
    obtain ⟨h, f₁, hh, hf₁⟩ := hAbel 𝔤 σ h1
    obtain ⟨𝔥, _, _, _, τ, f₂, hτ, hf₂⟩ := hEucl h hh
    refine hiso 𝔤 𝔥 σ τ (f₂ ∘ f₁) (fun x y => ?_) (hstep2 𝔥 τ hτ)
    rw [Function.comp_apply, Function.comp_apply, hf₂, hf₁]
  refine ⟨ModelIndex, Y, inferInstance, inferInstance, inferInstance,
    fun 𝔤 _ _ _ σ => Classical.choose (hemb 𝔤 σ), fun μ => (G μ).bounds,
    fun 𝔤 _ _ _ σ => Classical.choose_spec (hemb 𝔤 σ)⟩

theorem matrixBound_of_conjugate_bounds (hG : ForestInterpolation) {p : ℝ} {E : Type}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : HasForestBounds p E) {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (h1 : 1 < conj s) (h2 : conj s < p) (h3 : p < conj r) :
    MatrixBound E r s (cRPS (conj s) p (conj r)) :=
  hE.1 r s _ hr hs fun T hT => hG.1 (conj s) p (conj r) h1 h2 h3 T hT

theorem logTarget_bound (hG : ForestInterpolation) (hEuclid : Auxiliary.EuclidFromOrtho)
    (hL2 : Auxiliary.EllTwoSum) {ι : Type} (Y : ι → Type) [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, NormedSpace ℝ (Y i)] (hY : ∀ i, HasForestBounds 2 (Y i)) (n : ℕ) (hn : 1 ≤ n) :
    LocalEuclideanLE (lp Y 2) n (10 ^ 8 * Real.log (n + 1)) := by
  classical
  have hO : ∀ N : ℕ, 1 ≤ N → OrthoBound (lp Y 2) N (2.31e7 * Real.logb 2 (N + 1)) :=
    fun N hN => (hL2 ι Y).1 N _ fun i => (hY i).2 N _ fun T hT => (hG.2.2.2.2.1 T hT N hN).1
  exact LocalEuclideanLE.mono (hEuclid.1 (lp Y 2) 2.31e7 (by norm_num) hO n hn) (logb_bound n)

theorem typeCotype_two (hG : ForestInterpolation) (hType : Auxiliary.TypeFromMatrix)
    (hL2 : Auxiliary.EllTwoSum)
    {ι : Type} (Y : ι → Type) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (hY : ∀ i, HasForestBounds 2 (Y i)) (a b : ℝ) (ha : 1 ≤ a) (ha2 : a < 2) (hb : 2 < b) :
    HasType (lp Y 2) a ∧ HasCotype (lp Y 2) b := by
  classical
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha1
    · exact ⟨1, typeConst_one _⟩
    refine ⟨_, (hL2 ι Y).2.1 a _ ha ha2.le fun i => (hType (Y i) _).2.1 a ha ha2.le
      (matrixBound_of_conjugate_bounds hG (hY i) ha1 (by norm_num) ?_ ?_ (two_lt_conj ha1 ha2))⟩
    · rw [conj_four]; norm_num
    · rw [conj_four]; norm_num
  · refine ⟨_, (hL2 ι Y).2.2.1 b _ hb.le fun i => (hType (Y i) _).2.2.2 b hb.le
      (matrixBound_of_conjugate_bounds hG (hY i) (by norm_num) (by linarith)
        (one_lt_conj (by linarith)) (conj_lt_two hb) ?_)⟩
    rw [conj_four_thirds]; norm_num

theorem logTarget (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hG : ForestInterpolation)
    (hUlt : Auxiliary.UltraproductExists)
    (hPerm : Auxiliary.MatrixPermanence) (hType : Auxiliary.TypeFromMatrix)
    (hEuclid : Auxiliary.EuclidFromOrtho)
    (hL2 : Auxiliary.EllTwoSum) (hAbel : Auxiliary.AbelianCarnotEuclidean)
    (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hFSF : Auxiliary.FiniteSetForests) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧
      (∀ n : ℕ, 1 ≤ n → LocalEuclideanLE X n (10 ^ 8 * Real.log (n + 1))) ∧
      (∀ a b : ℝ, 1 ≤ a → a < 2 → 2 < b → HasType X a ∧ HasCotype X b) := by
  obtain ⟨ι, Y, _, _, _, Φ, hY, hΦ⟩ :=
    exists_target hWN hFC hNC hPerm hFSF hUlt hL2 hAbel hEucl (p := 2) one_lt_two
  exact ⟨lp Y 2, inferInstance, inferInstance, inferInstance, Φ, hΦ,
    fun n hn => logTarget_bound hG hEuclid hL2 Y hY n hn,
    fun a b ha ha2 hb => typeCotype_two hG hType hL2 Y hY a b ha ha2 hb⟩

def pTypeTwo (ε : ℝ) : ℝ := (max (3 / 2) (conj (2 + ε)) + 2) / 2

def pCotypeTwo (ε : ℝ) : ℝ := (2 + min 3 (conj (2 - ε))) / 2

theorem one_lt_pTypeTwo (ε : ℝ) : 1 < pTypeTwo ε := by
  have : 3 / 2 ≤ max (3 / 2) (conj (2 + ε)) := le_max_left _ _
  unfold pTypeTwo
  linarith

theorem one_lt_pCotypeTwo {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 1 < pCotypeTwo ε := by
  have hq2 : 2 < conj (2 - ε) := two_lt_conj (by linarith) (by linarith)
  have : 2 < min 3 (conj (2 - ε)) := lt_min (by norm_num) hq2
  unfold pCotypeTwo
  linarith

theorem typeTwo_of_bounds (hG : ForestInterpolation) (hType : Auxiliary.TypeFromMatrix)
    (hL2 : Auxiliary.EllTwoSum) {ι : Type} (Y : ι → Type) [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, NormedSpace ℝ (Y i)] {ε : ℝ} (hε : 0 < ε)
    (hY : ∀ i, HasForestBounds (pTypeTwo ε) (Y i)) :
    HasType (lp Y 2) 2 ∧ HasCotype (lp Y 2) (2 + ε) := by
  classical
  have hq2 : conj (2 + ε) < 2 := conj_lt_two (by linarith)
  have hq1 : 3 / 2 ≤ max (3 / 2) (conj (2 + ε)) := le_max_left _ _
  have hq3 : conj (2 + ε) ≤ max (3 / 2) (conj (2 + ε)) := le_max_right _ _
  have hqlt : max (3 / 2) (conj (2 + ε)) < 2 := max_lt (by norm_num) hq2
  constructor
  · refine ⟨_, (hL2 ι Y).2.1 2 _ one_le_two le_rfl fun i => (hType (Y i) _).2.1 2 one_le_two
      le_rfl (matrixBound_of_conjugate_bounds hG (hY i) one_lt_two (by norm_num) ?_ ?_ ?_)⟩
    · rw [conj_four]; norm_num
    · rw [conj_four]; unfold pTypeTwo; linarith
    · rw [conj_two]; unfold pTypeTwo; linarith
  · refine ⟨_, (hL2 ι Y).2.2.1 (2 + ε) _ (by linarith) fun i => (hType (Y i) _).2.2.1 (2 + ε)
      (by linarith) (matrixBound_of_conjugate_bounds hG (hY i) one_lt_two (by linarith)
        (one_lt_conj (by linarith)) (by unfold pTypeTwo; linarith) ?_)⟩
    rw [conj_two]; unfold pTypeTwo; linarith

theorem cotypeTwo_of_bounds (hG : ForestInterpolation) (hType : Auxiliary.TypeFromMatrix)
    (hL2 : Auxiliary.EllTwoSum) {ι : Type} (Y : ι → Type) [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, NormedSpace ℝ (Y i)] {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hY : ∀ i, HasForestBounds (pCotypeTwo ε) (Y i)) :
    HasType (lp Y 2) (2 - ε) ∧ HasCotype (lp Y 2) 2 := by
  classical
  have hq2 : 2 < conj (2 - ε) := two_lt_conj (by linarith) (by linarith)
  have hq1 : min 3 (conj (2 - ε)) ≤ 3 := min_le_left _ _
  have hq3 : min 3 (conj (2 - ε)) ≤ conj (2 - ε) := min_le_right _ _
  have hqgt : 2 < min 3 (conj (2 - ε)) := lt_min (by norm_num) hq2
  constructor
  · refine ⟨_, (hL2 ι Y).2.1 (2 - ε) _ (by linarith) (by linarith) fun i =>
      (hType (Y i) _).1 (2 - ε) (by linarith) (by linarith)
        (matrixBound_of_conjugate_bounds hG (hY i) (by linarith) one_lt_two ?_ ?_
          (by unfold pCotypeTwo; linarith))⟩
    · rw [conj_two]; norm_num
    · rw [conj_two]; unfold pCotypeTwo; linarith
  · refine ⟨_, (hL2 ι Y).2.2.1 2 _ le_rfl fun i => (hType (Y i) _).2.2.2 2 le_rfl
      (matrixBound_of_conjugate_bounds hG (hY i) (by norm_num) one_lt_two ?_ ?_ ?_)⟩
    · rw [conj_two]; norm_num
    · rw [conj_two]; unfold pCotypeTwo; linarith
    · rw [conj_four_thirds]; unfold pCotypeTwo; linarith

theorem typeTwoTarget (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hG : ForestInterpolation)
    (hUlt : Auxiliary.UltraproductExists)
    (hPerm : Auxiliary.MatrixPermanence) (hType : Auxiliary.TypeFromMatrix)
    (hL2 : Auxiliary.EllTwoSum)
    (hAbel : Auxiliary.AbelianCarnotEuclidean) (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hFSF : Auxiliary.FiniteSetForests) (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧ HasType X 2 ∧ HasCotype X (2 + ε) := by
  obtain ⟨ι, Y, _, _, _, Φ, hY, hΦ⟩ := exists_target hWN hFC hNC hPerm hFSF hUlt hL2 hAbel hEucl
    (one_lt_pTypeTwo ε)
  exact ⟨lp Y 2, inferInstance, inferInstance, inferInstance, Φ, hΦ,
    typeTwo_of_bounds hG hType hL2 Y hε hY⟩

theorem cotypeTwoTarget (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hG : ForestInterpolation)
    (hUlt : Auxiliary.UltraproductExists)
    (hPerm : Auxiliary.MatrixPermanence) (hType : Auxiliary.TypeFromMatrix)
    (hL2 : Auxiliary.EllTwoSum)
    (hAbel : Auxiliary.AbelianCarnotEuclidean) (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hFSF : Auxiliary.FiniteSetForests) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧ HasType X (2 - ε) ∧ HasCotype X 2 := by
  obtain ⟨ι, Y, _, _, _, Φ, hY, hΦ⟩ := exists_target hWN hFC hNC hPerm hFSF hUlt hL2 hAbel hEucl
    (one_lt_pCotypeTwo hε hε1)
  exact ⟨lp Y 2, inferInstance, inferInstance, inferInstance, Φ, hΦ,
    cotypeTwo_of_bounds hG hType hL2 Y hε hε1 hY⟩

end

end B0206.Embedding
