module

public import B0206.Dual.BlockVariationBound

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

theorem isNormFun_apply_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}
    (hN : IsNormFun N) : N 0 = 0 := by
  simpa using hN.smul 0 0

theorem kFun_dualTensor_le_sharp
    (hK : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ t : ℝ, 0 < t → ∀ μ : Module.Dual ℝ E,
      kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}))
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n))
    (T : NormedForest) (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r) (n : ℕ)
    (M : Fin n → T.DualFamily) {t : ℝ} (ht : 0 < t) :
    kFun (T.dualTensorA r n) (T.dualTensorB r n) t M ≤
      2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) *
        blockVariation T r n M := by
  have hq : 1 < conj r := one_lt_conj hr
  have hN := (hFCN T).2.2 (conj r) hq.le n
  have hA' : T.dualTensorA r n = dualOf (T.tensorB (conj r) n) ∘ tensorForm T n := by
    funext N
    rw [Function.comp_apply, dualOf_tensorB T hq n, conj_conj hr]
  have hB' : T.dualTensorB r n = dualOf (T.tensorA (conj r) n) ∘ tensorForm T n := by
    funext N
    rw [Function.comp_apply, dualOf_tensorA T hq n, conj_conj hr]
  rw [hA', hB', kFun_comp_of_surjective (tensorForm T n) (tensorForm_surjective T n),
    hK _ (T.tensorB (conj r) n) (T.tensorA (conj r) n) hN.2 hN.1 t ht (tensorForm T n M)]
  refine csSup_le ⟨_, 0, ⟨by rw [isNormFun_apply_zero hN.2]; exact zero_le_one,
    by rw [isNormFun_apply_zero hN.1]; exact ht.le⟩, rfl⟩ ?_
  rintro _ ⟨F, ⟨hBF, hAF⟩, rfl⟩
  exact sum_pair_le_blockVariation_sharp T hT hr hGM M F ht hBF hAF

theorem kFun_dualTensor_le
    (hK : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ t : ℝ, 0 < t → ∀ μ : Module.Dual ℝ E,
      kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}))
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n))
    (T : NormedForest) (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r) (n : ℕ)
    (M : Fin n → T.DualFamily) {t : ℝ} (ht : 0 < t) :
    kFun (T.dualTensorA r n) (T.dualTensorB r n) t M ≤
      cCirc r * t ^ (1 - 1 / r) * blockVariation T r n M := by
  have hq : 1 < conj r := one_lt_conj hr
  have hN := (hFCN T).2.2 (conj r) hq.le n
  have hA' : T.dualTensorA r n = dualOf (T.tensorB (conj r) n) ∘ tensorForm T n := by
    funext N
    rw [Function.comp_apply, dualOf_tensorB T hq n, conj_conj hr]
  have hB' : T.dualTensorB r n = dualOf (T.tensorA (conj r) n) ∘ tensorForm T n := by
    funext N
    rw [Function.comp_apply, dualOf_tensorA T hq n, conj_conj hr]
  rw [hA', hB', kFun_comp_of_surjective (tensorForm T n) (tensorForm_surjective T n),
    hK _ (T.tensorB (conj r) n) (T.tensorA (conj r) n) hN.2 hN.1 t ht (tensorForm T n M)]
  refine csSup_le ⟨_, 0, ⟨by rw [isNormFun_apply_zero hN.2]; exact zero_le_one,
    by rw [isNormFun_apply_zero hN.1]; exact ht.le⟩, rfl⟩ ?_
  rintro _ ⟨F, ⟨hBF, hAF⟩, rfl⟩
  exact sum_pair_le_blockVariation T hT hr hGM M F ht hBF hAF

theorem blockVariationBounds
    (hK : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ t : ℝ, 0 < t → ∀ μ : Module.Dual ℝ E,
      kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}))
    (hEll : ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, NormedAddCommGroup (Y k)]
      [∀ k, NormedSpace ℝ (Y k)] [∀ k, FiniteDimensional ℝ (Y k)] (w : κ → ℕ), (∀ k, 1 ≤ w k) →
      ∀ r : ℝ, 1 < r → ∀ x : ∀ k, Y k,
        (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r) ≤
          2 ^ (1 / r) * kNorm (fun y : ∀ k, Y k => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖)
            r x)
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (hW : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p →
      IsNormFun (kNorm A B p) ∧
      (∀ f, Summable fun j : ℤ =>
        ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) ∧
      ∀ t f, 0 < t → 0 ≤ kFun A B t f ∧ kFun A B t f ≤ A f ∧ kFun A B t f ≤ t * B f)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n)) :
    ∀ T : NormedForest, T.TransferLE 2 → ∀ r : ℝ, 1 < r →
    ∃ V : ∀ n : ℕ, (Fin n → T.DualFamily) → ℝ, (∀ n M, 0 ≤ V n M) ∧
      (∀ μ : T.DualFamily, V 1 (fun _ => μ) ≤ 4 * T.circNorm r μ) ∧
      (∀ n (M : Fin n → T.DualFamily) (t : ℝ), 0 < t →
        kFun (T.dualTensorA r n) (T.dualTensorB r n) t M ≤ cCirc r * t ^ (1 - 1 / r) * V n M) ∧
      ∀ n (M : Fin n → T.DualFamily), V n M ≤ (∑ i, V 1 (fun _ => M i) ^ r) ^ (1 / r) :=
  fun T hT r hr => ⟨fun n M => blockVariation T r n M, fun _ M => blockVariation_nonneg T r M,
    fun μ => blockVariation_one_le T hT hr hEll hW μ,
    fun n M _ ht => kFun_dualTensor_le hK hGM hFCN T hT hr n M ht,
    fun _ M => blockVariation_le_sum T (zero_lt_one.trans hr) M⟩

theorem blockVariationBounds_sharp
    (hK : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ t : ℝ, 0 < t → ∀ μ : Module.Dual ℝ E,
      kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t}))
    (hEll : ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, NormedAddCommGroup (Y k)]
      [∀ k, NormedSpace ℝ (Y k)] [∀ k, FiniteDimensional ℝ (Y k)] (w : κ → ℕ), (∀ k, 1 ≤ w k) →
      ∀ r : ℝ, 1 < r → ∀ x : ∀ k, Y k,
        (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r) ≤
          2 ^ (1 / r) * kNorm (fun y : ∀ k, Y k => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖)
            r x)
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (hW : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p →
      IsNormFun (kNorm A B p) ∧
      (∀ f, Summable fun j : ℤ =>
        ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) ∧
      ∀ t f, 0 < t → 0 ≤ kFun A B t f ∧ kFun A B t f ≤ A f ∧ kFun A B t f ≤ t * B f)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n)) :
    ∀ T : NormedForest, T.TransferLE 2 → ∀ r : ℝ, 1 < r →
    ∃ V : ∀ n : ℕ, (Fin n → T.DualFamily) → ℝ, (∀ n M, 0 ≤ V n M) ∧
      (∀ μ : T.DualFamily, V 1 (fun _ => μ) ≤ 4 * T.circNorm r μ) ∧
      (∀ n (M : Fin n → T.DualFamily) (t : ℝ), 0 < t →
        kFun (T.dualTensorA r n) (T.dualTensorB r n) t M ≤
          2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) * V n M) ∧
      ∀ n (M : Fin n → T.DualFamily), V n M ≤ (∑ i, V 1 (fun _ => M i) ^ r) ^ (1 / r) :=
  fun T hT r hr => ⟨fun n M => blockVariation T r n M, fun _ M => blockVariation_nonneg T r M,
    fun μ => blockVariation_one_le T hT hr hEll hW μ,
    fun n M _ ht => kFun_dualTensor_le_sharp hK hGM hFCN T hT hr n M ht,
    fun _ M => blockVariation_le_sum T (zero_lt_one.trans hr) M⟩

end

end B0206.Dual
