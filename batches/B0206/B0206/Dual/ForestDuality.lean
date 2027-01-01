module

public import B0206.Dual.TensorDuality

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

variable (T : NormedForest)

theorem dualA_isNormFun : IsNormFun T.dualA where
  nonneg μ := Finset.sum_nonneg fun v _ => norm_nonneg _
  add_le μ ν := by
    unfold NormedForest.dualA
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => norm_add_le _ _
  smul c μ := by
    unfold NormedForest.dualA
    simp [norm_smul, Finset.mul_sum]
  eq_zero μ h := by
    funext v
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => norm_nonneg (μ v)).1 h v
      (Finset.mem_univ v))

theorem phi_zero : T.phi 0 = 0 := by
  simpa using phi_smul T 0 0

theorem phi_apply_add (μ ν : T.DualFamily) (u : T.Node) :
    T.phi (μ + ν) u = T.phi μ u + T.phi ν u := congrFun (phi_add T μ ν) u

theorem phi_apply_smul (c : ℝ) (μ : T.DualFamily) (u : T.Node) :
    T.phi (c • μ) u = c • T.phi μ u := congrFun (phi_smul T c μ) u

theorem iSup_le_add_of_le {ι : Type*} [Finite ι] (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i + c i) :
    ⨆ i, a i ≤ (⨆ i, b i) + ⨆ i, c i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ciSup_le fun i => (hab i).trans (add_le_add
      (le_ciSup (Set.finite_range _).bddAbove i) (le_ciSup (Set.finite_range _).bddAbove i))

theorem iSup_eq_zero_imp {ι : Type*} [Finite ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ⨆ i, a i = 0) (i : ι) : a i = 0 :=
  le_antisymm (h ▸ le_ciSup (Set.finite_range _).bddAbove i) (ha i)

theorem dualB_isNormFun : IsNormFun T.dualB where
  nonneg μ := Real.iSup_nonneg fun u => norm_nonneg _
  add_le μ ν := iSup_le_add_of_le _ _ _ (fun u => by
      rw [phi_apply_add]
      exact norm_add_le _ _)
  smul c μ := by
    unfold NormedForest.dualB
    simp_rw [phi_apply_smul, norm_smul, Real.norm_eq_abs]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  eq_zero μ h := by
    refine phi_injective T ?_
    rw [phi_zero]
    funext u
    exact norm_eq_zero.1 (iSup_eq_zero_imp _ (fun _ => norm_nonneg _) h u)

variable {r : ℝ} (hr : 1 ≤ r) (n : ℕ)
include hr

theorem dualTensorA_isNormFun : IsNormFun (T.dualTensorA r n) where
  nonneg M := Finset.sum_nonneg fun v _ => lp_nonneg _ _
  add_le M N := by
    unfold NormedForest.dualTensorA
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => lp_add_le hr (fun i => M i v) (fun i => N i v)
  smul c M := by
    unfold NormedForest.dualTensorA
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => lp_smul (zero_lt_one.trans_le hr) c fun i => M i v
  eq_zero M h := by
    funext i v
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => lp_nonneg r fun i => M i v).1 h v
      (Finset.mem_univ v)
    exact congrFun (lp_eq_zero (zero_lt_one.trans_le hr) hv) i

theorem dualTensorB_isNormFun : IsNormFun (T.dualTensorB r n) where
  nonneg M := Real.iSup_nonneg fun u => lp_nonneg _ _
  add_le M N := iSup_le_add_of_le _ _ _ (fun u => by
      simp only [Pi.add_apply, phi_apply_add]
      exact lp_add_le hr (fun i => T.phi (M i) u) (fun i => T.phi (N i) u))
  smul c M := by
    unfold NormedForest.dualTensorB
    show ⨆ u, (∑ i, ‖T.phi (c • M i) u‖ ^ r) ^ (1 / r) =
      |c| * ⨆ u, (∑ i, ‖T.phi (M i) u‖ ^ r) ^ (1 / r)
    simp_rw [phi_apply_smul]
    rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
    exact iSup_congr fun u => lp_smul (zero_lt_one.trans_le hr) c fun i => T.phi (M i) u
  eq_zero M h := by
    funext i
    refine phi_injective T ?_
    show T.phi (M i) = T.phi 0
    rw [phi_zero]
    funext u
    have hu := iSup_eq_zero_imp _ (fun u => lp_nonneg r fun i => T.phi (M i) u) h u
    exact congrFun (lp_eq_zero (zero_lt_one.trans_le hr) hu) i

omit hr

theorem dualCoupleNorms : ∀ T : NormedForest, IsNormFun T.dualA ∧ IsNormFun T.dualB ∧
    ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.dualTensorA r n) ∧ IsNormFun (T.dualTensorB r n) :=
  fun T => ⟨dualA_isNormFun T, dualB_isNormFun T, fun _ hr n =>
    ⟨dualTensorA_isNormFun T hr n, dualTensorB_isNormFun T hr n⟩⟩

theorem coupleDuality_transport
    (hCD : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p → ∀ μ : Module.Dual ℝ E,
      (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ ≤ dualOf (kNorm A B p) μ ∧
      dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {E' : Type}
    [AddCommGroup E'] [Module ℝ E'] (A B : E → ℝ) (hA : IsNormFun A) (hB : IsNormFun B)
    (L : E' →ₗ[ℝ] Module.Dual ℝ E) (hL : Function.Surjective L) (A' B' : E' → ℝ)
    (hA' : ∀ x, dualOf B (L x) = A' x) (hB' : ∀ x, dualOf A (L x) = B' x) (p : ℝ) (hp : 1 < p)
    (x : E') :
    (kappa p)⁻¹ * kNorm A' B' (conj p) x ≤ dualOf (kNorm A B p) (L x) ∧
      dualOf (kNorm A B p) (L x) ≤ 3 * kNorm A' B' (conj p) x := by
  have hk : kNorm A' B' (conj p) x = kNorm (dualOf B) (dualOf A) (conj p) (L x) := by
    rw [← kNorm_comp_of_surjective L hL]
    congr 1
    · funext y
      exact (hA' y).symm
    · funext y
      exact (hB' y).symm
  rw [hk]
  exact hCD E A B hA hB p hp (L x)

theorem forestDuality_general
    (hCD : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p → ∀ μ : Module.Dual ℝ E,
      (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ ≤ dualOf (kNorm A B p) μ ∧
      dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n)) :
    ∀ T : NormedForest, ∀ p : ℝ, 1 < p →
    (∀ μ, (kappa p)⁻¹ * T.circNorm (conj p) μ ≤ T.wDual p μ ∧
      T.wDual p μ ≤ 3 * T.circNorm (conj p) μ) ∧
    (∀ f, (kappa p)⁻¹ * T.wNorm (conj p) f ≤ T.circDual p f ∧
      T.circDual p f ≤ 3 * T.wNorm (conj p) f) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ M : Fin n → T.DualFamily,
      (kappa p)⁻¹ * T.circTensor (conj p) (conj s) n M ≤ T.tensorWDual p s n M ∧
      T.tensorWDual p s n M ≤ 3 * T.circTensor (conj p) (conj s) n M) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ F : Fin n → T.Family,
      (kappa p)⁻¹ * T.tensorW (conj p) (conj s) n F ≤ T.tensorCircDual p s n F ∧
      T.tensorCircDual p s n F ≤ 3 * T.tensorW (conj p) (conj s) n F) := by
  intro T p hp
  refine ⟨fun μ => ?_, fun f => ?_, fun s n hs M => ?_, fun s n hs F => ?_⟩
  · exact coupleDuality_transport hCD T.normA T.normB (hFCN T).1 (hFCN T).2.1 (pairForm T)
      (pairForm_surjective T) T.dualA T.dualB (dualOf_normB T) (dualOf_normA T) p hp μ
  · exact coupleDuality_transport hCD T.dualA T.dualB (dualA_isNormFun T) (dualB_isNormFun T)
      (pairForm T).flip (pairForm_flip_surjective T) T.normA T.normB (dualOf_dualB T)
      (dualOf_dualA T) p hp f
  · exact coupleDuality_transport hCD (T.tensorA s n) (T.tensorB s n)
      ((hFCN T).2.2 s hs.le n).1 ((hFCN T).2.2 s hs.le n).2 (tensorForm T n)
      (tensorForm_surjective T n) (T.dualTensorA (conj s) n) (T.dualTensorB (conj s) n)
      (dualOf_tensorB T hs n) (dualOf_tensorA T hs n) p hp M
  · exact coupleDuality_transport hCD (T.dualTensorA s n) (T.dualTensorB s n)
      (dualTensorA_isNormFun T hs.le n) (dualTensorB_isNormFun T hs.le n) (tensorForm T n).flip
      (tensorForm_flip_surjective T n) (T.tensorA (conj s) n) (T.tensorB (conj s) n)
      (dualOf_dualTensorB T hs n) (dualOf_dualTensorA T hs n) p hp F

theorem forestDuality
    (hCD : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p → ∀ μ : Module.Dual ℝ E,
      (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ ≤ dualOf (kNorm A B p) μ ∧
      dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ)
    (hFCN : ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n)) :
    ∀ T : NormedForest, T.TransferLE 2 → ∀ p : ℝ, 1 < p →
    (∀ μ, (kappa p)⁻¹ * T.circNorm (conj p) μ ≤ T.wDual p μ ∧
      T.wDual p μ ≤ 3 * T.circNorm (conj p) μ) ∧
    (∀ f, (kappa p)⁻¹ * T.wNorm (conj p) f ≤ T.circDual p f ∧
      T.circDual p f ≤ 3 * T.wNorm (conj p) f) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ M : Fin n → T.DualFamily,
      (kappa p)⁻¹ * T.circTensor (conj p) (conj s) n M ≤ T.tensorWDual p s n M ∧
      T.tensorWDual p s n M ≤ 3 * T.circTensor (conj p) (conj s) n M) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ F : Fin n → T.Family,
      (kappa p)⁻¹ * T.tensorW (conj p) (conj s) n F ≤ T.tensorCircDual p s n F ∧
      T.tensorCircDual p s n F ≤ 3 * T.tensorW (conj p) (conj s) n F) :=
  fun T _ => forestDuality_general hCD hFCN T

end

end B0206.Dual
