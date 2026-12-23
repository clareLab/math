module

public import B0059.Basic.Sums
public import B0059.ZeroSwap.Defs

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

def msgWitness (d k : ℕ) (N : Op (TensorIndex d k × TensorIndex d k)) : ℂ :=
  ∑ a ∈ msgs d k, ∑ b ∈ msgs d k, ∑ c, N (matrixUnit (origin d k, a) (origin d k, b)) (a, c) (b, c)

def restrictMsgs (d k : ℕ) (v : TensorIndex d k → ℂ) : TensorIndex d k → ℂ :=
  fun a => if a ∈ msgs d k then v a else 0

theorem msgWitness_isSumLinear (d k : ℕ) : IsSumLinear (msgWitness d k) :=
  IsSumLinear.sum (msgs d k) fun a => IsSumLinear.sum (msgs d k) fun b =>
    IsSumLinear.sum Finset.univ fun c =>
      isSumLinear_entry (matrixUnit (origin d k, a) (origin d k, b)) (a, c) (b, c)

theorem msgWitness_zeroSwap (d k : ℕ) :
    msgWitness d k (fun X => zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ) =
      (d : ℂ) ^ (2 * k) := by
  have h : ∀ a b c : TensorIndex d k,
      (zeroSwapPower d k * matrixUnit (origin d k, a) (origin d k, b) * (zeroSwapPower d k)ᴴ)
        (a, c) (b, c) = if c = origin d k then 1 else 0 := by
    intro a b c
    rw [show zeroSwapPower d k * matrixUnit (origin d k, a) (origin d k, b) * (zeroSwapPower d k)ᴴ =
      Ad (zeroSwapPower d k) (matrixUnit (origin d k, a) (origin d k, b)) from rfl,
      ad_matrixUnit_apply, zeroSwapPower_eq]
    simp only [zeroSwapMap_origin, Prod.mk.injEq, true_and]
    by_cases hc : c = origin d k <;> simp [hc]
  simp only [msgWitness, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    card_msgs, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem mulVec_restrictMsgs (d k : ℕ) (L : Matrix (TensorIndex d k) (TensorIndex d k) ℂ)
    (v : TensorIndex d k → ℂ) (c : TensorIndex d k) :
    (L *ᵥ restrictMsgs d k v) c = ∑ a ∈ msgs d k, L c a * v a := by
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (msgs d k))]
  · exact Finset.sum_congr rfl fun a ha => by rw [restrictMsgs, ite_eq_left ha]
  · intro a _ ha
    rw [restrictMsgs, ite_eq_right ha, mul_zero]

theorem msgWitness_ad (d k : ℕ) (K L : Matrix (TensorIndex d k) (TensorIndex d k) ℂ) :
    msgWitness d k (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      (sqNorm (L *ᵥ restrictMsgs d k (fun a => K a (origin d k))) : ℂ) := by
  have h : ∀ a b c : TensorIndex d k, ((K ⊗ₖ L) * matrixUnit (origin d k, a) (origin d k, b) *
      (K ⊗ₖ L)ᴴ) (a, c) (b, c) = (L c a * K a (origin d k)) * star (L c b * K b (origin d k)) := by
    intro a b c
    rw [show (K ⊗ₖ L) * matrixUnit (origin d k, a) (origin d k, b) * (K ⊗ₖ L)ᴴ =
      Ad (K ⊗ₖ L) (matrixUnit (origin d k, a) (origin d k, b)) from rfl, ad_matrixUnit_apply,
      kronecker_apply, kronecker_apply, mul_comm (K a (origin d k)) (L c a),
      mul_comm (K b (origin d k)) (L c b)]
  have e : ∀ c, ((‖(L *ᵥ restrictMsgs d k fun a => K a (origin d k)) c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ msgs d k, ∑ b ∈ msgs d k,
        (L c a * K a (origin d k)) * star (L c b * K b (origin d k)) := by
    intro c
    rw [← mul_star_self_eq, mulVec_restrictMsgs, star_sum, Finset.sum_mul_sum]
  simp only [msgWitness, h]
  rw [sqNorm, Complex.ofReal_sum]
  simp only [e]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem sqNorm_restrict_le (d k : ℕ) (K : Matrix (TensorIndex d k) (TensorIndex d k) ℂ) :
    sqNorm (restrictMsgs d k fun a => K a (origin d k)) ≤
      sqNorm (K *ᵥ Pi.single (origin d k) 1) := by
  rw [Matrix.mulVec_single_one]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ msgs d k
  · have h1 : restrictMsgs d k (fun x => K x (origin d k)) a = K a (origin d k) := by
      simp [restrictMsgs, ha]
    rw [h1]
    exact le_rfl
  · have h0 : restrictMsgs d k (fun x => K x (origin d k)) a = 0 := by
      simp [restrictMsgs, ha]
    rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity

theorem msgWitness_loStar (d k : ℕ) {G : Op (TensorIndex d k × TensorIndex d k)}
    (hG : IsLOStar G) :
    ‖msgWitness d k G‖ ≤ 1 := by
  obtain ⟨r, s, K, L, a, hK, hL, ha, hGX⟩ := hG
  have h2 : ∀ p : ℕ × ℕ, msgWitness d k (fun X => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) =
        (a p.1 p.2 : ℂ) * ∑ l, ∑ m, ((sqNorm (L p.2 m *ᵥ
          restrictMsgs d k (fun x => K p.1 l x (origin d k))) : ℝ) : ℂ) := by
    intro p
    rw [(msgWitness_isSumLinear d k).map_ad_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => msgWitness_ad d k _ _
  have h1 := (msgWitness_isSumLinear d k).map_hasSum hGX
  simp only [h2] at h1
  refine norm_le_one_of_majorant (g := fun p => ∑ l, ∑ m, sqNorm (L p.2 m *ᵥ
    restrictMsgs d k (fun x => K p.1 l x (origin d k)))) (fun p => ?_) (fun F => ?_)
    (fun p => ?_) h1
  · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => sqNorm_nonneg _
  · classical
    calc ∑ p ∈ F, ∑ l, ∑ m, sqNorm (L p.2 m *ᵥ restrictMsgs d k (fun x => K p.1 l x (origin d k)))
        ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ∑ l, ∑ m,
            sqNorm (L p.2 m *ᵥ restrictMsgs d k (fun x => K p.1 l x (origin d k))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => sqNorm_nonneg _
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
            Finset.mem_image_of_mem _ hp⟩
      _ = ∑ i ∈ F.image Prod.fst, ∑ l, ∑ j ∈ F.image Prod.snd, ∑ m,
            sqNorm (L j m *ᵥ restrictMsgs d k (fun x => K i l x (origin d k))) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ F.image Prod.fst, ∑ l, sqNorm (restrictMsgs d k (fun x => K i l x (origin d k))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => instr_finset_le hL _ _
      _ ≤ ∑ i ∈ F.image Prod.fst, ∑ l, sqNorm (K i l *ᵥ Pi.single (origin d k) 1) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => sqNorm_restrict_le d k _
      _ ≤ sqNorm (Pi.single (origin d k) (1 : ℂ) : TensorIndex d k → ℂ) := instr_finset_le hK _ _
      _ = 1 := sqNorm_single _
  · rw [norm_mul]
    simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => sqNorm_nonneg _)]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
      sqNorm_nonneg _) (ha p.1 p.2)

theorem zeroSwap_lower (d k m : ℕ) (c : Fin m → ℝ)
    (G : Fin m → Op (TensorIndex d k × TensorIndex d k))
    (hG : ∀ t, IsLOStar (G t))
    (hdec : ∀ X, zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ = ∑ t, (c t : ℂ) • G t X) :
    (d : ℝ) ^ (2 * k) ≤ ∑ t, |c t| :=
  cost_ge (msgWitness_isSumLinear d k) IsLOStar (fun _ h => msgWitness_loStar d k h)
    (by rw [msgWitness_zeroSwap, Complex.ofReal_pow, Complex.ofReal_natCast]) c G hG hdec

end

end B0059
