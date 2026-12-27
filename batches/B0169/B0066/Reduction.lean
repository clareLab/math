module

public import B0066.Pairing
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0066

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def commonKernel {s : ℕ} (ψ : Fin s → Module.Dual K V) : Submodule K V :=
  ⨅ t, LinearMap.ker (ψ t)

theorem mem_commonKernel {s : ℕ} {ψ : Fin s → Module.Dual K V} {v : V} :
    v ∈ commonKernel ψ ↔ ∀ t, ψ t v = 0 := by
  simp [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker]

theorem inf_commonKernel_append (W : Submodule K V) {s s' : ℕ} (ψ : Fin s → Module.Dual K V)
    (ψ' : Fin s' → Module.Dual K V) :
    W ⊓ commonKernel (Fin.append ψ ψ') = W ⊓ commonKernel ψ ⊓ commonKernel ψ' := by
  ext v
  simp only [Submodule.mem_inf, mem_commonKernel, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right, and_assoc]

theorem exists_independent_subfamily {ι : Type} [DecidableEq ι] (W : Submodule K V)
    (α : ι → Module.Dual K V) (S : Finset ι) :
    ∃ I ⊆ S, (∀ c : ι → K, (∀ y ∈ W, ∑ s ∈ I, c s * α s y = 0) → ∀ s ∈ I, c s = 0) ∧
      ∀ i ∈ S, ∃ μ : ι → K, ∀ y ∈ W, α i y = ∑ s ∈ I, μ s * α s y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert j S hj ih =>
    obtain ⟨I, hIS, hind, hspan⟩ := ih
    by_cases hjI : ∃ μ : ι → K, ∀ y ∈ W, α j y = ∑ s ∈ I, μ s * α s y
    · refine ⟨I, hIS.trans (subset_insert _ _), hind, fun i hi => ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact hjI
      · exact hspan i hi
    · have hjI' : j ∉ I := fun h => hj (hIS h)
      refine ⟨insert j I, insert_subset_insert _ hIS, fun c hc => ?_, fun i hi => ?_⟩
      · have hcj : c j = 0 := by
          by_contra hne
          apply hjI
          refine ⟨fun s => -(c j)⁻¹ * c s, fun y hy => ?_⟩
          have h0 := hc y hy
          rw [sum_insert hjI'] at h0
          have e : ∑ s ∈ I, -(c j)⁻¹ * c s * α s y = -(c j)⁻¹ * ∑ s ∈ I, c s * α s y := by
            rw [mul_sum]
            exact sum_congr rfl fun s _ => by ring
          have h2 : ∑ s ∈ I, c s * α s y = -(c j * α j y) := by linear_combination h0
          rw [e, h2, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        have hI : ∀ y ∈ W, ∑ s ∈ I, c s * α s y = 0 := fun y hy => by
          have h0 := hc y hy
          rwa [sum_insert hjI', hcj, zero_mul, zero_add] at h0
        intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact hcj
        · exact hind c hI s hs
      · rcases mem_insert.1 hi with rfl | hi
        · refine ⟨fun s => if s = i then 1 else 0, fun y _ => ?_⟩
          simp [sum_insert hjI', ite_mul, sum_ite_eq', hjI']
        · obtain ⟨μ, hμ⟩ := hspan i hi
          refine ⟨fun s => if s = j then 0 else μ s, fun y hy => ?_⟩
          rw [hμ y hy, sum_insert hjI']
          simp only [↓reduceIte, zero_mul, zero_add]
          exact sum_congr rfl fun s hs => by
            simp [show s ≠ j from fun h => hjI' (h ▸ hs)]

theorem exists_reduction {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule K V)
    (α : ι → Module.Dual K V) :
    ∃ (I : Finset ι) (μ : ι → ι → K),
      (∀ y ∈ W, (∀ s ∈ I, α s y = 0) → ∀ i, α i y = 0) ∧
      ((∃ i, ∃ y ∈ W, α i y ≠ 0) → I.Nonempty) ∧
      ∀ g : ι → K, (∀ y ∈ W, ∑ i, α i y * g i = 0) → ∀ f : ι → K,
        ∑ i, f i * g i = ∑ i ∈ Iᶜ, (f i - ∑ s ∈ I, μ i s * f s) * g i := by
  obtain ⟨I, -, hind, hspan⟩ := exists_independent_subfamily W α univ
  have hμ : ∀ i, ∃ μ : ι → K, (∀ y ∈ W, α i y = ∑ s ∈ I, μ s * α s y) ∧
      (i ∈ I → ∀ s ∈ I, μ s = if s = i then 1 else 0) := by
    intro i
    by_cases hi : i ∈ I
    · refine ⟨fun s => if s = i then 1 else 0, fun y _ => ?_, fun _ s _ => rfl⟩
      simp [ite_mul, sum_ite_eq', hi]
    · obtain ⟨μ, hμ⟩ := hspan i (mem_univ i)
      exact ⟨μ, hμ, fun h => absurd h hi⟩
  choose μ hμ₁ hμ₂ using hμ
  refine ⟨I, μ, fun y hy h0 i => ?_, fun ⟨i, y, hy, hne⟩ => ?_, fun g hg f => ?_⟩
  · rw [hμ₁ i y hy]
    exact sum_eq_zero fun s hs => by rw [h0 s hs, mul_zero]
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hne (by rw [hμ₁ i y hy, sum_empty])
  · have hcoef : ∀ s ∈ I, ∑ i, g i * μ i s = 0 := by
      refine hind (fun s => ∑ i, g i * μ i s) (fun y hy => ?_)
      calc ∑ s ∈ I, (∑ i, g i * μ i s) * α s y
          = ∑ i, g i * ∑ s ∈ I, μ i s * α s y := by
            simp only [sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring
        _ = ∑ i, α i y * g i := sum_congr rfl fun i _ => by rw [← hμ₁ i y hy, mul_comm]
        _ = 0 := hg y hy
    have hgs : ∀ s ∈ I, g s = -∑ i ∈ Iᶜ, μ i s * g i := by
      intro s hs
      have h0 := hcoef s hs
      rw [← sum_add_sum_compl I] at h0
      have h1 : ∑ i ∈ I, g i * μ i s = g s := by
        rw [sum_congr rfl fun i hi => by rw [hμ₂ i hi s hs]]
        simp [mul_ite, sum_ite_eq, hs]
      rw [h1] at h0
      have h2 : ∑ i ∈ Iᶜ, g i * μ i s = ∑ i ∈ Iᶜ, μ i s * g i :=
        sum_congr rfl fun i _ => mul_comm _ _
      rw [h2] at h0
      linear_combination h0
    have hI : ∑ s ∈ I, f s * g s = -∑ i ∈ Iᶜ, ∑ s ∈ I, μ i s * f s * g i := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun s hs => ?_
      rw [hgs s hs, mul_neg, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    calc ∑ i, f i * g i = ∑ i ∈ I, f i * g i + ∑ i ∈ Iᶜ, f i * g i :=
          (sum_add_sum_compl I _).symm
      _ = -∑ i ∈ Iᶜ, ∑ s ∈ I, μ i s * f s * g i + ∑ i ∈ Iᶜ, f i * g i := by rw [hI]
      _ = ∑ i ∈ Iᶜ, (f i - ∑ s ∈ I, μ i s * f s) * g i := by
          rw [neg_add_eq_sub, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [sub_mul, sum_mul]

theorem flatteningRankLE_of_reduction_right {W U : Submodule K V} {k : Fin 3}
    {X : (Fin 4 → V) → K} {ι : Type} [Fintype ι] [DecidableEq ι]
    {F G : ι → LinearMap.BilinForm K V}
    (hX : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → X h = pairingSum k F G h) (hUW : U ≤ W)
    (I : Finset ι) (μ : ι → ι → K)
    (hFG : ∀ a b z w, z ∈ U → w ∈ U →
      ∑ i, F i a b * G i z w = ∑ i ∈ Iᶜ, (F i a b - ∑ s ∈ I, μ i s * F s a b) * G i z w) :
    FlatteningRankLE U k X (Fintype.card ι - I.card) := by
  refine ⟨{i // i ∈ Iᶜ}, inferInstance, fun i => F i - ∑ s ∈ I, μ i s • F s, fun i => G i, ?_,
    fun h hh => ?_⟩
  · rw [Fintype.card_coe, card_compl]
  · rw [hX h fun i => hUW (hh i)]
    simp only [pairingSum]
    rw [hFG _ _ _ _ (hh _) (hh _), ← sum_coe_sort Iᶜ]
    refine sum_congr rfl fun i _ => ?_
    simp [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]

theorem flatteningRankLE_of_reduction_left {W U : Submodule K V} {k : Fin 3}
    {X : (Fin 4 → V) → K} {ι : Type} [Fintype ι] [DecidableEq ι]
    {F G : ι → LinearMap.BilinForm K V}
    (hX : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → X h = pairingSum k F G h) (hUW : U ≤ W)
    (I : Finset ι) (μ : ι → ι → K)
    (hFG : ∀ a b z w, a ∈ U → b ∈ U →
      ∑ i, F i a b * G i z w = ∑ i ∈ Iᶜ, F i a b * (G i z w - ∑ s ∈ I, μ i s * G s z w)) :
    FlatteningRankLE U k X (Fintype.card ι - I.card) := by
  refine ⟨{i // i ∈ Iᶜ}, inferInstance, fun i => F i, fun i => G i - ∑ s ∈ I, μ i s • G s, ?_,
    fun h hh => ?_⟩
  · rw [Fintype.card_coe, card_compl]
  · rw [hX h fun i => hUW (hh i)]
    simp only [pairingSum]
    rw [hFG _ _ _ _ (hh _) (hh _), ← sum_coe_sort Iᶜ]
    refine sum_congr rfl fun i _ => ?_
    simp [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]

end B0066
