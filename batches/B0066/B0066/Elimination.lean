module

public import B0066.Reduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace B0066

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def pairingInv : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 2, 3, 1]]

theorem pairingInv_pairingPerm : ∀ k m, pairingInv k (pairingPerm k m) = m := by decide

theorem pairingPerm_zero : ∀ k, pairingPerm k 0 = 0 := by decide

theorem pairingInv_zero : ∀ k, pairingInv k 0 = 0 := by decide

theorem two_le_pairingInv_pairingPerm_one :
    ∀ k k', k ≠ k' → 2 ≤ (pairingInv k (pairingPerm k' 1)).val := by decide

theorem pairingSum_zero {ι : Type} [Fintype ι] (F G : ι → LinearMap.BilinForm K V)
    (h : Fin 4 → V) : pairingSum 0 F G h = ∑ i, F i (h 0) (h 1) * G i (h 2) (h 3) := rfl

theorem pairingSum_one {ι : Type} [Fintype ι] (F G : ι → LinearMap.BilinForm K V)
    (h : Fin 4 → V) : pairingSum 1 F G h = ∑ i, F i (h 0) (h 2) * G i (h 1) (h 3) := rfl

theorem pairingSum_two {ι : Type} [Fintype ι] (F G : ι → LinearMap.BilinForm K V)
    (h : Fin 4 → V) : pairingSum 2 F G h = ∑ i, F i (h 0) (h 3) * G i (h 1) (h 2) := rfl

theorem vecCons_mem_of_two_le {U : Submodule K V} {x y z w : V} (hz : z ∈ U) (hw : w ∈ U)
    {m : Fin 4} (hm : 2 ≤ m.val) : ![x, y, z, w] m ∈ U := by
  fin_cases m <;> simp_all

theorem vecCons_mem {U : Submodule K V} {x y z w : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hw : w ∈ U) (m : Fin 4) : ![x, y, z, w] m ∈ U := by
  fin_cases m <;> simp_all

theorem exists_kernel_three_pairings : ∀ (N : ℕ) (W : Submodule K V)
    (X : Fin 3 → (Fin 4 → V) → K) (n : Fin 3 → ℕ), ∑ k, n k ≤ N →
    (∀ k, FlatteningRankLE W k (X k) (n k)) →
    (∀ h : Fin 4 → V, (∀ i, h i ∈ W) → ∑ k, X k h = 0) →
    ∃ (s : ℕ) (ψ : Fin s → Module.Dual K V), s ≤ ∑ k, n k ∧
      ∀ h : Fin 4 → V, (∀ i, h i ∈ W ⊓ commonKernel ψ) → ∀ k, X k h = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W X n hN hX hrel
  classical
  by_cases hzero : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → ∀ k, X k h = 0
  · exact ⟨0, Fin.elim0, Nat.zero_le _, fun h hh =>
      hzero h fun i => (Submodule.mem_inf.1 (hh i)).1⟩
  push Not at hzero
  obtain ⟨h₀, hh₀, k₀, hk₀⟩ := hzero
  simp only [FlatteningRankLE] at hX
  choose ι hι F G hcard hXFG using hX
  let α : ∀ k, ι k → Module.Dual K V := fun k i => F k i (h₀ 0)
  choose I μ hvan hne hred using fun k => exists_reduction W (α k)
  have hI₀ : (I k₀).Nonempty := by
    apply hne k₀
    rw [hXFG k₀ h₀ hh₀] at hk₀
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hk₀
    refine ⟨i, h₀ (pairingPerm k₀ 1), hh₀ _, fun h0 => hi ?_⟩
    rw [pairingPerm_zero k₀]
    simp only [α] at h0
    rw [h0, zero_mul]
  let σ := Σ k, (I k)
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let ψ₀ : Fin (Fintype.card σ) → Module.Dual K V := fun t => α (e t).1 (e t).2
  let U := W ⊓ commonKernel ψ₀
  have hUW : U ≤ W := inf_le_left
  have hcardσ : Fintype.card σ = ∑ k, (I k).card := by
    simp [σ, Fintype.card_sigma]
  have hU : ∀ v ∈ U, ∀ k i, α k i v = 0 := by
    intro v hv k i
    have hv' := Submodule.mem_inf.1 hv
    refine hvan k v hv'.1 (fun s hs => ?_) i
    have := mem_commonKernel.1 hv'.2 (e.symm ⟨k, ⟨s, hs⟩⟩)
    change (α (e (e.symm ⟨k, ⟨s, hs⟩⟩)).1 (e (e.symm ⟨k, ⟨s, hs⟩⟩)).2) v = 0 at this
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hrel' : ∀ k, ∀ y ∈ W, ∀ z ∈ U, ∀ w ∈ U, ∑ i, α k i y * G k i z w = 0 := by
    intro k y hy z hz w hw
    let h : Fin 4 → V := fun j => ![h₀ 0, y, z, w] (pairingInv k j)
    have hval : ∀ m, h (pairingPerm k m) = ![h₀ 0, y, z, w] m := fun m => by
      simp only [h, pairingInv_pairingPerm]
    have hW : ∀ j, h j ∈ W := fun j => vecCons_mem (hh₀ 0) hy (hUW hz) (hUW hw) _
    have hother : ∀ k', k' ≠ k → X k' h = 0 := by
      intro k' hk'
      rw [hXFG k' h hW, pairingSum]
      refine sum_eq_zero fun i _ => ?_
      have h1 : h (pairingPerm k' 1) ∈ U :=
        vecCons_mem_of_two_le hz hw (two_le_pairingInv_pairingPerm_one k k' hk'.symm)
      have h0 : h (pairingPerm k' 0) = h₀ 0 := by
        show ![h₀ 0, y, z, w] (pairingInv k (pairingPerm k' 0)) = h₀ 0
        rw [pairingPerm_zero, pairingInv_zero]
        rfl
      have : F k' i (h₀ 0) (h (pairingPerm k' 1)) = 0 := hU _ h1 k' i
      rw [h0, this, zero_mul]
    have hXk : X k h = 0 := by
      have hsingle := sum_eq_single (s := univ) (f := fun k' => X k' h) k
        (fun k' _ hk' => hother k' hk') (by simp)
      exact hsingle.symm.trans (hrel h hW)
    have := hXFG k h hW
    rw [hXk, pairingSum] at this
    simp only [hval] at this
    simpa [α] using this.symm
  have hred' : ∀ k, FlatteningRankLE U k (X k) (n k - (I k).card) := by
    intro k
    refine (flatteningRankLE_of_reduction_right (hXFG k) hUW (I k) (μ k) ?_).mono ?_
    · intro a b z w hz hw
      exact hred k (fun i => G k i z w) (fun y hy => hrel' k y hy z hz w hw) (fun i => F k i a b)
    · have := hcard k
      omega
  have hle : ∀ k, (I k).card ≤ n k := fun k => (card_le_univ _).trans (hcard k)
  have hpos : 1 ≤ ∑ k, (I k).card :=
    Nat.le_trans hI₀.card_pos
      (single_le_sum (f := fun k => (I k).card) (fun k _ => Nat.zero_le _) (mem_univ k₀))
  have hlt : ∑ k, (n k - (I k).card) < N := by
    simp only [Fin.sum_univ_three] at hN hpos ⊢
    have := hle 0
    have := hle 1
    have := hle 2
    omega
  obtain ⟨s', ψ', hs', hψ'⟩ := ih _ hlt U X (fun k => n k - (I k).card) le_rfl hred'
    (fun h hh => hrel h fun i => hUW (hh i))
  refine ⟨Fintype.card σ + s', Fin.append ψ₀ ψ', ?_, fun h hh k => hψ' h (fun i => ?_) k⟩
  · rw [hcardσ]
    simp only [Fin.sum_univ_three] at hs' ⊢
    have := hle 0
    have := hle 1
    have := hle 2
    omega
  · have := hh i
    rwa [inf_commonKernel_append] at this

theorem exists_kernel_transposition : ∀ (N : ℕ) (W : Submodule K V)
    (X Y : (Fin 4 → V) → K) (n n' : ℕ), n + n' ≤ N →
    FlatteningRankLE W 0 X n → FlatteningRankLE W 1 Y n' →
    (∀ h : Fin 4 → V, (∀ i, h i ∈ W) →
      X h + Y h - Y (h ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) = 0) →
    ∃ (s : ℕ) (ψ : Fin s → Module.Dual K V), s ≤ n + n' ∧
      ∀ h : Fin 4 → V, (∀ i, h i ∈ W ⊓ commonKernel ψ) → X h = 0 ∧ Y h = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W X Y n n' hN hX hY hrel
  classical
  by_cases hzero : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → X h = 0 ∧ Y h = 0
  · exact ⟨0, Fin.elim0, Nat.zero_le _, fun h hh =>
      hzero h fun i => (Submodule.mem_inf.1 (hh i)).1⟩
  push Not at hzero
  obtain ⟨h₀, hh₀, hne₀⟩ := hzero
  obtain ⟨ι, _, F, G, hc, hXFG⟩ := hX
  obtain ⟨ι', _, F', G', hc', hYFG⟩ := hY
  let α : ι → Module.Dual K V := fun i => G i (h₀ 2)
  let β : ι' → Module.Dual K V := fun j => (F' j).flip (h₀ 2)
  obtain ⟨I, μ, hvanα, hneα, hredα⟩ := exists_reduction W α
  obtain ⟨J, ν, hvanβ, hneβ, hredβ⟩ := exists_reduction W β
  have hpos : 1 ≤ I.card + J.card := by
    by_cases hX0 : X h₀ = 0
    · have hY0 := hne₀ hX0
      rw [hYFG h₀ hh₀, pairingSum_one] at hY0
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hY0
      have : J.Nonempty := hneβ ⟨j, h₀ 0, hh₀ 0, fun h0 => hj (by
        simp only [β, LinearMap.flip_apply] at h0
        rw [h0, zero_mul])⟩
      have := this.card_pos
      omega
    · rw [hXFG h₀ hh₀, pairingSum_zero] at hX0
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hX0
      have : I.Nonempty := hneα ⟨i, h₀ 3, hh₀ 3, fun h0 => hi (by
        simp only [α] at h0
        rw [h0, mul_zero])⟩
      have := this.card_pos
      omega
  let e : Fin (Fintype.card (I ⊕ J)) ≃ (I ⊕ J) := (Fintype.equivFin _).symm
  let ψ₀ : Fin (Fintype.card (I ⊕ J)) → Module.Dual K V := fun t =>
    Sum.elim (fun s : I => α s) (fun s : J => β s) (e t)
  let U := W ⊓ commonKernel ψ₀
  have hUW : U ≤ W := inf_le_left
  have hcardIJ : Fintype.card (I ⊕ J) = I.card + J.card := by simp
  have hU : ∀ v ∈ U, (∀ i, α i v = 0) ∧ ∀ j, β j v = 0 := by
    intro v hv
    have hv' := Submodule.mem_inf.1 hv
    refine ⟨hvanα v hv'.1 fun s hs => ?_, hvanβ v hv'.1 fun s hs => ?_⟩
    · have := mem_commonKernel.1 hv'.2 (e.symm (Sum.inl ⟨s, hs⟩))
      simpa [ψ₀] using this
    · have := mem_commonKernel.1 hv'.2 (e.symm (Sum.inr ⟨s, hs⟩))
      simpa [ψ₀] using this
  have heval : ∀ x y w, X ![x, y, h₀ 2, w] + Y ![x, y, h₀ 2, w] -
      Y (![x, y, h₀ 2, w] ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) = 0 → x ∈ W → y ∈ W → w ∈ W →
      ∑ i, F i x y * α i w + ∑ j, β j x * G' j y w - ∑ j, β j y * G' j x w = 0 := by
    intro x y w hr hx hy hw
    have hW : ∀ m, ![x, y, h₀ 2, w] m ∈ W := vecCons_mem hx hy (hh₀ 2) hw
    have hW' : ∀ m, (![x, y, h₀ 2, w] ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) m ∈ W :=
      fun m => hW _
    rw [hXFG _ hW, hYFG _ hW, hYFG _ hW', pairingSum_zero, pairingSum_one, pairingSum_one] at hr
    simpa [α, β] using hr
  have hX' : FlatteningRankLE U 0 X (n - I.card) := by
    refine (flatteningRankLE_of_reduction_left hXFG hUW I μ ?_).mono (by omega)
    intro a b z w ha hb
    have hg : ∀ y ∈ W, ∑ i, α i y * F i a b = 0 := by
      intro y hy
      have h0 := heval a b y (hrel _ (vecCons_mem (hUW ha) (hUW hb) (hh₀ 2) hy)) (hUW ha)
        (hUW hb) hy
      have h1 : ∑ j, β j a * G' j b y = 0 :=
        sum_eq_zero fun j _ => by rw [(hU a ha).2 j, zero_mul]
      have h2 : ∑ j, β j b * G' j a y = 0 :=
        sum_eq_zero fun j _ => by rw [(hU b hb).2 j, zero_mul]
      rw [h1, h2, add_zero, sub_zero] at h0
      exact (sum_congr rfl fun i _ => mul_comm _ _).trans h0
    have := hredα (fun i => F i a b) hg (fun i => G i z w)
    rw [show ∑ i, F i a b * G i z w = ∑ i, G i z w * F i a b from
      sum_congr rfl fun i _ => mul_comm _ _, this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hY' : FlatteningRankLE U 1 Y (n' - J.card) := by
    refine (flatteningRankLE_of_reduction_right hYFG hUW J ν ?_).mono (by omega)
    intro a b z w hz hw
    have hg : ∀ x ∈ W, ∑ j, β j x * G' j z w = 0 := by
      intro x hx
      have h0 := heval x z w (hrel _ (vecCons_mem hx (hUW hz) (hh₀ 2) (hUW hw))) hx (hUW hz)
        (hUW hw)
      have h1 : ∑ i, F i x z * α i w = 0 :=
        sum_eq_zero fun i _ => by rw [(hU w hw).1 i, mul_zero]
      have h2 : ∑ j, β j z * G' j x w = 0 :=
        sum_eq_zero fun j _ => by rw [(hU z hz).2 j, zero_mul]
      rw [h1, h2, zero_add, sub_zero] at h0
      exact h0
    exact hredβ (fun j => G' j z w) hg (fun j => F' j a b)
  have hlt : n - I.card + (n' - J.card) < N := by
    have := card_le_univ I
    have := card_le_univ J
    omega
  obtain ⟨s', ψ', hs', hψ'⟩ := ih _ hlt U X Y (n - I.card) (n' - J.card) le_rfl hX' hY'
    (fun h hh => hrel h fun i => hUW (hh i))
  refine ⟨Fintype.card (I ⊕ J) + s', Fin.append ψ₀ ψ', ?_, fun h hh => hψ' h fun i => ?_⟩
  · rw [hcardIJ]
    have := card_le_univ I
    have := card_le_univ J
    omega
  · have := hh i
    rwa [inf_commonKernel_append] at this

end B0066
