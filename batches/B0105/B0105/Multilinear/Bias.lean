module

public import B0105.Multilinear.Character
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

theorem expect_indicator_nonneg_le_one {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop)
    [DecidablePred p] :
    0 ≤ 𝔼 x, (if p x then (1 : ℝ) else 0) ∧ 𝔼 x, (if p x then (1 : ℝ) else 0) ≤ 1 :=
  ⟨expect_nonneg fun x _ => by split_ifs <;> norm_num,
    (expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => by split_ifs <;> norm_num).trans
      (Fintype.expect_const (1 : ℝ)).le⟩

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Fintype V] [Module K V]

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultiaffine.update_zero {S : Finset ι} {g : (ι → V) → K} (hg : IsMultiaffine K S g)
    (c : ι) : IsMultiaffine K S (fun x => g (update x c 0)) := by
  have h := hg.piecewise (J := {c}) 0
  simp only [piecewise_singleton, Pi.zero_apply] at h
  exact h.mono sdiff_subset

omit [Field K] [Fintype K] [Fintype ι] [Fintype V] [Module K V] in
theorem DependsOn.update_zero {S : Finset ι} {g : (ι → V) → K} (hg : DependsOn S g) (c : ι) :
    DependsOn (S.erase c) (fun x => g (update x c 0)) := fun x y h =>
  hg _ _ fun i hi => by
    by_cases hic : i = c
    · subst hic
      simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact h i (mem_erase.2 ⟨hic, hi⟩)

theorem norm_expect_le_expect_part_aux :
    ∀ (n : ℕ) (S U : Finset ι), S.Nonempty → U ⊆ S → (S \ U).card = n →
    ∀ g : (ι → V) → K, IsMultiaffine K S g → (∀ u ∈ U, ∀ x, g (update x u 0) = 0) →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 𝔼 x, addCharacter K (part S g x) = a ∧
        ‖𝔼 x, addCharacter K (g x)‖ ≤ a
  | 0 => by
    intro S U hS hUS hn g hg hU
    have hUS' : U = S := subset_antisymm hUS (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn))
    subst hUS'
    have hml : IsMultilinear K U g := ⟨hg.1, fun c hc x => by
      obtain ⟨φ, hφ⟩ := hg.2 c hc x
      exact ⟨φ, fun t => by rw [hφ t, hU c hc x, zero_add]⟩⟩
    obtain ⟨c, hc⟩ := hS
    have he := expect_addCharacter_of_isMultilinear hml hc
    have hb := expect_indicator_nonneg_le_one fun x : ι → V => ∀ t, g (update x c t) = 0
    refine ⟨_, hb.1, hb.2, ?_, ?_⟩
    · simp only [part_self_of_isMultilinear hml]
      exact he
    · rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1]
  | n + 1 => by
    intro S U hS hUS hn g hg hU
    obtain ⟨c, hc⟩ : (S \ U).Nonempty := by
      rw [← card_pos, hn]
      omega
    obtain ⟨hcS, hcU⟩ := mem_sdiff.1 hc
    set g' : (ι → V) → K := fun x => g x - g (update x c 0) with hg'
    have hg'a : IsMultiaffine K S g' := hg.sub (hg.update_zero c)
    have hg'U : ∀ u ∈ insert c U, ∀ x, g' (update x u 0) = 0 := by
      intro u hu x
      rcases mem_insert.1 hu with rfl | hu
      · simp [g', update_idem]
      · have huc : u ≠ c := fun h => hcU (h ▸ hu)
        show g (update x u 0) - g (update (update x u 0) c 0) = 0
        rw [update_comm huc, hU u hu, hU u hu, sub_zero]
    have hcard : (S \ insert c U).card = n := by
      have e : S \ insert c U = (S \ U).erase c := by
        ext i
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [e, card_erase_of_mem hc, hn, Nat.add_sub_cancel]
    obtain ⟨a, ha0, ha1, hpa, hna⟩ :=
      norm_expect_le_expect_part_aux n S (insert c U) hS (insert_subset hcS hUS) hcard g' hg'a
      hg'U
    have hpart : ∀ x, part S g' x = part S g x := fun x => by
      rw [hg', part_sub, part_eq_zero_of_dependsOn (hg.1.update_zero c) hcS (notMem_erase c S) x,
        sub_zero]
    have hb := expect_indicator_nonneg_le_one
      fun x : ι → V => ∀ t, g (update x c t) = g (update x c 0)
    have h1 : 𝔼 x, addCharacter K (g' x) = ((𝔼 x, (if ∀ t, g (update x c t) =
        g (update x c 0) then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      rw [expect_eq_expect_update _ c, Complex.ofReal_expect]
      refine expect_congr rfl fun x _ => ?_
      obtain ⟨φ, hφ⟩ := hg'a.2 c hcS x
      rw [expect_addCharacter_update hφ]
      have e0 : g' (update x c 0) = 0 := hg'U c (mem_insert_self c U) x
      have e1 : ∀ t, g' (update x c t) = g (update x c t) - g (update x c 0) := fun t => by
        simp [g', update_idem]
      simp only [e0, AddChar.map_zero_eq_one, one_mul, e1, sub_eq_zero]
      split_ifs <;> simp
    have h2 : ‖𝔼 x, addCharacter K (g x)‖ ≤
        𝔼 x, (if ∀ t, g (update x c t) = g (update x c 0) then (1 : ℝ) else 0) := by
      rw [expect_eq_expect_update _ c]
      refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun x _ => ?_)
      obtain ⟨φ, hφ⟩ := hg.2 c hcS x
      rw [expect_addCharacter_update hφ, norm_mul, norm_addCharacter, one_mul]
      split_ifs <;> simp
    refine ⟨a, ha0, ha1, ?_, h2.trans ?_⟩
    · simp only [← hpart]
      exact hpa
    · rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] at hna
      exact hna

theorem norm_expect_le_expect_part {S : Finset ι} (hS : S.Nonempty) {f : (ι → V) → K}
    (hf : IsMultiaffine K S f) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 𝔼 x, addCharacter K (part S f x) = a ∧
      ‖𝔼 x, addCharacter K (f x)‖ ≤ a :=
  norm_expect_le_expect_part_aux _ S ∅ hS (empty_subset S) rfl f hf
    fun u hu => absurd hu (notMem_empty u)

variable {H : Type*} [AddCommGroup H] [Module K H]

def coordinateForm {n : ℕ} (b : Module.Basis (Fin n) K H) (w : H) : (Fin n → K) →ₗ[K] K where
  toFun l := ∑ i, l i * b.repr w i
  map_add' l l' := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a l := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

def basisDotForm {n : ℕ} (b : Module.Basis (Fin n) K H) (l : Fin n → K) : H →ₗ[K] K where
  toFun w := ∑ i, l i * b.repr w i
  map_add' w w' := by simp only [map_add, Finsupp.add_apply, mul_add, sum_add_distrib]
  map_smul' a w := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring

omit [Fintype K] in
theorem coordinateForm_eq_zero {n : ℕ} (b : Module.Basis (Fin n) K H) (w : H) :
    coordinateForm b w = 0 ↔ w = 0 := by
  refine ⟨fun h => b.repr.injective ?_, fun h => ?_⟩
  · ext j
    have h1 := LinearMap.congr_fun h (Pi.single j 1)
    simpa [coordinateForm, Pi.single_apply] using h1
  · ext l
    simp [coordinateForm, h]

theorem indicator_eq_expect_addCharacter {n : ℕ} (b : Module.Basis (Fin n) K H) (w : H) :
    ((if w = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) =
      𝔼 l : Fin n → K, addCharacter K (∑ i, l i * b.repr w i) := by
  have h := expect_addCharacter_linearMap (coordinateForm b w)
  simp only [coordinateForm_eq_zero] at h
  change _ = 𝔼 l : Fin n → K, addCharacter K (coordinateForm b w l)
  rw [h]
  split_ifs <;> simp

theorem expect_indicator_le_expect_indicator_part [Fintype H] {S : Finset ι} (hS : S.Nonempty)
    {A : (ι → V) → H} (hA : IsMultiaffine K S A) :
    𝔼 x, (if A x = 0 then (1 : ℝ) else 0) ≤ 𝔼 x, (if part S A x = 0 then (1 : ℝ) else 0) := by
  let b := Module.finBasis K H
  let h : (Fin (Module.finrank K H) → K) → H →ₗ[K] K := basisDotForm b
  have key : ∀ l : Fin (Module.finrank K H) → K, ∃ a : ℝ, 0 ≤ a ∧
      𝔼 x, addCharacter K (∑ i, l i * b.repr (part S A x) i) = a ∧
        ‖𝔼 x, addCharacter K (∑ i, l i * b.repr (A x) i)‖ ≤ a :=
    fun l => by
      obtain ⟨a, ha0, -, hpa, hna⟩ := norm_expect_le_expect_part hS (hA.linearMap_comp (h l))
      have hp : ∀ x, part S (fun y => h l (A y)) x = h l (part S A x) := fun x =>
        part_map S A (h l).toAddMonoidHom x
      simp only [hp] at hpa
      exact ⟨a, ha0, hpa, hna⟩
  choose a ha0 hpa hna using key
  have e1 : ((𝔼 x, (if A x = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) =
      𝔼 l : Fin (Module.finrank K H) → K, 𝔼 x, addCharacter K (∑ i, l i * b.repr (A x) i) := by
    rw [Complex.ofReal_expect, Finset.expect_comm]
    simp only [indicator_eq_expect_addCharacter b]
  have e2 : ((𝔼 x, (if part S A x = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) = 𝔼 l, (a l : ℂ) := by
    rw [Complex.ofReal_expect]
    simp only [indicator_eq_expect_addCharacter b]
    rw [Finset.expect_comm]
    simp only [hpa]
  have e3 : (𝔼 x, (if A x = 0 then (1 : ℝ) else 0) : ℝ) ≤
      ‖𝔼 l : Fin (Module.finrank K H) → K, 𝔼 x, addCharacter K (∑ i, l i * b.repr (A x) i)‖ := by
    rw [← e1, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have e4 : (𝔼 x, (if part S A x = 0 then (1 : ℝ) else 0) : ℝ) = 𝔼 l, a l :=
    Complex.ofReal_injective (e2.trans (Complex.ofReal_expect _ _).symm)
  rw [e4]
  exact e3.trans ((RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun l _ => hna l))

end

end B0105
