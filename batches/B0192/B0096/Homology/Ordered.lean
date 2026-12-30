module

public import B0096.Homology.Carriers
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : (i : ℕ) < (p : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt p i (by rw [Fin.lt_def, Fin.val_castSucc]; exact h)]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc p i (by rw [Fin.le_def, Fin.val_castSucc]; omega)]
    simp [h]

theorem succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    (j.succ).succAbove ∘ i.succAbove = (i.castSucc).succAbove ∘ j.succAbove := by
  funext x
  apply Fin.ext
  rw [Fin.le_def] at h
  simp only [Function.comp_apply, val_succAbove, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

variable {k : Type*} [Field k] {V : Type*}

def IsFaceClosed (S : ∀ n : ℕ, Set (Fin (n + 1) → V)) : Prop :=
  ∀ n (f : Fin (n + 2) → V), f ∈ S (n + 1) → ∀ i : Fin (n + 2), f ∘ i.succAbove ∈ S n

variable {S : ∀ n : ℕ, Set (Fin (n + 1) → V)} (hS : IsFaceClosed S)

def simplexFace {n : ℕ} (i : Fin (n + 2)) (f : S (n + 1)) : S n :=
  ⟨f.1 ∘ i.succAbove, hS n f.1 f.2 i⟩

def orderedBoundary (n : ℕ) : (S (n + 1) →₀ k) →ₗ[k] (S n →₀ k) :=
  linearCombination k fun f =>
    ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • single (simplexFace hS i f) 1

theorem orderedBoundary_single (n : ℕ) (f : S (n + 1)) (c : k) :
    orderedBoundary hS n (single f c) =
      c • ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • single (simplexFace hS i f) 1 :=
  linearCombination_single _ _ _

theorem sum_sum_simplexFace (n : ℕ) (f : S (n + 2)) :
    (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), ((-1 : k) ^ (j : ℕ) * (-1 : k) ^ (i : ℕ)) •
      single (simplexFace hS i (simplexFace hS j f)) (1 : k)) = 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let T : Fin (n + 2) × Fin (n + 3) → (S n →₀ k) := fun ij =>
    ((-1 : k) ^ (ij.2 : ℕ) * (-1 : k) ^ (ij.1 : ℕ)) •
      single (simplexFace hS ij.1 (simplexFace hS ij.2 f)) 1
  change ∑ ij, T ij = 0
  let s : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun ij => (ij.2 : ℕ) ≤ (ij.1 : ℕ)
  rw [← Finset.sum_add_sum_compl s, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij hij => (Fin.castLT ij.2 (lt_of_le_of_lt
    (Finset.mem_filter.mp hij).2 ij.1.2), ij.1.succ)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castLT, Fin.val_succ, not_le] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLT, Fin.val_succ] at h
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  · rintro ⟨i', j'⟩ hij'
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hij'
    have hj0 : (j' : ℕ) ≠ 0 := by omega
    have hne : j' ≠ 0 := fun h => hj0 (by rw [h]; rfl)
    refine ⟨(j'.pred hne, Fin.castSucc i'), ?_, ?_⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · exact Prod.ext (Fin.castLT_castSucc _ _) (Fin.succ_pred j' hne)
  · rintro ⟨i, j⟩ hij
    have hji : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hij).2
    have hlt : (j : ℕ) < n + 2 := lt_of_le_of_lt hji i.2
    have hle : Fin.castLT j hlt ≤ i := by rw [Fin.le_def]; exact hji
    have hface : simplexFace hS (Fin.castLT j hlt) (simplexFace hS i.succ f) =
        simplexFace hS i (simplexFace hS j f) := by
      apply Subtype.ext
      change f.1 ∘ ((i.succ).succAbove ∘ (Fin.castLT j hlt).succAbove) =
        f.1 ∘ (j.succAbove ∘ i.succAbove)
      rw [succAbove_comp_succAbove hle, Fin.castSucc_castLT]
    simp only [T, hface, Fin.val_castLT, Fin.val_succ, pow_succ, ← neg_smul]
    congr 1
    ring

theorem orderedBoundary_comp (n : ℕ) :
    (orderedBoundary (k := k) hS n).comp (orderedBoundary hS (n + 1)) = 0 := by
  refine Finsupp.lhom_ext fun f c => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, orderedBoundary_single, map_smul, map_sum]
  have e : ∀ j : Fin (n + 3), orderedBoundary hS n (((-1 : k) ^ (j : ℕ)) •
      single (simplexFace hS j f) (1 : k)) = ∑ i : Fin (n + 2), ((-1 : k) ^ (j : ℕ) *
        (-1 : k) ^ (i : ℕ)) • single (simplexFace hS i (simplexFace hS j f)) 1 := by
    intro j
    rw [map_smul, orderedBoundary_single, one_smul, Finset.smul_sum]
    simp only [smul_smul]
  simp only [e, sum_sum_simplexFace, smul_zero]

theorem isComplex_orderedBoundary :
    IsComplex (C := fun n => S n →₀ k) (orderedBoundary hS) :=
  orderedBoundary_comp hS
section Action

variable {H : Type*} [Group H] [MulAction H V] [∀ n, MulAction H (S n)]

theorem simplexFace_smul (hact : ∀ n (h : H) (f : S n) (i : Fin (n + 1)), (h • f).1 i = h • f.1 i)
    {n : ℕ} (i : Fin (n + 2)) (h : H) (f : S (n + 1)) :
    simplexFace hS i (h • f) = h • simplexFace hS i f := by
  apply Subtype.ext
  funext j
  change (h • f).1 (i.succAbove j) = (h • simplexFace hS i f).1 j
  rw [hact, hact]
  rfl

theorem isEquivariant_orderedBoundary
    (hact : ∀ n (h : H) (f : S n) (i : Fin (n + 1)), (h • f).1 i = h • f.1 i) (n : ℕ) :
    IsEquivariant (H := H) (orderedBoundary (k := k) hS n) :=
  isEquivariant_of_single fun h f => by
    rw [orderedBoundary_single, orderedBoundary_single, one_smul, one_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, actionMap_single, simplexFace_smul hS hact]

end Action

theorem augmentation_orderedBoundary_zero (v : S (0 + 1) →₀ k) :
    augmentation (S 0) (orderedBoundary hS 0 v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]
  | single f c => simp [orderedBoundary_single, Fin.sum_univ_two, augmentation_single]

section Cone

open Classical in
def coneMap (v₀ : V) (n : ℕ) : (S n →₀ k) →ₗ[k] (S (n + 1) →₀ k) :=
  linearCombination k fun f =>
    if h : (Fin.cons v₀ f.1 : Fin (n + 2) → V) ∈ S (n + 1) then single ⟨_, h⟩ 1 else 0

theorem coneMap_single (v₀ : V) {n : ℕ} (f : S n)
    (h : (Fin.cons v₀ f.1 : Fin (n + 2) → V) ∈ S (n + 1)) :
    coneMap (k := k) v₀ n (single f 1) = single ⟨_, h⟩ 1 := by
  simp [coneMap, h]

theorem cons_comp_succAbove_zero (v₀ : V) {n : ℕ} (f : Fin (n + 1) → V) :
    (Fin.cons v₀ f : Fin (n + 2) → V) ∘ (0 : Fin (n + 2)).succAbove = f := by
  funext j
  simp [Fin.succAbove_zero]

theorem cons_comp_succAbove_succ (v₀ : V) {n : ℕ} (f : Fin (n + 2) → V) (i : Fin (n + 2)) :
    (Fin.cons v₀ f : Fin (n + 3) → V) ∘ (i.succ).succAbove = Fin.cons v₀ (f ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem cons_comp_succAbove_one (v₀ : V) (f : Fin 1 → V) :
    (Fin.cons v₀ f : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => v₀ := by
  funext j
  rw [Fin.fin_one_eq_zero j]
  rfl

theorem orderedBoundary_coneMap_single (v₀ : V) {n : ℕ} (f : S (n + 1))
    (hf : (Fin.cons v₀ f.1 : Fin (n + 3) → V) ∈ S (n + 2)) :
    orderedBoundary hS (n + 1) (coneMap v₀ (n + 1) (single f 1)) +
      coneMap v₀ n (orderedBoundary hS n (single f 1)) = single f (1 : k) := by
  have hface : ∀ i : Fin (n + 2),
      (Fin.cons v₀ (simplexFace hS i f).1 : Fin (n + 2) → V) ∈ S (n + 1) := fun i => by
    change (Fin.cons v₀ (f.1 ∘ i.succAbove) : Fin (n + 2) → V) ∈ S (n + 1)
    rw [← cons_comp_succAbove_succ]
    exact hS _ _ hf i.succ
  have h0 : simplexFace hS 0 (⟨_, hf⟩ : S (n + 2)) = f :=
    Subtype.ext (cons_comp_succAbove_zero v₀ f.1)
  have hs : ∀ i : Fin (n + 2), simplexFace hS i.succ (⟨_, hf⟩ : S (n + 2)) = ⟨_, hface i⟩ :=
    fun i => Subtype.ext (cons_comp_succAbove_succ v₀ f.1 i)
  rw [coneMap_single v₀ f hf, orderedBoundary_single, orderedBoundary_single, one_smul, one_smul,
    Fin.sum_univ_succ, h0, map_sum]
  simp only [hs, map_smul, coneMap_single v₀ _ (hface _), Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ]
  rw [add_assoc (single f (1 : k)), ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => by
    rw [← add_smul, mul_neg_one, neg_add_cancel, zero_smul], add_zero]

theorem orderedBoundary_coneMap_single_zero (v₀ : V) (f : S 0)
    (hf : (Fin.cons v₀ f.1 : Fin 2 → V) ∈ S 1) (w : S 0) (hw : w.1 = fun _ => v₀) :
    orderedBoundary hS 0 (coneMap v₀ 0 (single f 1)) = single f (1 : k) - single w 1 := by
  have h0 : simplexFace hS 0 (⟨_, hf⟩ : S 1) = f :=
    Subtype.ext (cons_comp_succAbove_zero v₀ f.1)
  have h1 : simplexFace hS 1 (⟨_, hf⟩ : S 1) = w :=
    Subtype.ext ((cons_comp_succAbove_one v₀ f.1).trans hw.symm)
  rw [coneMap_single v₀ f hf, orderedBoundary_single, one_smul, Fin.sum_univ_two]
  change ((-1 : k) ^ 0) • single (simplexFace hS 0 (⟨_, hf⟩ : S 1)) 1 +
    ((-1 : k) ^ 1) • single (simplexFace hS 1 (⟨_, hf⟩ : S 1)) 1 = _
  rw [h0, h1, pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg]

end Cone

theorem isAcyclicCarrier_of_cone {H : Type*} [Group H] {P : Type*} [Preorder P] [MulAction H P]
    [∀ n, MulAction H (S n)] (s : ∀ n, S n → P)
    (hs_equiv : ∀ n (h : H) (f : S n), s n (h • f) = h • s n f)
    (hs_face : ∀ n (f : S (n + 1)) (i : Fin (n + 2)), s n (simplexFace hS i f) ≤ s (n + 1) f)
    (apex : P → V)
    (hcone : ∀ n (f : S n) (p : P), s n f ≤ p →
      ∃ h : (Fin.cons (apex p) f.1 : Fin (n + 2) → V) ∈ S (n + 1), s (n + 1) ⟨_, h⟩ ≤ p)
    (hne : ∀ p : P, ∃ f : S 0, s 0 f ≤ p) :
    IsAcyclicCarrier (H := H) (k := k) (orderedBoundary hS) s := by
  have hpiece : ∀ (p : P) n (z : S n →₀ k), z ∈ piece (s n) p →
      coneMap (apex p) n z ∈ piece (s (n + 1)) p := by
    intro p n z hz
    rw [piece, supported_eq_span_single] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨h, hle⟩ := hcone n f p hf
      rw [coneMap_single (apex p) f h]
      exact single_mem_piece hle 1
    · simp only [map_zero, Submodule.zero_mem]
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  have hsucc : ∀ (p : P) n (z : S (n + 1) →₀ k), z ∈ piece (s (n + 1)) p →
      orderedBoundary hS (n + 1) (coneMap (apex p) (n + 1) z) +
        coneMap (apex p) n (orderedBoundary hS n z) = z := by
    intro p n z hz
    rw [piece, supported_eq_span_single] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨h, -⟩ := hcone (n + 1) f p hf
      exact orderedBoundary_coneMap_single hS (apex p) f h
    · simp only [map_zero, add_zero]
    · intro a b _ _ ha hb
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
    · intro c a _ ha
      rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ha]
  refine ⟨hs_equiv, fun n f => ?_, hne, fun p z hz hε => ?_, fun p n z hz hdz => ?_⟩
  · rw [orderedBoundary_single, one_smul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (single_mem_piece (hs_face n f i) 1)
  · obtain ⟨f₀, hf₀⟩ := hne p
    obtain ⟨h₀, -⟩ := hcone 0 f₀ p hf₀
    let w : S 0 := ⟨fun _ => apex p, by
      rw [← cons_comp_succAbove_one (apex p) f₀.1]; exact hS 0 _ h₀ 1⟩
    have hzero : ∀ z ∈ piece (k := k) (s 0) p, orderedBoundary hS 0 (coneMap (apex p) 0 z) =
        z - augmentation (S 0) z • single w 1 := by
      intro z hz
      rw [piece, supported_eq_span_single] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨h, -⟩ := hcone 0 f p hf
        rw [orderedBoundary_coneMap_single_zero hS (apex p) f h w rfl, augmentation_single,
          one_smul]
      · simp only [map_zero, zero_smul, sub_zero]
      · intro a b _ _ ha hb
        rw [map_add, map_add, ha, hb, map_add, add_smul]
        abel
      · intro c a _ ha
        rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, mul_smul, smul_sub]
    exact ⟨coneMap (apex p) 0 z, hpiece p 0 z hz, by rw [hzero z hz, hε, zero_smul, sub_zero]⟩
  · refine ⟨coneMap (apex p) (n + 1) z, hpiece p (n + 1) z hz, ?_⟩
    have h := hsucc p n z hz
    rw [hdz, map_zero, add_zero] at h
    exact h

theorem coneMap_single_of_not_mem (v₀ : V) {n : ℕ} (f : S n)
    (h : (Fin.cons v₀ f.1 : Fin (n + 2) → V) ∉ S (n + 1)) :
    coneMap (k := k) v₀ n (single f 1) = 0 := by
  simp [coneMap, h]

theorem cons_self_comp_succAbove_zero {n : ℕ} (f : Fin (n + 2) → V) :
    (Fin.cons (f 0) (f ∘ (0 : Fin (n + 2)).succAbove) : Fin (n + 2) → V) = f := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp [Fin.succAbove_zero]

theorem isAcyclicCarrier_of_strictCone {H : Type*} [Group H] {P : Type*} [Preorder P]
    [MulAction H P] [∀ n, MulAction H (S n)] (s : ∀ n, S n → P)
    (hs_equiv : ∀ n (h : H) (f : S n), s n (h • f) = h • s n f)
    (hs_face : ∀ n (f : S (n + 1)) (i : Fin (n + 2)), s n (simplexFace hS i f) ≤ s (n + 1) f)
    (apex : P → V)
    (hcone : ∀ n (f : S n) (p : P), s n f ≤ p → f.1 0 ≠ apex p →
      ∃ h : (Fin.cons (apex p) f.1 : Fin (n + 2) → V) ∈ S (n + 1), s (n + 1) ⟨_, h⟩ ≤ p)
    (hrep : ∀ n (f : S n), (Fin.cons (f.1 0) f.1 : Fin (n + 2) → V) ∉ S (n + 1))
    (hapex : ∀ p : P, ∃ f : S 0, f.1 0 = apex p ∧ s 0 f ≤ p) :
    IsAcyclicCarrier (H := H) (k := k) (orderedBoundary hS) s := by
  have hpiece : ∀ (p : P) n (z : S n →₀ k), z ∈ piece (s n) p →
      coneMap (apex p) n z ∈ piece (s (n + 1)) p := by
    intro p n z hz
    rw [piece, supported_eq_span_single] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, hf, rfl⟩
      by_cases he : f.1 0 = apex p
      · rw [coneMap_single_of_not_mem (apex p) f (he ▸ hrep n f)]
        exact Submodule.zero_mem _
      · obtain ⟨h, hle⟩ := hcone n f p hf he
        rw [coneMap_single (apex p) f h]
        exact single_mem_piece hle 1
    · simp only [map_zero, Submodule.zero_mem]
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  have hsingle : ∀ (p : P) n (f : S (n + 1)), s (n + 1) f ≤ p →
      orderedBoundary hS (n + 1) (coneMap (apex p) (n + 1) (single f 1)) +
        coneMap (apex p) n (orderedBoundary hS n (single f 1)) = single f (1 : k) := by
    intro p n f hf
    by_cases he : f.1 0 = apex p
    · rw [coneMap_single_of_not_mem (apex p) f (he ▸ hrep (n + 1) f), map_zero, zero_add,
        orderedBoundary_single, one_smul, map_sum, Fin.sum_univ_succ]
      have h0 : (Fin.cons (apex p) (simplexFace hS 0 f).1 : Fin (n + 2) → V) = f.1 := by
        rw [← he]
        exact cons_self_comp_succAbove_zero f.1
      have h0' : (Fin.cons (apex p) (simplexFace hS 0 f).1 : Fin (n + 2) → V) ∈ S (n + 1) := by
        rw [h0]
        exact f.2
      rw [map_smul, coneMap_single (apex p) _ h0', Finset.sum_eq_zero fun i _ => by
        have hi : (simplexFace hS i.succ f).1 0 = apex p := by
          change f.1 (i.succ.succAbove 0) = apex p
          rw [Fin.succ_succAbove_zero]
          exact he
        rw [map_smul, coneMap_single_of_not_mem (apex p) _ (hi ▸ hrep n _), smul_zero]]
      rw [add_zero, Fin.val_zero, pow_zero, one_smul]
      congr 1
      exact Subtype.ext h0
    · obtain ⟨h, -⟩ := hcone (n + 1) f p hf he
      exact orderedBoundary_coneMap_single hS (apex p) f h
  have hsucc : ∀ (p : P) n (z : S (n + 1) →₀ k), z ∈ piece (s (n + 1)) p →
      orderedBoundary hS (n + 1) (coneMap (apex p) (n + 1) z) +
        coneMap (apex p) n (orderedBoundary hS n z) = z := by
    intro p n z hz
    rw [piece, supported_eq_span_single] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, hf, rfl⟩
      exact hsingle p n f hf
    · simp only [map_zero, add_zero]
    · intro a b _ _ ha hb
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
    · intro c a _ ha
      rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ha]
  refine ⟨hs_equiv, fun n f => ?_, fun p => ?_, fun p z hz hε => ?_, fun p n z hz hdz => ?_⟩
  · rw [orderedBoundary_single, one_smul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (single_mem_piece (hs_face n f i) 1)
  · obtain ⟨f, -, hf⟩ := hapex p
    exact ⟨f, hf⟩
  · obtain ⟨w, hw, -⟩ := hapex p
    have hw' : w.1 = fun _ => apex p := by
      funext j
      rw [Fin.fin_one_eq_zero j, hw]
    have hzero : ∀ z ∈ piece (k := k) (s 0) p, orderedBoundary hS 0 (coneMap (apex p) 0 z) =
        z - augmentation (S 0) z • single w 1 := by
      intro z hz
      rw [piece, supported_eq_span_single] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨f, hf, rfl⟩
        rw [augmentation_single, one_smul]
        by_cases he : f.1 0 = apex p
        · have hfw : f = w := by
            apply Subtype.ext
            funext j
            rw [Fin.fin_one_eq_zero j, he, hw]
          rw [coneMap_single_of_not_mem (apex p) f (he ▸ hrep 0 f), map_zero, hfw, sub_self]
        · obtain ⟨h, -⟩ := hcone 0 f p hf he
          exact orderedBoundary_coneMap_single_zero hS (apex p) f h w hw'
      · simp only [map_zero, zero_smul, sub_zero]
      · intro a b _ _ ha hb
        rw [map_add, map_add, ha, hb, map_add, add_smul]
        abel
      · intro c a _ ha
        rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, mul_smul, smul_sub]
    exact ⟨coneMap (apex p) 0 z, hpiece p 0 z hz, by rw [hzero z hz, hε, zero_smul, sub_zero]⟩
  · refine ⟨coneMap (apex p) (n + 1) z, hpiece p (n + 1) z hz, ?_⟩
    have h := hsucc p n z hz
    rw [hdz, map_zero, add_zero] at h
    exact h

end

end B0096
