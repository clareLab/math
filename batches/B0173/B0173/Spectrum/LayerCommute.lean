module

public import B0173.Spectrum.Layers

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem matrix_eq_of_mulVec {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (h : ∀ φ, A *ᵥ φ = B *ᵥ φ) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun φ => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

def layerProj (A B : Finset (Fin n)) (p q : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  diagonal fun c => if sideCount A c = p ∧ sideCount B c = q then 1 else 0

theorem layerProj_mulVec (A B : Finset (Fin n)) (p q : ℕ) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (layerProj A B p q *ᵥ φ) c = if sideCount A c = p ∧ sideCount B c = q then φ c else 0 := by
  rw [layerProj, mulVec_diagonal]
  split_ifs <;> simp

theorem swap_mem_iff {A : Finset (Fin n)} {i j : Fin n} (h : i ∈ A ↔ j ∈ A) (x : Fin n) :
    Equiv.swap i j x ∈ A ↔ x ∈ A := by
  rcases eq_or_ne x i with rfl | hxi
  · rw [Equiv.swap_apply_left]
    exact h.symm
  · rcases eq_or_ne x j with rfl | hxj
    · rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

theorem sum_swap_eq {A : Finset (Fin n)} {i j : Fin n} (h : i ∈ A ↔ j ∈ A) (F : Fin n → ℂ) :
    ∑ x ∈ A, F (Equiv.swap i j x) = ∑ x ∈ A, F x :=
  Finset.sum_nbij' (Equiv.swap i j) (Equiv.swap i j) (fun x hx => (swap_mem_iff h x).2 hx)
    (fun x hx => (swap_mem_iff h x).2 hx) (fun _x _ => Equiv.swap_apply_self _ _ _)
    (fun _x _ => Equiv.swap_apply_self _ _ _) (fun _ _ => rfl)

theorem update_comp_swap (c : Fin n → Fin 2) (i j x : Fin n) (t : Fin 2) :
    update (c ∘ Equiv.swap i j) (Equiv.swap i j x) t = update c x t ∘ Equiv.swap i j := by
  funext z
  simp only [Function.comp_apply, update_apply]
  have : z = Equiv.swap i j x ↔ Equiv.swap i j z = x := by
    constructor
    · rintro rfl
      exact Equiv.swap_apply_self _ _ _
    · rintro rfl
      exact (Equiv.swap_apply_self _ _ _).symm
  by_cases hz : z = Equiv.swap i j x
  · rw [ite_eq_left hz, ite_eq_left (this.1 hz)]
  · rw [ite_eq_right hz, ite_eq_right (fun h' => hz (this.2 h'))]

theorem lowering_swapAction_mulVec {A : Finset (Fin n)} {i j : Fin n} (h : i ∈ A ↔ j ∈ A)
    (φ : (Fin n → Fin 2) → ℂ) :
    lowering A *ᵥ (swapAction i j *ᵥ φ) = swapAction i j *ᵥ (lowering A *ᵥ φ) := by
  funext c
  rw [lowering_mulVec, swapAction_mulVec, lowering_mulVec]
  simp only [swapAction_mulVec]
  conv_rhs => rw [← sum_swap_eq h]
  refine sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply, Equiv.swap_apply_self, update_comp_swap]

theorem raising_swapAction_mulVec {A : Finset (Fin n)} {i j : Fin n} (h : i ∈ A ↔ j ∈ A)
    (φ : (Fin n → Fin 2) → ℂ) :
    raising A *ᵥ (swapAction i j *ᵥ φ) = swapAction i j *ᵥ (raising A *ᵥ φ) := by
  funext c
  rw [raising_mulVec, swapAction_mulVec, raising_mulVec]
  simp only [swapAction_mulVec]
  conv_rhs => rw [← sum_swap_eq h]
  refine sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply, Equiv.swap_apply_self, update_comp_swap]

theorem biasedPairOperator_one_mulVec_eq {i j : Fin n} (hij : i ≠ j)
    (φ : (Fin n → Fin 2) → ℂ) :
    biasedPairOperator (fun _ => (1 : ℝ)) i j *ᵥ φ = φ - swapAction i j *ᵥ φ := by
  funext c
  rw [biasedPairOperator_one_mulVec hij, Pi.sub_apply, swapAction_mulVec]

theorem commute_swapSum {T : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {B : Finset (Fin n)}
    (hT : ∀ i ∈ B, ∀ j ∈ B, ∀ φ, T *ᵥ (swapAction i j *ᵥ φ) = swapAction i j *ᵥ (T *ᵥ φ)) :
    T * swapSum B = swapSum B * T := by
  refine matrix_eq_of_mulVec fun φ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [swapSum, sum_mulVec, mulVec_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  split_ifs with hij
  · rw [biasedPairOperator_one_mulVec_eq (ne_of_lt hij), biasedPairOperator_one_mulVec_eq
      (ne_of_lt hij), mulVec_sub, hT i hi j hj]
  · simp

theorem sideCount_comp_swap {A : Finset (Fin n)} {i j : Fin n} (h : i ∈ A ↔ j ∈ A)
    (c : Fin n → Fin 2) : sideCount A (c ∘ Equiv.swap i j) = sideCount A c := by
  unfold sideCount
  refine Finset.card_nbij' (Equiv.swap i j) (Equiv.swap i j) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Function.comp_apply] at hx ⊢
    exact ⟨(swap_mem_iff h x).2 hx.1, hx.2⟩
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Function.comp_apply] at hx ⊢
    refine ⟨(swap_mem_iff h x).2 hx.1, ?_⟩
    rw [Equiv.swap_apply_self]
    exact hx.2
  · intro x _
    exact Equiv.swap_apply_self _ _ _
  · intro x _
    exact Equiv.swap_apply_self _ _ _

theorem layerProj_swapAction_mulVec {A B : Finset (Fin n)} {i j : Fin n} (hA : i ∈ A ↔ j ∈ A)
    (hB : i ∈ B ↔ j ∈ B) (p q : ℕ) (φ : (Fin n → Fin 2) → ℂ) :
    layerProj A B p q *ᵥ (swapAction i j *ᵥ φ) = swapAction i j *ᵥ (layerProj A B p q *ᵥ φ) := by
  funext c
  rw [layerProj_mulVec, swapAction_mulVec, swapAction_mulVec, layerProj_mulVec,
    sideCount_comp_swap hA, sideCount_comp_swap hB]

theorem sideCount_update_one {A : Finset (Fin n)} {c : Fin n → Fin 2} {x : Fin n} (hx : x ∈ A)
    (hc : c x = 0) : sideCount A (update c x 1) = sideCount A c + 1 := by
  unfold sideCount
  have e : (A.filter fun y => update c x 1 y = 1) = insert x (A.filter fun y => c y = 1) := by
    ext y
    simp only [mem_filter, mem_insert, update_apply]
    by_cases hy : y = x
    · subst hy
      simp [hx]
    · simp [hy]
  rw [e, card_insert_of_notMem]
  simp [hc]

theorem sideCount_update_zero {A : Finset (Fin n)} {c : Fin n → Fin 2} {x : Fin n} (hx : x ∈ A)
    (hc : c x = 1) : sideCount A (update c x 0) + 1 = sideCount A c := by
  have h := sideCount_update_one (c := update c x 0) hx (update_self _ _ _)
  rw [update_idem, show (1 : Fin 2) = c x from hc.symm, update_eq_self] at h
  exact h.symm

theorem sideCount_update_of_notMem {A : Finset (Fin n)} (c : Fin n → Fin 2) {x : Fin n}
    (hx : x ∉ A) (t : Fin 2) : sideCount A (update c x t) = sideCount A c := by
  unfold sideCount
  congr 1
  refine filter_congr fun y hy => ?_
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  rw [update_of_ne hyx]

theorem lowering_support {A B : Finset (Fin n)} (hAB : Disjoint A B) {p q : ℕ}
    {φ : (Fin n → Fin 2) → ℂ} (hφ : ∀ c, φ c ≠ 0 → sideCount A c = p + 1 ∧ sideCount B c = q)
    (c : Fin n → Fin 2) (hc : (lowering A *ᵥ φ) c ≠ 0) : sideCount A c = p ∧ sideCount B c = q := by
  rw [lowering_mulVec] at hc
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  split_ifs at hne with hcx
  · obtain ⟨h1, h2⟩ := hφ _ hne
    rw [sideCount_update_one hx hcx] at h1
    rw [sideCount_update_of_notMem c (Finset.disjoint_left.1 hAB hx)] at h2
    exact ⟨by omega, h2⟩
  · exact absurd rfl hne

theorem raising_support {A B : Finset (Fin n)} (hAB : Disjoint A B) {p q : ℕ}
    {φ : (Fin n → Fin 2) → ℂ} (hφ : ∀ c, φ c ≠ 0 → sideCount A c = p ∧ sideCount B c = q)
    (c : Fin n → Fin 2) (hc : (raising A *ᵥ φ) c ≠ 0) : sideCount A c = p + 1 ∧ sideCount B c = q :=
  by
  rw [raising_mulVec] at hc
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  split_ifs at hne with hcx
  · obtain ⟨h1, h2⟩ := hφ _ hne
    have h3 := sideCount_update_zero hx hcx
    rw [sideCount_update_of_notMem c (Finset.disjoint_left.1 hAB hx)] at h2
    exact ⟨by omega, h2⟩
  · exact absurd rfl hne

end

end B0173
