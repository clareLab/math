module

public import B0199.Moment.Cube.MobiusVanishing

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open Finset B0199.Moment.Algebra

variable {S M N : Type} [Fintype S] [DecidableEq S] [AddCommGroup M] [AddCommGroup N]

theorem mobius_map (f : M →+ N) (X : Cube S → M) (J : Finset S) :
    f (mobius X J) = mobius (fun ε => f (X ε)) J := by
  simp only [mobius, map_sum, map_zsmul]

omit [DecidableEq S] in
theorem cornerSet_true : cornerSet (fun _ : S => true) = univ := by
  ext
  simp [cornerSet]

theorem mobius_univ_of_support (X : Cube S → M)
    (hX : ∀ ε, ε ≠ (fun _ => true) → X ε = 0) : mobius X univ = X fun _ => true := by
  unfold mobius
  rw [Finset.sum_eq_single (fun _ => true)]
  · rw [cornerSet_true, Nat.sub_self, pow_zero, one_smul]
  · intro ε _ hne
    rw [hX ε hne, smul_zero]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (fun _ => true), Finset.subset_univ _⟩) h

theorem mobius_update_one (X : Cube S → M) (v : M) :
    mobius (Function.update X (fun _ => true) v) univ =
      mobius X univ - X (fun _ => true) + v := by
  have h := mobius_univ_of_support (fun ε => Function.update X (fun _ => true) v ε - X ε)
    (fun ε hε => by rw [Function.update_of_ne hε, sub_self])
  have e : mobius (fun ε => Function.update X (fun _ => true) v ε - X ε) univ =
      mobius (Function.update X (fun _ => true) v) univ - mobius X univ :=
    mobius_sub _ X univ
  rw [e, Function.update_self] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

theorem mobius_update_one_of_ne (X : Cube S → M) (v : M) {J : Finset S} (hJ : J ≠ univ) :
    mobius (Function.update X (fun _ => true) v) J = mobius X J := by
  unfold mobius
  refine Finset.sum_congr rfl fun ε hε => ?_
  have hne : ε ≠ fun _ => true := by
    rintro rfl
    have h := (Finset.mem_filter.mp hε).2
    rw [cornerSet_true] at h
    exact hJ (Finset.univ_subset_iff.mp h)
  rw [Function.update_of_ne hne]

theorem sub_mobius_eq (X Y : Cube S → M) (h : ∀ ε, ε ≠ (fun _ => true) → X ε = Y ε) :
    X (fun _ => true) - mobius X univ = Y (fun _ => true) - mobius Y univ := by
  have hs := mobius_univ_of_support (fun ε => X ε - Y ε) (fun ε hε => by rw [h ε hε, sub_self])
  rw [mobius_sub] at hs
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact hs.symm

theorem eq_of_mobius_univ [Nonempty S] (X : Cube S → M) (Y : M) (h0 : mobius X univ = 0)
    (hX : ∀ ε, ε ≠ (fun _ => true) → X ε = Y) : X (fun _ => true) = Y := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hc : mobius (fun _ : Cube S => Y) univ = 0 :=
    mobius_eq_zero_of_indep _ univ s (mem_univ s) fun _ _ => rfl
  have h := mobius_univ_of_support (fun ε => X ε - Y) (fun ε hε => by rw [hX ε hε, sub_self])
  have e : mobius (fun ε => X ε - Y) univ = mobius X univ - mobius (fun _ => Y) univ :=
    mobius_sub X (fun _ => Y) univ
  rw [e, h0, hc, sub_zero] at h
  exact sub_eq_zero.mp h.symm

theorem mobius_univ_false_part (X : Cube S → M) (s₀ : S) :
    mobius (fun ε => if ε s₀ = true then 0 else X ε) univ = -mobius X (univ.erase s₀) := by
  unfold mobius
  have hsub : ∀ ε : Cube S, cornerSet ε ⊆ univ.erase s₀ ↔ ¬ ε s₀ = true := by
    intro ε
    constructor
    · intro h hs
      have := h (show s₀ ∈ cornerSet ε by simp [cornerSet, hs])
      simp at this
    · intro h i hi
      simp only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_erase.mpr ⟨fun e => h (e ▸ hi), Finset.mem_univ _⟩
  rw [Finset.filter_congr (fun ε _ => hsub ε), ← Finset.sum_neg_distrib]
  have hfu : (univ.filter fun ε : Cube S => cornerSet ε ⊆ univ) = univ :=
    Finset.filter_true_of_mem fun ε _ => Finset.subset_univ _
  rw [hfu]
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun ε hε => ?_
  have hn : ¬ ε s₀ = true := (Finset.mem_filter.mp hε).2
  have hcard : (cornerSet ε).card ≤ (univ.erase s₀).card :=
    Finset.card_le_card ((hsub ε).mpr hn)
  have hE : (univ.erase s₀).card + 1 = (univ : Finset S).card :=
    Finset.card_erase_add_one (Finset.mem_univ s₀)
  rw [show (univ : Finset S).card - (cornerSet ε).card =
      ((univ.erase s₀).card - (cornerSet ε).card) + 1 by omega, pow_succ, mul_neg_one, neg_smul]

theorem eq_of_mobius_face (X : Cube S → M) (Y : M) {s₀ s₁ : S} (hs : s₁ ≠ s₀)
    (h0 : mobius X univ = 0) (hface : mobius X (univ.erase s₀) = 0)
    (hX : ∀ ε, ε ≠ (fun _ => true) → ε s₀ = true → X ε = Y) : X (fun _ => true) = Y := by
  let P : Cube S → M := fun ε => if ε s₀ = true then X ε else 0
  let Q : Cube S → M := fun ε => if ε s₀ = true then 0 else X ε
  have hPQ : mobius X univ = mobius P univ + mobius Q univ := by
    simp only [mobius, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases h : ε s₀ = true <;> simp [P, Q, h]
  have hQ : mobius Q univ = 0 := by
    rw [mobius_univ_false_part X s₀, hface, neg_zero]
  have hP : mobius P univ = 0 := by
    rw [h0, hQ, add_zero] at hPQ
    exact hPQ.symm
  have hZ : mobius (fun ε : Cube S => if ε s₀ = true then Y else 0) univ = 0 :=
    mobius_eq_zero_of_indep _ univ s₁ (mem_univ _) fun ε b => by
      simp only [Function.update_of_ne hs.symm]
  have h := mobius_univ_of_support (fun ε => P ε - if ε s₀ = true then Y else 0)
    (fun ε hε => by
      by_cases h : ε s₀ = true
      · simp [P, h, hX ε hε h]
      · simp [P, h])
  have e : mobius (fun ε => P ε - if ε s₀ = true then Y else 0) univ =
      mobius P univ - mobius (fun ε : Cube S => if ε s₀ = true then Y else 0) univ :=
    mobius_sub P _ univ
  rw [e, hP, hZ, sub_zero] at h
  simp only [P, ite_true] at h
  exact sub_eq_zero.mp h.symm

end B0199.Moment.Cube
