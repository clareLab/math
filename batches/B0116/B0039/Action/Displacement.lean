module

public import B0039.Action.EdgeLength
public import B0039.Hadamard.Realizable
public import B0039.Hadamard.Product
public import B0039.Sofic.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

section Path

variable {ι : Type*}

theorem path_bound (c : ι → ℝ) (w : FreeGroup ι) :
    ∃ L, 0 ≤ L ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (τ : FreeGroup ι →* Equiv.Perm V)
      (X : Type) [PseudoMetricSpace X] (f : V → X),
      (∀ i x, dist (f x) (f (τ (FreeGroup.of i) x)) ^ 2 ≤ c i) →
      ∀ x, dist (f x) (f ((τ w).symm x)) ≤ L := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0, le_rfl, fun V _ _ τ X _ f _ x => ?_⟩
    rw [map_one]
    exact (dist_self (f x)).le
  | of i =>
    refine ⟨√(max (c i) 0), Real.sqrt_nonneg _, fun V _ _ τ X _ f hf x => ?_⟩
    have h := hf i ((τ (FreeGroup.of i)).symm x)
    rw [Equiv.apply_symm_apply, dist_comm] at h
    exact dist_le_of_sq_le (h.trans (le_max_left _ _))
  | inv_of i _ =>
    refine ⟨√(max (c i) 0), Real.sqrt_nonneg _, fun V _ _ τ X _ f hf x => ?_⟩
    have h := hf i x
    have e : (τ (FreeGroup.of i)⁻¹).symm x = τ (FreeGroup.of i) x := by
      rw [map_inv]
      rfl
    rw [e]
    exact dist_le_of_sq_le (h.trans (le_max_left _ _))
  | mul x y ihx ihy =>
    obtain ⟨L₁, hL₁, h₁⟩ := ihx
    obtain ⟨L₂, hL₂, h₂⟩ := ihy
    refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun V _ _ τ X _ f hf v => ?_⟩
    have e : (τ (x * y)).symm v = (τ y).symm ((τ x).symm v) := by
      rw [map_mul]
      rfl
    rw [e]
    calc dist (f v) (f ((τ y).symm ((τ x).symm v)))
        ≤ dist (f v) (f ((τ x).symm v)) + dist (f ((τ x).symm v)) (f ((τ y).symm ((τ x).symm v))) :=
          dist_triangle _ _ _
      _ ≤ L₁ + L₂ := add_le_add (h₁ V τ X f hf v) (h₂ V τ X f hf _)

end Path

section Displacement

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X : Type} [MetricSpace X]

theorem l2_displacement (σ : Equiv.Perm V) (f : V → X) {L : ℝ}
    (hL : ∀ x, dist (f x) (f (σ.symm x)) ≤ L) :
    dist (L2Fin.permHom σ (L2Fin.of f)) (L2Fin.of f) ^ 2 ≤ L ^ 2 * permDist σ 1 := by
  rw [L2Fin.dist_sq]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ v, dist ((L2Fin.permHom σ (L2Fin.of f)).val v) ((L2Fin.of f).val v) ^ 2 ≤
      if σ v ≠ (1 : Equiv.Perm V) v then L ^ 2 else 0 := by
    intro v
    rw [L2Fin.permHom_val, L2Fin.of_val, L2Fin.of_val]
    split_ifs with h
    · rw [dist_comm]
      exact pow_le_pow_left₀ dist_nonneg (hL v) 2
    · rw [not_not] at h
      have e : σ.symm v = v := by
        rw [Equiv.symm_apply_eq]
        exact h.symm
      rw [e, dist_self]
      norm_num
  calc (∑ v, dist ((L2Fin.permHom σ (L2Fin.of f)).val v) ((L2Fin.of f).val v) ^ 2) /
        Fintype.card V
      ≤ (∑ v, if σ v ≠ (1 : Equiv.Perm V) v then L ^ 2 else 0) / Fintype.card V :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => h1 v) hcard.le
    _ = L ^ 2 * permDist σ 1 := by
        unfold permDist
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring

theorem orbit_sum_le {K : ℝ} (hK : 0 ≤ K) (f : V → X)
    (hrow : ∀ x, ∑ y, (2 : ℝ) ^ (-K * dist (f x) (f y) ^ 2) ≤ (2 : ℝ) ^ K)
    {β : Type*} [DecidableEq β] (E : Finset β) (σ : β → Equiv.Perm V) :
    ∑ g ∈ E, (2 : ℝ) ^ (-K * dist (L2Fin.of f) (L2Fin.permHom (σ g) (L2Fin.of f)) ^ 2) ≤
      (2 : ℝ) ^ K + E.card * ((Finset.univ.filter fun x =>
        ∃ g ∈ E, ∃ g' ∈ E, g ≠ g' ∧ (σ g).symm x = (σ g').symm x).card / Fintype.card V) := by
  set B := Finset.univ.filter fun x => ∃ g ∈ E, ∃ g' ∈ E, g ≠ g' ∧ (σ g).symm x = (σ g').symm x
    with hBdef
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  let F : V → V → ℝ := fun x y => (2 : ℝ) ^ (-K * dist (f x) (f y) ^ 2)
  have hF1 : ∀ x y, F x y ≤ 1 := fun x y =>
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have := sq_nonneg (dist (f x) (f y)); nlinarith)
  have hF0 : ∀ x y, 0 ≤ F x y := fun x y => (Real.rpow_pos_of_pos two_pos _).le
  have hjensen : ∀ g, (2 : ℝ) ^ (-K * dist (L2Fin.of f) (L2Fin.permHom (σ g) (L2Fin.of f)) ^ 2) ≤
      ∑ x, (1 / (Fintype.card V : ℝ)) * F x ((σ g).symm x) := by
    intro g
    have e : -K * dist (L2Fin.of f) (L2Fin.permHom (σ g) (L2Fin.of f)) ^ 2 =
        ∑ x, (1 / (Fintype.card V : ℝ)) • (-K * dist (f x) (f ((σ g).symm x)) ^ 2) := by
      rw [L2Fin.dist_sq, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [L2Fin.permHom_val, L2Fin.of_val, L2Fin.of_val, smul_eq_mul]
      ring
    rw [e]
    have hj := (convexOn_rpow_left two_pos).map_sum_le (t := Finset.univ)
      (w := fun _ => 1 / (Fintype.card V : ℝ))
      (p := fun x => -K * dist (f x) (f ((σ g).symm x)) ^ 2)
      (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp)
      (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using hj
  have hrowx : ∀ x, ∑ g ∈ E, F x ((σ g).symm x) ≤
      (2 : ℝ) ^ K + if x ∈ B then (E.card : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · have h1 : ∑ g ∈ E, F x ((σ g).symm x) ≤ ∑ g ∈ E, (1 : ℝ) :=
        Finset.sum_le_sum fun g _ => hF1 _ _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ K := (Real.rpow_pos_of_pos two_pos _).le
      linarith
    · have hinj : ∀ g ∈ E, ∀ g' ∈ E, (σ g).symm x = (σ g').symm x → g = g' := by
        intro g hg g' hg' h
        by_contra hne
        exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, g, hg, g', hg', hne, h⟩)
      rw [← Finset.sum_image (f := fun y => F x y) hinj]
      have h1 : ∑ y ∈ E.image fun g => (σ g).symm x, F x y ≤ ∑ y, F x y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hF0 x y
      have h2 := hrow x
      simp only [add_zero]
      exact h1.trans h2
  calc ∑ g ∈ E, (2 : ℝ) ^ (-K * dist (L2Fin.of f) (L2Fin.permHom (σ g) (L2Fin.of f)) ^ 2)
      ≤ ∑ g ∈ E, ∑ x, (1 / (Fintype.card V : ℝ)) * F x ((σ g).symm x) :=
        Finset.sum_le_sum fun g _ => hjensen g
    _ = (1 / (Fintype.card V : ℝ)) * ∑ x, ∑ g ∈ E, F x ((σ g).symm x) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ ≤ (1 / (Fintype.card V : ℝ)) * ∑ x, ((2 : ℝ) ^ K + if x ∈ B then (E.card : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hrowx x) (by positivity)
    _ = (2 : ℝ) ^ K + E.card * (B.card / Fintype.card V) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        field_simp

end Displacement

section Fixed

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

theorem card_fixed_div (ρ : Equiv.Perm V) :
    ((Finset.univ.filter fun x => ρ x = x).card : ℝ) / Fintype.card V = 1 - permDist ρ 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => ρ x = x)
  rw [Finset.card_univ] at h
  unfold permDist
  have h2 : ((Finset.univ.filter fun x => ρ x = x).card : ℝ) +
      ((Finset.univ.filter fun x => ¬ ρ x = x).card : ℝ) = Fintype.card V := by
    exact_mod_cast h
  have h3 : (Finset.univ.filter fun x => ρ x ≠ (1 : Equiv.Perm V) x) =
      Finset.univ.filter fun x => ¬ ρ x = x := rfl
  rw [h3, eq_sub_iff_add_eq, ← add_div, h2, div_self hcard.ne']

theorem bad_card_le {β : Type*} [DecidableEq β] (E : Finset β) (τ : β → Equiv.Perm V) :
    ((Finset.univ.filter fun x =>
        ∃ g ∈ E, ∃ g' ∈ E, g ≠ g' ∧ (τ g).symm x = (τ g').symm x).card : ℝ) /
      Fintype.card V ≤
      ∑ g ∈ E, ∑ g' ∈ E, if g ≠ g' then 1 - permDist (τ g * (τ g')⁻¹) 1 else 0 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hsub : (Finset.univ.filter fun x =>
      ∃ g ∈ E, ∃ g' ∈ E, g ≠ g' ∧ (τ g).symm x = (τ g').symm x) ⊆
      ((E ×ˢ E).filter fun p => p.1 ≠ p.2).biUnion fun p =>
        Finset.univ.filter fun x => (τ p.1 * (τ p.2)⁻¹) x = x := by
    intro x hx
    obtain ⟨g, hg, g', hg', hne, h⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_biUnion.2 ⟨(g, g'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hg, hg'⟩,
      hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩⟩
    show τ g ((τ g').symm x) = x
    rw [← h, Equiv.apply_symm_apply]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (E ×ˢ E).filter fun p => p.1 ≠ p.2)
    (t := fun p => Finset.univ.filter fun x => (τ p.1 * (τ p.2)⁻¹) x = x)
  have h3 : ((Finset.univ.filter fun x =>
      ∃ g ∈ E, ∃ g' ∈ E, g ≠ g' ∧ (τ g).symm x = (τ g').symm x).card : ℝ) ≤
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2),
        ((Finset.univ.filter fun x => (τ p.1 * (τ p.2)⁻¹) x = x).card : ℝ) := by
    exact_mod_cast h1.trans h2
  rw [div_le_iff₀ hcard]
  refine h3.trans (le_of_eq ?_)
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g' _ => ?_
  split_ifs
  · rw [← card_fixed_div, div_mul_cancel₀ _ hcard.ne']
  · simp

end Fixed

end

end B0039
