module

public import B0138.Variety.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0138

open Finset B0055 Function

open scoped Classical

namespace MultilinearSystem

variable {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype W] {k : ℕ}

theorem exists_outer_system (Γ : MultilinearSystem K W k) (s : ℕ) :
    ∃ Δ : MultilinearSystem K W k, Δ.size = 2 ^ k * s ∧ Γ.variety ⊆ Δ.variety ∧
      #(univ.filter fun x => x ∈ Δ.variety ∧ x ∉ Γ.variety) * Fintype.card K ^ s ≤
        Fintype.card W ^ k := by
  let M := Finset (Fin k) → Fin s → Fin Γ.size → K
  let g : M → Finset (Fin k) × Fin s → (Fin k → W) → K := fun μ p x =>
    ∑ j ∈ univ.filter (fun j => Γ.support j = p.1), μ p.1 p.2 j * Γ.form j x
  have hg : ∀ μ p, IsMultilinearOn p.1 (g μ p) := fun μ p =>
    IsMultilinearOn.sum _ fun j hj => ((mem_filter.1 hj).2 ▸ Γ.isMultilinearOn j).const_mul _
  let Δ : M → MultilinearSystem K W k := fun μ => ofFintype (fun p => p.1) (g μ) (hg μ)
  have hsize : ∀ μ, (Δ μ).size = 2 ^ k * s := fun μ => by
    simp [Δ, size_ofFintype, Fintype.card_prod, Fintype.card_finset]
  have hsub : ∀ μ, Γ.variety ⊆ (Δ μ).variety := fun μ x hx => by
    rw [mem_variety_ofFintype]
    intro p
    exact sum_eq_zero fun j _ => by rw [mem_variety.1 hx j, mul_zero]
  have hcount : ∀ x, x ∉ Γ.variety →
      #(univ.filter fun μ : M => x ∈ (Δ μ).variety) * Fintype.card K ^ s ≤ Fintype.card M := by
    intro x hx
    obtain ⟨j0, hj0⟩ : ∃ j, Γ.form j x ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (mem_variety.2 h)
    let ψ : M →ₗ[K] (Fin s → K) :=
      { toFun := fun μ l => g μ (Γ.support j0, l) x
        map_add' := fun μ ν => by
          funext l
          simp only [g, Pi.add_apply]
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => add_mul _ _ _
        map_smul' := fun c μ => by
          funext l
          simp only [g, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun j _ => by rw [← mul_assoc]; rfl }
    have hψ : Surjective ψ := by
      intro v
      refine ⟨fun I l j => if I = Γ.support j0 ∧ j = j0 then v l / Γ.form j0 x else 0, ?_⟩
      funext l
      simp only [ψ, g, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_eq_single j0]
      · simp [hj0]
      · intro j _ hj
        simp [hj]
      · intro h
        exact (h (mem_filter.2 ⟨mem_univ j0, rfl⟩)).elim
    have hE : (univ.filter fun μ : M => x ∈ (Δ μ).variety) ⊆
        univ.filter fun μ => μ ∈ LinearMap.ker ψ := by
      intro μ hμ
      simp only [mem_filter, mem_univ, true_and] at hμ ⊢
      rw [LinearMap.mem_ker]
      funext l
      exact (mem_variety_ofFintype.1 hμ) (Γ.support j0, l)
    have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ψ)
    have h2 : Nat.card (M ⧸ LinearMap.ker ψ) = Fintype.card K ^ s := by
      rw [Nat.card_congr ψ.quotKerEquivRange.toEquiv, LinearMap.range_eq_top.2 hψ,
        Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin]
    calc _ ≤ #(univ.filter fun μ => μ ∈ LinearMap.ker ψ) * Fintype.card K ^ s :=
          Nat.mul_le_mul_right _ (card_le_card hE)
      _ = Nat.card (LinearMap.ker ψ) * Nat.card (M ⧸ LinearMap.ker ψ) := by
          rw [h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = Fintype.card M := by rw [← h1, Nat.card_eq_fintype_card]
  have hswap : ∑ μ : M, #(univ.filter fun x => x ∈ (Δ μ).variety ∧ x ∉ Γ.variety) =
      ∑ x ∈ univ.filter (fun x => x ∉ Γ.variety),
        #(univ.filter fun μ : M => x ∈ (Δ μ).variety) := by
    calc _ = ∑ μ : M, ∑ x : Fin k → W,
          (if x ∈ (Δ μ).variety ∧ x ∉ Γ.variety then 1 else 0) := by
          simp only [card_filter]
      _ = ∑ x : Fin k → W, ∑ μ : M,
          (if x ∈ (Δ μ).variety ∧ x ∉ Γ.variety then 1 else 0) := sum_comm
      _ = _ := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Γ.variety
          · simp [hx]
          · simp only [hx, not_false_eq_true, and_true, ↓reduceIte, card_filter]
  have hsum : ∑ μ : M, #(univ.filter fun x => x ∈ (Δ μ).variety ∧ x ∉ Γ.variety) *
      Fintype.card K ^ s ≤ ∑ _μ : M, Fintype.card W ^ k := by
    rw [← sum_mul, hswap, sum_mul]
    calc _ ≤ ∑ x ∈ univ.filter (fun x => x ∉ Γ.variety), Fintype.card M :=
          sum_le_sum fun x hx => hcount x (mem_filter.1 hx).2
      _ ≤ ∑ _x : Fin k → W, Fintype.card M := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          rw [sum_const, sum_const, card_univ, card_univ, smul_eq_mul, smul_eq_mul,
            Fintype.card_fun, Fintype.card_fin, mul_comm]
  obtain ⟨μ, -, hμ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨Δ μ, hsize μ, hsub μ, hμ⟩

end MultilinearSystem

end B0138
