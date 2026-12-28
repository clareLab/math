module

public import B0176.Valuation.ResidueCoefficients
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

noncomputable section

namespace B0176

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) (D : AddSubgroup Γ)

def coarsening : Subring K where
  carrier := {x | ∃ δ ∈ D, (δ : WithTop Γ) ≤ v x}
  zero_mem' := ⟨0, D.zero_mem, by rw [v.map_zero]; exact le_top⟩
  one_mem' := ⟨0, D.zero_mem, by rw [v.map_one, WithTop.coe_zero]⟩
  neg_mem' := by
    rintro x ⟨δ, hδ, hx⟩
    exact ⟨δ, hδ, by rwa [v.map_neg]⟩
  add_mem' := by
    rintro x y ⟨δ, hδ, hx⟩ ⟨ε, hε, hy⟩
    rcases le_total δ ε with h | h
    · exact ⟨δ, hδ, v.map_le_add hx ((WithTop.coe_le_coe.mpr h).trans hy)⟩
    · exact ⟨ε, hε, v.map_le_add ((WithTop.coe_le_coe.mpr h).trans hx) hy⟩
  mul_mem' := by
    rintro x y ⟨δ, hδ, hx⟩ ⟨ε, hε, hy⟩
    exact ⟨δ + ε, D.add_mem hδ hε, by rw [v.map_mul, WithTop.coe_add]; exact add_le_add hx hy⟩

theorem mem_coarsening_of_nonneg (x : K) (hx : 0 ≤ v x) : x ∈ coarsening v D :=
  ⟨0, D.zero_mem, hx⟩

def coarseningIdeal : Ideal (coarsening v D) where
  carrier := {x | ∀ δ ∈ D, (δ : WithTop Γ) < v (x : K)}
  zero_mem' := fun δ _ => by rw [Subring.coe_zero, v.map_zero]; exact WithTop.coe_lt_top _
  add_mem' := fun {x y} hx hy δ hδ => by
    rw [Subring.coe_add]
    exact (lt_min (hx δ hδ) (hy δ hδ)).trans_le (v.map_add _ _)
  smul_mem' := by
    intro x y hy δ hδ
    obtain ⟨γ, hγ, hx⟩ := x.property
    change (δ : WithTop Γ) < v ((x : K) * (y : K))
    rw [v.map_mul]
    have h := hy (δ - γ) (D.sub_mem hδ hγ)
    have h1 : (γ : WithTop Γ) + ↑(δ - γ) < (γ : WithTop Γ) + v (y : K) :=
      (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).mpr h
    rw [← WithTop.coe_add, add_comm γ, sub_add_cancel] at h1
    exact h1.trans_le (add_le_add hx le_rfl)

theorem coarseningIdeal_maximal : (coarseningIdeal v D).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h0 : (0 : WithTop Γ) < v 1 := h 0 D.zero_mem
    rw [v.map_one] at h0
    exact lt_irrefl _ h0
  · change ¬ ∀ δ ∈ D, (δ : WithTop Γ) < v (x : K) at hx
    push Not at hx
    obtain ⟨δ, hδ, hle⟩ := hx
    have h0 : (x : K) ≠ 0 := (v.ne_top_iff).mp (ne_of_lt (hle.trans_lt (WithTop.coe_lt_top _)))
    have hinv : (x : K)⁻¹ ∈ coarsening v D := by
      refine ⟨-δ, D.neg_mem hδ, ?_⟩
      apply (WithTop.add_le_add_iff_left ((v.ne_top_iff).mpr h0)).mp
      rw [← v.map_mul, mul_inv_cancel₀ h0, v.map_one]
      calc v (x : K) + ↑(-δ) ≤ (δ : WithTop Γ) + ↑(-δ) := add_le_add hle le_rfl
        _ = 0 := by rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    have he : (⟨(x : K)⁻¹, hinv⟩ : coarsening v D) * x = 1 :=
      Subtype.ext (inv_mul_cancel₀ h0)
    rw [← he]
    exact J.mul_mem_left _ hxJ

theorem exists_coarsening_residue :
    ∃ (k : Type u) (_ : Field k) (ψ : coarsening v D →+* k), Function.Surjective ψ ∧
      ∀ x ∈ coarsening v D, Series.residue (coarsening v D) ψ x = 0 ↔
        ∀ δ ∈ D, (δ : WithTop Γ) < v x := by
  let I := coarseningIdeal v D
  let _ := coarseningIdeal_maximal v D
  let _ := Ideal.Quotient.field I
  refine ⟨_, ‹Field ((coarsening v D) ⧸ I)›, Ideal.Quotient.mk I,
    Ideal.Quotient.mk_surjective, fun x hx => ?_⟩
  rw [Series.residue_of_mem _ _ hx, Ideal.Quotient.eq_zero_iff_mem]
  rfl

end B0176
