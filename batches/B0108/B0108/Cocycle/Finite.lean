module

public import B0108.Cocycle.Basic
public import B0039.Hadamard.Barycenter
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Logic.Equiv.List

@[expose] public section

open MeasureTheory Filter Pointwise

namespace B0108

open B0039

noncomputable section

theorem hadamardFixedPointProperty_of_finite (Γ : Type) [Group Γ] [Finite Γ] :
    HadamardFixedPointProperty Γ := by
  intro X _ ρ
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨x⟩ := ‹Nonempty X›
  let w : Γ → ℝ := fun _ => 1 / Fintype.card Γ
  have hw : ∀ g, 0 ≤ w g := fun g => by positivity
  have hsum : ∑ g, w g = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_self (by exact_mod_cast Fintype.card_ne_zero)]
  let y : Γ → X := fun g => ρ g x
  obtain ⟨b, hb⟩ := exists_min_wvar hw hsum y
  have hinv : ∀ h z, wvar w y (ρ h z) = wvar w y z := by
    intro h z
    show ∑ g, w g * dist (ρ h z) (y g) ^ 2 = ∑ g, w g * dist z (y g) ^ 2
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => w g * dist (ρ h z) (y g) ^ 2)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [w, y, Equiv.coe_mulLeft, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  refine ⟨b, fun h => ?_⟩
  have h1 := variance_ineq hw hsum y hb (ρ h b)
  rw [hinv] at h1
  have h2 : dist (ρ h b) b ^ 2 ≤ 0 := by linarith
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)))

theorem countable_of_closure_finset {Γ : Type*} [Group Γ] (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤) : Countable Γ := by
  let f : S × Bool → Γ := fun p => if p.2 then (p.1 : Γ) else (p.1 : Γ)⁻¹
  let ev : List (S × Bool) → Γ := fun l => (l.map f).prod
  let H : Subgroup Γ :=
    { carrier := Set.range ev
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp only [ev, List.map_append, List.prod_append]⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        refine ⟨(l.map fun p => (p.1, !p.2)).reverse, ?_⟩
        have hfg : (f ∘ fun p : S × Bool => (p.1, !p.2)) = (fun x => x⁻¹) ∘ f := by
          funext ⟨s, b⟩
          cases b <;> simp [f]
        show ((l.map fun p => (p.1, !p.2)).reverse.map f).prod = ((l.map f).prod)⁻¹
        rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map, hfg] }
  have hle : Subgroup.closure (S : Set Γ) ≤ H := (Subgroup.closure_le _).2 fun s hs =>
    ⟨[(⟨s, hs⟩, true)], by simp [ev, f]⟩
  rw [hS] at hle
  exact Function.Surjective.countable (f := ev) fun g => hle (Subgroup.mem_top g)

theorem exists_transfer_of_finite {Γ Λ Ω : Type*} [Group Γ] [Finite Γ] [Group Λ] [Countable Λ]
    [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] [ErgodicSMul Γ Ω μ]
    (α : Γ → Ω → Λ) (hα : ∀ g, Measurable (α g))
    (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) :
    ∃ (h : Ω → Λ) (L : Subgroup Λ), Measurable h ∧ (L : Set Λ).Finite ∧
      ∀ g, ∀ᵐ x ∂μ, (h (g • x))⁻¹ * α g x * h x ∈ L := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let A : Ω → Γ → Λ := fun x g => α g x
  have hA : Measurable A := Measurable.of_eval hα
  let Φ : (Γ → Λ) → Finset Λ := fun a => Finset.univ.image fun g => (a g)⁻¹
  let T : Ω → Finset Λ := fun x => Φ (A x)
  have hall : ∀ᵐ x ∂μ, ∀ g₁ g₂, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x := by
    rw [ae_all_iff]
    intro g₁
    rw [ae_all_iff]
    exact hc g₁
  have hTe : ∀ x, (∀ g₁ g₂, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) → ∀ g,
      T (g • x) = α g x • T x := by
    intro x hx g
    ext v
    simp only [T, Φ, A, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_smul_finset,
      smul_eq_mul]
    constructor
    · rintro ⟨g₁, rfl⟩
      refine ⟨(α (g₁ * g) x)⁻¹, ⟨g₁ * g, rfl⟩, ?_⟩
      rw [hx g₁ g, mul_inv_rev, mul_inv_cancel_left]
    · rintro ⟨w, ⟨g₁, rfl⟩, rfl⟩
      refine ⟨g₁ * g⁻¹, ?_⟩
      have h1 := hx (g₁ * g⁻¹) g
      rw [inv_mul_cancel_right] at h1
      rw [h1, mul_inv_rev, mul_inv_cancel_left]
  let Q := MulAction.orbitRel.Quotient Λ (Finset Λ)
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Q
  let φ : Ω → ℕ := fun x => enc (Quotient.mk (MulAction.orbitRel Λ (Finset Λ)) (T x))
  have hφm : Measurable φ :=
    (Measurable.of_discrete (f := fun a : Γ → Λ =>
      enc (Quotient.mk (MulAction.orbitRel Λ (Finset Λ)) (Φ a)))).comp hA
  have hφinv : ∀ g : Γ, ∀ᵐ x ∂μ, φ (g • x) = φ x := by
    intro g
    filter_upwards [hall] with x hx
    show enc (Quotient.mk _ (T (g • x))) = enc (Quotient.mk _ (T x))
    rw [hTe x hx g]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit (T x) (α g x)))
  obtain ⟨c, hcφ⟩ := ae_eq_const_of_ae_invariant (Γ := Γ) hφm hφinv
  obtain ⟨x₀, hx₀⟩ := hcφ.exists
  let F₀ : Finset Λ := T x₀
  have horb : ∀ x, φ x = c → ∃ u : Λ, u • F₀ = T x := by
    intro x hx
    have h1 : Quotient.mk (MulAction.orbitRel Λ (Finset Λ)) (T x) =
        Quotient.mk (MulAction.orbitRel Λ (Finset Λ)) F₀ := henc (hx.trans hx₀.symm)
    obtain ⟨u, hu⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h1)
    exact ⟨u, hu⟩
  let H : (Γ → Λ) → Λ := fun a =>
    if hx : ∃ u : Λ, u • F₀ = Φ a then Classical.choose hx else 1
  let h : Ω → Λ := fun x => H (A x)
  have hhm : Measurable h := (Measurable.of_discrete (f := H)).comp hA
  have hhT : ∀ x, φ x = c → h x • F₀ = T x := by
    intro x hx
    have hex := horb x hx
    have e : H (A x) = Classical.choose hex := dite_eq_left hex
    show H (A x) • F₀ = T x
    rw [e]
    exact Classical.choose_spec hex
  have hF₀ : F₀.Nonempty := ⟨(α 1 x₀)⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  obtain ⟨f₀, hf₀⟩ := hF₀
  refine ⟨h, MulAction.stabilizer Λ F₀, hhm, ?_, fun g => ?_⟩
  · refine ((F₀.finite_toSet.image fun v => v * f₀⁻¹)).subset fun u hu => ?_
    have hu' : u • F₀ = F₀ := MulAction.mem_stabilizer_iff.1 hu
    have h1 : u • f₀ ∈ u • F₀ := Finset.smul_mem_smul_finset hf₀
    rw [hu'] at h1
    exact ⟨u * f₀, h1, mul_inv_cancel_right u f₀⟩
  · filter_upwards [hall, hcφ, ae_comp_smul g hcφ] with x hx hxc hgxc
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hhT x hxc, ← hTe x hx g,
      ← hhT (g • x) hgxc, inv_smul_smul]

end

end B0108
