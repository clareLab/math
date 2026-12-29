module

public import B0182.Correspondence.QuotientAction
public import B0182.Correspondence.Seminorm
public import B0182.HostKra.Order

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology

variable {Γ Γ' X : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [MeasurableSpace X]
  [AddAction Γ X] [AddAction Γ' X] {μ : Measure X}
  (q : Γ →+ Γ') (hq : ∀ γ : Γ, ∀ᵐ x ∂μ, q γ +ᵥ x = γ +ᵥ x)

include hq

theorem cubeAverage_map_of_ae_vadd (H : AddSubgroup Γ) [Fintype H] [Fintype (H.map q)]
    (s : ℕ) (f : X → ℂ) :
    Statements.cubeAverage μ H s f = Statements.cubeAverage μ (H.map q) s f := by
  rw [cubeAverage_eq_integral_cubeProduct, cubeAverage_eq_integral_cubeProduct]
  congr 1
  refine Eq.trans ?_ (expect_comp_surjective (subgroupMapPi q H s)
    (subgroupMapPi_surjective q H s) (fun k => ∫ x, cubeProduct f (fun i => (k i : Γ')) x ∂μ))
  refine expect_congr rfl fun h _ => integral_congr_ae ?_
  have he : ∀ᵐ x ∂μ, ∀ ω : Fin s → Bool,
      q (∑ i, if ω i then (h i : Γ) else 0) +ᵥ x =
        (∑ i, if ω i then (h i : Γ) else 0) +ᵥ x :=
    ae_all_iff.2 fun ω => hq _
  filter_upwards [he] with x hx
  unfold cubeProduct
  refine prod_congr rfl fun ω _ => ?_
  rw [← hx ω, map_cubeSum]
  rfl

variable [IsProbabilityMeasure μ] [MeasurableConstVAdd Γ X] [MeasurableConstVAdd Γ' X]
  [VAddInvariantMeasure Γ X μ] [VAddInvariantMeasure Γ' X μ]

theorem ghkPow_eq_of_surjective (hs : Function.Surjective q)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ, ∃ n, γ ∈ E n)
    (k : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Statements.ghkPow (Γ := Γ) μ (k + 1) f =
      Statements.ghkPow (Γ := Γ') μ (k + 1) f := by
  classical
  let D := fun n => (E n).map q
  have hfin (n : ℕ) : Finite (D n) :=
    ((Set.toFinite (E n : Set Γ)).image q).to_subtype
  let : ∀ n, Fintype (D n) := fun n => Fintype.ofFinite _
  have hD : Monotone D := fun _ _ h => AddSubgroup.map_mono (hE h)
  have hc : ∀ δ, ∃ n, δ ∈ D n := by
    intro δ
    obtain ⟨γ, rfl⟩ := hs δ
    obtain ⟨n, hn⟩ := hcover γ
    exact ⟨n, AddSubgroup.mem_map_of_mem q hn⟩
  have h1 := tendsto_cubeAverage_ghkPow (μ := μ) E hE hcover k hf hC
  have h2 := tendsto_cubeAverage_ghkPow (μ := μ) D hD hc k hf hC
  exact tendsto_nhds_unique
    (h1.congr' (Eventually.of_forall fun n => cubeAverage_map_of_ae_vadd q hq (E n) (k + 1) f)) h2

theorem isOfOrderAtMost_of_surjective (hs : Function.Surjective q)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ, ∃ n, γ ∈ E n)
    {k : ℕ} (h : Statements.IsOfOrderAtMost Γ μ k) : Statements.IsOfOrderAtMost Γ' μ k := by
  intro f hf hz
  obtain ⟨g, C, hg, hC, e⟩ := exists_measurable_bound_ae_eq hf
  rw [ghkPow_congr_ae (k + 1) e] at hz
  apply h f hf
  rw [ghkPow_congr_ae (k + 1) e, ghkPow_eq_of_surjective q hq hs E hE hcover k hg hC, hz]

end B0182
