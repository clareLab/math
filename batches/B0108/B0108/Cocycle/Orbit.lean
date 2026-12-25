module

public import B0108.Cocycle.Basic

@[expose] public section

open MeasureTheory Filter Topology

namespace B0108

open B0039

noncomputable section

section Orbit

variable {Λ Y : Type*} [Group Λ] [MetricSpace Y] (ρ : Λ →* (Y ≃ᵢ Y))

def stabilizer (y : Y) : Subgroup Λ where
  carrier := {u | ρ u y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, IsometryEquiv.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc ρ a⁻¹ y = ρ a⁻¹ (ρ a y) := by rw [ha]
      _ = y := by rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem mem_stabilizer {y : Y} {u : Λ} : u ∈ stabilizer ρ y ↔ ρ u y = y := Iff.rfl

theorem finite_stabilizer (hρ : MetricallyProper ρ) (y : Y) :
    ((stabilizer ρ y : Subgroup Λ) : Set Λ).Finite :=
  (hρ y 0).subset fun u hu => by
    show dist y (ρ u y) ≤ 0
    rw [show ρ u y = y from hu, dist_self]

theorem dist_orbit_eq (u₀ u : Λ) (y : Y) :
    dist y (ρ (u₀⁻¹ * u) y) = dist (ρ u₀ y) (ρ u y) := by
  rw [← (ρ u₀).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]

theorem isClosed_orbit (hρ : MetricallyProper ρ) (y : Y) :
    IsClosed (Set.range fun u => ρ u y) := by
  refine closure_subset_iff_isClosed.1 fun z hz => ?_
  obtain ⟨b, ⟨u₀, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hz (1 / 2) (by norm_num)
  have hT : ((fun v => ρ (u₀ * v) y) '' {v | dist y (ρ v y) ≤ 1}).Finite := (hρ y 1).image _
  have hzT : z ∈ closure ((fun v => ρ (u₀ * v) y) '' {v | dist y (ρ v y) ≤ 1}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨b', ⟨u, rfl⟩, hb'⟩ := Metric.mem_closure_iff.1 hz (min ε (1 / 2)) (by positivity)
    refine ⟨ρ u y, ⟨u₀⁻¹ * u, ?_, ?_⟩, hb'.trans_le (min_le_left _ _)⟩
    · show dist y (ρ (u₀⁻¹ * u) y) ≤ 1
      rw [dist_orbit_eq]
      have h1 := dist_triangle_left (ρ u₀ y) (ρ u y) z
      have h2 := min_le_right ε (1 / 2 : ℝ)
      linarith
    · show ρ (u₀ * (u₀⁻¹ * u)) y = ρ u y
      rw [mul_inv_cancel_left]
  rw [hT.isClosed.closure_eq] at hzT
  obtain ⟨v, -, rfl⟩ := hzT
  exact ⟨u₀ * v, rfl⟩

end Orbit

section Selection

variable {Γ Λ Ω Y : Type*} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
  [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] {μ : Measure Ω} [MulAction Γ Ω]
  [MeasurableConstSMul Γ Ω] [ErgodicSMul Γ Ω μ] [MetricSpace Y] [Nonempty Y]
  [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [DiscreteMeasurableSpace Λ] in
theorem exists_transfer_of_equivariant (ρ : Λ →* (Y ≃ᵢ Y)) (hρ : MetricallyProper ρ)
    (α : Γ → Ω → Λ) {f : Ω → Y} (hf : Measurable f)
    (hfe : ∀ g, ∀ᵐ x ∂μ, f (g • x) = ρ (α g x) (f x)) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ x ∂μ, x ∈ E) ∧ ∀ x₀ ∈ E, ∃ h : Ω → Λ, Measurable h ∧
      (∀ x ∈ E, ρ (h x) (f x₀) = f x) ∧
      ∀ g, ∀ᵐ x ∂μ, (h (g • x))⁻¹ * α g x * h x ∈ stabilizer ρ (f x₀) := by
  classical
  have hsc : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  let yd : ℕ → Y := TopologicalSpace.denseSeq Y
  let φ : ℕ → Ω → ℝ := fun j x => ⨅ u : Λ, dist (yd j) (ρ u (f x))
  have hφm : ∀ j, Measurable (φ j) := fun j =>
    Measurable.iInf fun u => measurable_const.dist ((ρ u).continuous.measurable.comp hf)
  have hbdd : ∀ j x, BddBelow (Set.range fun u : Λ => dist (yd j) (ρ u (f x))) :=
    fun j x => ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
  have hφinv : ∀ j (g : Γ), ∀ᵐ x ∂μ, φ j (g • x) = φ j x := by
    intro j g
    filter_upwards [hfe g] with x hx
    show ⨅ u : Λ, dist (yd j) (ρ u (f (g • x))) = ⨅ u : Λ, dist (yd j) (ρ u (f x))
    rw [hx]
    have e : ∀ u : Λ, dist (yd j) (ρ u (ρ (α g x) (f x))) =
        (fun v => dist (yd j) (ρ v (f x))) (u * α g x) := fun u => by
      simp only [map_mul, IsometryEquiv.mul_apply]
    simp_rw [e]
    exact (Equiv.mulRight (α g x)).iInf_comp (g := fun v => dist (yd j) (ρ v (f x)))
  have hc : ∀ j, ∃ c, ∀ᵐ x ∂μ, φ j x = c := fun j =>
    ae_eq_const_of_ae_invariant (hφm j) (hφinv j)
  choose c hc using hc
  let E : Set Ω := ⋂ j, {x | φ j x = c j}
  have hEm : MeasurableSet E := MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (hφm j) measurable_const
  have hEae : ∀ᵐ x ∂μ, x ∈ E := by
    filter_upwards [ae_all_iff.2 hc] with x hx
    exact Set.mem_iInter.2 hx
  have horb : ∀ x ∈ E, ∀ x' ∈ E, ∃ v, ρ v (f x') = f x := by
    intro x hx x' hx'
    have hcl := isClosed_orbit ρ hρ (f x')
    suffices hmem : f x ∈ closure (Set.range fun u => ρ u (f x')) by
      rw [hcl.closure_eq] at hmem
      obtain ⟨v, hv⟩ := hmem
      exact ⟨v, hv⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Y).exists_dist_lt (f x)
      (half_pos hε)
    have hφx : φ j x < ε / 2 := by
      refine (ciInf_le (hbdd j x) 1).trans_lt ?_
      rw [map_one, IsometryEquiv.coe_one, id_eq, dist_comm]
      exact hj
    have heq : φ j x' = φ j x := by
      rw [show φ j x' = c j from Set.mem_iInter.1 hx' j, show φ j x = c j from
        Set.mem_iInter.1 hx j]
    rw [← heq] at hφx
    obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt hφx
    refine ⟨ρ v (f x'), ⟨v, rfl⟩, ?_⟩
    linarith [dist_triangle (f x) (yd j) (ρ v (f x'))]
  refine ⟨E, hEm, hEae, fun x₀ hx₀ => ?_⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Λ
  let E' : Set Ω := {x | ∃ m, ρ (e m) (f x₀) = f x}
  have hE'm : MeasurableSet E' := by
    have : E' = ⋃ m, f ⁻¹' {ρ (e m) (f x₀)} := by
      ext x
      simp only [E', Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        eq_comm]
    rw [this]
    exact MeasurableSet.iUnion fun m => hf (measurableSet_singleton _)
  let p : Ω → ℕ → Prop := fun x k => ρ (e k) (f x₀) = f x ∨ x ∉ E'
  have hp : ∀ x, ∃ k, p x k := by
    intro x
    by_cases hx : x ∈ E'
    · obtain ⟨m, hm⟩ := hx
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr hx⟩
  have hpm : ∀ k, MeasurableSet {x | p x k} := fun k =>
    (hf (measurableSet_singleton (ρ (e k) (f x₀)))).union hE'm.compl |>.congr (by
      ext x
      simp only [p, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, eq_comm])
  let h : Ω → Λ := fun x => e (Nat.find (hp x))
  have hhm : Measurable h := measurable_from_nat.comp (measurable_find hp hpm)
  have hhE : ∀ x ∈ E, ρ (h x) (f x₀) = f x := by
    intro x hx
    have hxE' : x ∈ E' := by
      obtain ⟨v, hv⟩ := horb x hx x₀ hx₀
      obtain ⟨m, rfl⟩ := he v
      exact ⟨m, hv⟩
    rcases Nat.find_spec (hp x) with h1 | h1
    · exact h1
    · exact absurd hxE' h1
  refine ⟨h, hhm, hhE, fun g => ?_⟩
  filter_upwards [hEae, ae_comp_smul g hEae, hfe g] with x hx hgx hfx
  rw [mem_stabilizer, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
    hhE x hx, ← hfx, ← hhE (g • x) hgx, map_inv, IsometryEquiv.inv_apply_self]

end Selection

end

end B0108
