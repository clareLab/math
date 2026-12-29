module

public import B0182.Correspondence.Limit
public import B0182.HostKra.Correlation
public import B0182.HostKra.Monotone
public import B0182.Necessity.Quotient

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal BoundedContinuousFunction

attribute [local instance] shiftAction

section Seminorm

variable {Λ : Type*} [AddCommGroup Λ]

def evalZero : (Λ → closedBall (0 : ℂ) 1) → ℂ := fun ζ => (ζ 0 : ℂ)

theorem measurable_evalZero : Measurable (evalZero (Λ := Λ)) :=
  measurable_subtype_coe.comp (measurable_pi_apply 0)

theorem continuous_evalZero : Continuous (evalZero (Λ := Λ)) :=
  continuous_subtype_val.comp (continuous_apply 0)

theorem norm_evalZero_le (ζ : Λ → closedBall (0 : ℂ) 1) : ‖evalZero ζ‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (ζ 0).2

theorem measurableConstVAdd_closedBall : MeasurableConstVAdd Λ (Λ → closedBall (0 : ℂ) 1) :=
  ⟨fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _⟩

attribute [local instance] measurableConstVAdd_closedBall

theorem cubeAverage_eq_integral_cubeProduct {X : Type*} [MeasurableSpace X] [AddAction Λ X]
    (μ : Measure X) (H : AddSubgroup Λ) [Fintype H] (s : ℕ) (f : X → ℂ) :
    Statements.cubeAverage μ H s f =
      (𝔼 h : Fin s → H, ∫ x, cubeProduct f (fun i => (h i : Λ)) x ∂μ).re := rfl

theorem norm_cubeProduct_evalZero_le {s : ℕ} (h : Fin s → Λ) (ζ : Λ → closedBall (0 : ℂ) 1) :
    ‖cubeProduct evalZero h ζ‖ ≤ 1 :=
  (norm_cubeProduct_le norm_evalZero_le h ζ).trans_eq (one_pow _)

theorem continuous_cubeProduct_evalZero {s : ℕ} (h : Fin s → Λ) :
    Continuous (cubeProduct (evalZero (Λ := Λ)) h) := by
  unfold cubeProduct
  exact continuous_finsetProd _ fun ω _ => (Complex.continuous_conj.iterate _).comp
    (continuous_evalZero.comp (continuous_shift_closedBall _))

noncomputable def cubeProductBounded {s : ℕ} (h : Fin s → Λ) :
    (Λ → closedBall (0 : ℂ) 1) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨cubeProduct evalZero h, continuous_cubeProduct_evalZero h⟩
    2 fun x y => (dist_le_norm_add_norm (cubeProduct evalZero h x) (cubeProduct evalZero h y)).trans
      (by linarith [norm_cubeProduct_evalZero_le h x, norm_cubeProduct_evalZero_le h y])

theorem cubeProductBounded_apply {s : ℕ} (h : Fin s → Λ) (ζ : Λ → closedBall (0 : ℂ) 1) :
    cubeProductBounded h ζ = cubeProduct evalZero h ζ := rfl

theorem tendsto_cubeAverage [Countable Λ] {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (H : AddSubgroup Λ) [Fintype H] (s : ℕ) :
    Tendsto (fun j => Statements.cubeAverage (μs j : Measure (Λ → closedBall (0 : ℂ) 1)) H s
      evalZero) atTop
        (𝓝 (Statements.cubeAverage (ν : Measure (Λ → closedBall (0 : ℂ) 1)) H s evalZero)) := by
  have hint : ∀ h : Fin s → H, Tendsto (fun j => ∫ ζ, cubeProduct evalZero (fun i => (h i : Λ)) ζ
      ∂(μs j : Measure (Λ → closedBall (0 : ℂ) 1))) atTop
        (𝓝 (∫ ζ, cubeProduct evalZero (fun i => (h i : Λ)) ζ
          ∂(ν : Measure (Λ → closedBall (0 : ℂ) 1)))) := fun h => by
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ
      (cubeProductBounded fun i => (h i : Λ))
    simpa only [cubeProductBounded_apply] using this
  simp only [cubeAverage_eq_integral_cubeProduct, Finset.expect_eq_sum_div_card]
  exact (Complex.continuous_re.tendsto _).comp
    ((tendsto_finsetSum _ fun h _ => hint h).div_const _)

theorem le_cubeAverage_of_tendsto [Countable Λ]
    {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (H : AddSubgroup Λ) [Fintype H] (s : ℕ) {c : ℝ}
    (hc : ∀ j, c ≤ Statements.cubeAverage (μs j : Measure (Λ → closedBall (0 : ℂ) 1)) H s
      evalZero) :
    c ≤ Statements.cubeAverage (ν : Measure (Λ → closedBall (0 : ℂ) 1)) H s evalZero :=
  ge_of_tendsto' (tendsto_cubeAverage hμ H s) hc

theorem le_ghkPow_of_tendsto [Countable Λ]
    {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (s : ℕ) {c : ℝ}
    (hc : ∀ j (H : AddSubgroup Λ) [Fintype H],
      c ≤ Statements.cubeAverage (μs j : Measure (Λ → closedBall (0 : ℂ) 1)) H s evalZero) :
    c ≤ Statements.ghkPow (Γ := Λ) (ν : Measure (Λ → closedBall (0 : ℂ) 1)) s evalZero := by
  unfold Statements.ghkPow
  have : Nonempty {H : AddSubgroup Λ // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
  refine le_ciInf fun H => ?_
  let : Fintype H.1 := @Fintype.ofFinite _ H.2
  exact le_cubeAverage_of_tendsto hμ H.1 s fun j => hc j H.1

variable {G : Type*} [AddCommGroup G]

theorem map_cubeSum (L : Λ →+ G) {s : ℕ} (ω : Fin s → Bool) (h : Fin s → Λ) :
    L (∑ i, if ω i then h i else 0) = B0057.cubeSum ω fun i => L (h i) := by
  rw [map_sum, B0057.cubeSum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem evalZero_vadd_orbitPoint (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G) (x : G) (γ : Λ) :
    evalZero (γ +ᵥ orbitPoint f L x) = (f (x + L γ) : ℂ) := by
  change (f (x + L (0 + γ)) : ℂ) = _
  rw [zero_add]

def subgroupMapPi (L : Λ →+ G) (H : AddSubgroup Λ) (s : ℕ) : (Fin s → H) →+ (Fin s → H.map L) where
  toFun h i := ⟨L (h i), AddSubgroup.mem_map_of_mem L (h i).2⟩
  map_zero' := funext fun _ => Subtype.ext (by simp)
  map_add' _ _ := funext fun _ => Subtype.ext (by simp)

theorem subgroupMapPi_surjective (L : Λ →+ G) (H : AddSubgroup Λ) (s : ℕ) :
    Function.Surjective (subgroupMapPi L H s) := fun k => by
  choose x hx hxk using fun i => AddSubgroup.mem_map.1 (k i).2
  exact ⟨fun i => ⟨x i, hx i⟩, funext fun i => Subtype.ext (hxk i)⟩

variable [Fintype G]

omit [Fintype G] in
theorem cubeProduct_evalZero_orbitPoint (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G) {s : ℕ}
    (h : Fin s → Λ) (x : G) :
    cubeProduct evalZero h (orbitPoint f L x) =
      B0057.cubeProduct (fun _ y => (f y : ℂ)) x fun i => L (h i) := by
  simp only [cubeProduct, B0057.cubeProduct, B0057.conjPow,
    evalZero_vadd_orbitPoint, map_cubeSum]

theorem cubeAverage_empiricalMeasure (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    (H : AddSubgroup Λ) [Fintype H] (s : ℕ) :
    Statements.cubeAverage (empiricalMeasure f L) H s evalZero =
      (𝔼 h : Fin s → H, 𝔼 x : G,
        B0057.cubeProduct (fun _ y => (f y : ℂ)) x fun i => L (h i)).re := by
  rw [cubeAverage_eq_integral_cubeProduct]
  congr 1
  refine expect_congr rfl fun h _ => ?_
  rw [integral_empiricalMeasure f L (measurable_cubeProduct measurable_evalZero _)
    (norm_cubeProduct_evalZero_le _)]
  exact expect_congr rfl fun x _ => cubeProduct_evalZero_orbitPoint f L _ x

theorem expect_cubeProduct_subgroupMap (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    (H : AddSubgroup Λ) [Fintype H] [Fintype (H.map L)] (s : ℕ) :
    𝔼 h : Fin s → H, 𝔼 x : G,
        B0057.cubeProduct (fun _ y => (f y : ℂ)) x (fun i => L (h i)) =
      𝔼 k : Fin s → H.map L, 𝔼 x : G,
        B0057.cubeProduct (fun _ y => (f y : ℂ)) x fun i => (k i : G) :=
  expect_comp_surjective (subgroupMapPi L H s) (subgroupMapPi_surjective L H s)
    fun k => 𝔼 x : G, B0057.cubeProduct (fun _ y => (f y : ℂ)) x fun i => (k i : G)

theorem vaddInvariantMeasure_empiricalMeasure [Countable Λ] (f : G → closedBall (0 : ℂ) 1)
    (L : Λ →+ G) : VAddInvariantMeasure Λ (Λ → closedBall (0 : ℂ) 1) (empiricalMeasure f L) :=
  ⟨fun l s hs => by
    rw [← Measure.map_apply (show Measurable fun ζ : Λ → closedBall (0 : ℂ) 1 => l +ᵥ ζ from
      measurable_const_vadd l) hs, map_vadd_empiricalMeasure]⟩

theorem cubeAverage_empiricalMeasure_top (f : G → closedBall (0 : ℂ) 1)
    [Fintype (⊤ : AddSubgroup G)] (s : ℕ) :
    Statements.cubeAverage (empiricalMeasure f (AddMonoidHom.id G)) (⊤ : AddSubgroup G) s
        evalZero =
      (B0057.gowersAvg s fun x => (f x : ℂ)).re := by
  rw [cubeAverage_empiricalMeasure]
  congr 1
  have e := expect_comp_surjective (AddMonoidHom.compLeft (⊤ : AddSubgroup G).subtype (Fin s))
    (fun y => ⟨fun i => ⟨y i, AddSubgroup.mem_top _⟩, rfl⟩)
    fun y => 𝔼 x : G, B0057.cubeProduct (fun _ y => (f y : ℂ)) x y
  refine e.trans ?_
  rw [expect_comm]
  rfl

theorem gowersNorm_rpow_le_cubeAverage {s : ℕ} (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    (H : AddSubgroup Λ) [Fintype H] :
    gowersNorm (s + 1) (fun x => (f x : ℂ)) ^ ((2 : ℝ) ^ (s + 1)) ≤
      Statements.cubeAverage (empiricalMeasure f L) H (s + 1) evalZero := by
  classical
  let : Fintype (H.map L) := Fintype.ofFinite _
  let : Fintype (⊤ : AddSubgroup G) := Fintype.ofFinite _
  have := vaddInvariantMeasure_empiricalMeasure f (AddMonoidHom.id G)
  have h1 : Statements.cubeAverage (empiricalMeasure f L) H (s + 1) evalZero =
      Statements.cubeAverage (empiricalMeasure f (AddMonoidHom.id G)) (H.map L) (s + 1)
        evalZero := by
    rw [cubeAverage_empiricalMeasure f L, expect_cubeProduct_subgroupMap,
      cubeAverage_empiricalMeasure]
    rfl
  have h2 := cubeAverage_anti (μ := empiricalMeasure f (AddMonoidHom.id G)) (H.map L) ⊤ le_top s
    measurable_evalZero norm_evalZero_le
  have e : gowersNorm (s + 1) (fun x => (f x : ℂ)) =
      ‖B0057.gowersAvg (s + 1) fun x => (f x : ℂ)‖ ^ ((2 : ℝ) ^ (s + 1))⁻¹ := rfl
  rw [h1, e, Real.rpow_inv_rpow (norm_nonneg _) (by positivity),
    B0057.norm_gowersAvg (Nat.le_add_left 1 s), ← cubeAverage_empiricalMeasure_top]
  exact h2

theorem rpow_le_ghkPow_of_tendsto [Countable Λ] {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    [∀ j, Fintype (G j)] (f : ∀ j, G j → closedBall (0 : ℂ) 1) (L : ∀ j, Λ →+ G j)
    {μs : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)}
    (hμs : ∀ j, (μs j : Measure (Λ → closedBall (0 : ℂ) 1)) = empiricalMeasure (f j) (L j))
    {ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)} (hμ : Tendsto μs atTop (𝓝 ν))
    (s : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ j, η ≤ gowersNorm (s + 1) fun x => (f j x : ℂ)) :
    η ^ ((2 : ℝ) ^ (s + 1)) ≤
      Statements.ghkPow (Γ := Λ) (ν : Measure (Λ → closedBall (0 : ℂ) 1)) (s + 1) evalZero :=
  le_ghkPow_of_tendsto hμ (s + 1) fun j H _ => by
    rw [hμs j]
    exact (Real.rpow_le_rpow hη0 (hη j) (by positivity)).trans
      (gowersNorm_rpow_le_cubeAverage (f j) (L j) H)

end Seminorm

end B0182
