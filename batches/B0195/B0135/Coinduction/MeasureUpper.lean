module

public import B0135.Coinduction.Topological
public import B0135.Entropy.Measure

@[expose] public section

namespace B0135

open Filter MeasureTheory

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [MeasurableSpace A]

theorem measurable_coinducedShiftMap :
    Measurable (fun (x : G ⧸ H → H → A) (g : G) => x (g : G ⧸ H) (cosetOffset H g)) :=
  measurable_pi_iff.2 fun g =>
    (measurable_pi_apply (cosetOffset H g)).comp (measurable_pi_apply (g : G ⧸ H))

theorem exists_restrict_eq {B : Type*} (W : Finset H) (a : W → B) :
    ∃ a' : (W.map (Function.Embedding.subtype _)) → B,
      (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩) = a := by
  have hH : ∀ w' : (W.map (Function.Embedding.subtype _)), (w' : G) ∈ H := by
    rintro ⟨g, hg⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hg
    exact w.2
  have hW : ∀ w' : (W.map (Function.Embedding.subtype _)), (⟨w', hH w'⟩ : H) ∈ W := by
    rintro ⟨g, hg⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hg
    exact hw
  exact ⟨fun w' => a ⟨⟨w', hH w'⟩, hW w'⟩, rfl⟩

theorem mem_cylinder_map {B : Type*} (W : Finset H)
    (a' : (W.map (Function.Embedding.subtype _)) → B) (x : G → B) :
    x ∈ cylinder (W.map (Function.Embedding.subtype _)) a' ↔
      (fun h : H => x h) ∈ cylinder W (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩) := by
  simp only [cylinder, Set.mem_ofPred_eq]
  constructor
  · intro hx w
    exact hx ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩
  · rintro hx ⟨g, hg⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hg
    exact hx ⟨w, hw⟩

theorem frequencyOn_map_subtype {B V : Type*} [MulAction G V] (φ : V → B) (W : Finset H)
    (a' : (W.map (Function.Embedding.subtype _)) → B) :
    frequencyOn φ (W.map (Function.Embedding.subtype _)) a' =
      frequencyOn (Γ := H) φ W (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩) := by
  have hset : {v : V | nameOn φ v ∈ cylinder (W.map (Function.Embedding.subtype _)) a'} =
      {v | nameOn (Γ := H) φ v ∈
        cylinder W (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩)} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [mem_cylinder_map]
    rfl
  unfold frequencyOn
  rw [hset]

theorem coinducedShiftMeasure_cylinder_map [MeasurableSingletonClass A] (μ : Measure (H → A))
    [IsProbabilityMeasure μ] (hμ : IsShiftInvariant μ) (W : Finset H)
    (a' : (W.map (Function.Embedding.subtype _)) → A) :
    coinducedShiftMeasure H μ (cylinder (W.map (Function.Embedding.subtype _)) a') =
      μ (cylinder W (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩)) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H (1 : G)
  rw [one_mul] at hk
  set c₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hpre : (fun (x : G ⧸ H → H → A) (g : G) => x (g : G ⧸ H) (cosetOffset H g)) ⁻¹'
      cylinder (W.map (Function.Embedding.subtype _)) a' =
      Function.eval c₀ ⁻¹' (shift k ⁻¹'
        cylinder W (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩)) := by
    ext x
    simp only [Set.mem_preimage]
    rw [mem_cylinder_map]
    simp only [cylinder, Set.mem_ofPred_eq, shift, Function.eval]
    have e1 : ∀ w : H, ((w : G) : G ⧸ H) = c₀ := fun w => by
      have := mk_mul_of_mem H 1 w
      rwa [one_mul] at this
    have e2 : ∀ w : H, cosetOffset H (w : G) = k⁻¹ * w := fun w => by
      apply Subtype.ext
      rw [coe_cosetOffset, e1 w, Subgroup.coe_mul, Subgroup.coe_inv, ← hk]
    simp only [e1, e2]
  rw [coinducedShiftMeasure,
    Measure.map_apply measurable_coinducedShiftMap (measurableSet_cylinder _ _), hpre]
  have h1 := (measurePreserving_eval_infinitePi (fun _ : G ⧸ H => μ) c₀).measure_preimage
    ((measurable_shift k) (measurableSet_cylinder W
      (fun w : W => a' ⟨(w : G), Finset.mem_map_of_mem _ w.2⟩))).nullMeasurableSet
  rw [h1]
  show μ (shift k ⁻¹' _) = _
  rw [← Measure.map_apply (measurable_shift k) (measurableSet_cylinder _ _), hμ k]

variable {c : ℕ → Subgroup G}

theorem relMeasureEntropyOn_coinducedShiftMeasure_le {A' : Type*} [Finite A]
    [MeasurableSingletonClass A] (hc : ∀ j, (c j).FiniteIndex) (μ : Measure (H → A))
    [IsProbabilityMeasure μ] (hμ : IsShiftInvariant μ) (q : A → A') :
    relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q ≤
      relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q := by
  apply relMeasureEntropyOn_le_relMeasureEntropyOn
  intro W ε hε
  refine ⟨W.map (Function.Embedding.subtype _), ε, hε, Eventually.of_forall fun j => ?_⟩
  have := hc j
  refine logCard_div_mono (Set.ncard_le_ncard (Set.image_mono fun φ hφ => ?_)
    ((Set.toFinite _).image _))
  simp only [measureMicrostatesOn, Set.mem_ofPred_eq] at hφ ⊢
  intro a
  obtain ⟨a', rfl⟩ := exists_restrict_eq W a
  have := hφ a'
  rwa [frequencyOn_map_subtype, coinducedShiftMeasure_cylinder_map μ hμ] at this

end B0135
