module

public import B0135.Entropy.Basic
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace B0135

open Filter

variable {G : Type*} [Group G]

theorem coe_cosetOffset (H : Subgroup G) (g : G) :
    (cosetOffset H g : G) = ((g : G ⧸ H).out)⁻¹ * g := by
  have key : ∀ k : H, (g : G ⧸ H).out = g * k → (k : G)⁻¹ = ((g : G ⧸ H).out)⁻¹ * g := by
    intro k hk
    rw [hk, mul_inv_rev, inv_mul_cancel_right]
  rw [cosetOffset, Subgroup.coe_inv]
  exact key _ (QuotientGroup.mk_out_eq_mul H g).choose_spec

theorem mk_mul_of_mem (H : Subgroup G) (g : G) (h : H) :
    ((g * h : G) : G ⧸ H) = (g : G ⧸ H) := by
  rw [QuotientGroup.eq]
  simp

theorem cosetOffset_mul (H : Subgroup G) (g : G) (h : H) :
    cosetOffset H (g * h) = cosetOffset H g * h := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_cosetOffset, coe_cosetOffset, mk_mul_of_mem, mul_assoc]

theorem mem_coinducedShift_of_forall {H : Subgroup G} {A : Type*} {X : Set (H → A)}
    (hX : ∀ h : H, shift h '' X ⊆ X) (z : G ⧸ H → H → A) (hz : ∀ c, z c ∈ X) :
    (fun g : G => z (g : G ⧸ H) (cosetOffset H g)) ∈ coinducedShift H X := by
  simp only [coinducedShift, Set.mem_ofPred_eq]
  intro g
  have e : (fun h : H => z ((g * h : G) : G ⧸ H) (cosetOffset H (g * h))) =
      shift (cosetOffset H g)⁻¹ (z (g : G ⧸ H)) := by
    funext h
    simp only [shift, inv_inv, mk_mul_of_mem, cosetOffset_mul]
  rw [e]
  exact hX _ ⟨_, hz _, rfl⟩

theorem restrict_mem_of_mem_coinducedShift {H : Subgroup G} {A : Type*} {X : Set (H → A)}
    {y : G → A} (hy : y ∈ coinducedShift H X) : (fun h : H => y h) ∈ X := by
  simpa using hy 1

variable {H : Subgroup G} {A : Type*} {X : Set (H → A)} {c : ℕ → Subgroup G}

theorem forbiddenPoints_subgroup_subset (V : Type*) [MulAction G V] (W : Finset H) (φ : V → A) :
    forbiddenPoints (Γ := H) X W φ ⊆
      forbiddenPoints (coinducedShift H X) (W.map (Function.Embedding.subtype _)) φ := by
  intro v hv
  simp only [forbiddenPoints, Set.mem_ofPred_eq] at hv ⊢
  rintro ⟨y, hyY, hy⟩
  apply hv
  refine ⟨fun h => y h, restrict_mem_of_mem_coinducedShift hyY, fun w hw => ?_⟩
  have := hy (w : G) (Finset.mem_map.2 ⟨w, hw, rfl⟩)
  simp only [nameOn] at this ⊢
  rw [this, Subgroup.smul_def, Subgroup.coe_inv]

theorem topEntropy_coinducedShift_le [Finite A] (hc : ∀ j, (c j).FiniteIndex) :
    topEntropy (coinducedShift H X) c ≤ topEntropyOn (Γ := H) (fun j => G ⧸ c j) X := by
  show topEntropyOn (fun j => G ⧸ c j) (coinducedShift H X) ≤ _
  apply topEntropyOn_le_topEntropyOn
  intro W δ hδ
  refine ⟨W.map (Function.Embedding.subtype _), δ, hδ, Eventually.of_forall fun j => ?_⟩
  have := hc j
  refine logCard_div_mono (Set.ncard_le_ncard (fun φ hφ => ?_) (Set.toFinite _))
  simp only [topMicrostates, topMicrostatesOn, Set.mem_ofPred_eq] at hφ ⊢
  refine le_trans ?_ hφ
  exact_mod_cast Set.ncard_le_ncard (forbiddenPoints_subgroup_subset _ W φ) (Set.toFinite _)

open Classical in
theorem forbiddenPoints_coinducedShift_subset (hX : ∀ h : H, shift h '' X ⊆ X) (V : Type*)
    [MulAction G V] (W : Finset G) (φ : V → A) :
    forbiddenPoints (coinducedShift H X) W φ ⊆
      forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ ∪
        ⋃ w ∈ W, (fun v => ((w : G ⧸ H).out)⁻¹ • v) ⁻¹'
          forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ := by
  intro v hv
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, not_or, not_exists] at hcon
  obtain ⟨hv0, hw⟩ := hcon
  simp only [forbiddenPoints, Set.mem_ofPred_eq, not_not] at hv hv0 hw
  obtain ⟨x₀, hx₀, -⟩ := hv0
  have hchoice : ∀ d : G ⧸ H, ∃ x ∈ X,
      (∀ f ∈ W.image (cosetOffset H), x f = nameOn φ ((d.out)⁻¹ • v) f) ∨
      ¬ ∃ x ∈ X, ∀ f ∈ W.image (cosetOffset H), x f = nameOn φ ((d.out)⁻¹ • v) f := by
    intro d
    by_cases hd : ∃ x ∈ X, ∀ f ∈ W.image (cosetOffset H), x f = nameOn φ ((d.out)⁻¹ • v) f
    · obtain ⟨x, hx, hxf⟩ := hd
      exact ⟨x, hx, Or.inl hxf⟩
    · exact ⟨x₀, hx₀, Or.inr hd⟩
  choose z hzX hz using hchoice
  apply hv
  refine ⟨fun g : G => z (g : G ⧸ H) (cosetOffset H g), mem_coinducedShift_of_forall hX z hzX,
    fun w hwW => ?_⟩
  rcases hz (w : G ⧸ H) with hzw | hzw
  · show z (w : G ⧸ H) (cosetOffset H w) = nameOn φ v w
    rw [hzw _ (Finset.mem_image_of_mem _ hwW)]
    simp only [nameOn, Subgroup.smul_def, Subgroup.coe_inv, coe_cosetOffset, mul_inv_rev,
      inv_inv, mul_smul, smul_inv_smul]
  · exact absurd (hw w hwW) hzw

theorem topEntropyOn_le_topEntropy_coinducedShift [Finite A] (hc : ∀ j, (c j).FiniteIndex)
    (hX : ∀ h : H, shift h '' X ⊆ X) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ≤ topEntropy (coinducedShift H X) c := by
  classical
  show _ ≤ topEntropyOn (fun j => G ⧸ c j) (coinducedShift H X)
  apply topEntropyOn_le_topEntropyOn
  intro W δ hδ
  refine ⟨W.image (cosetOffset H), δ / (W.card + 1), div_pos hδ (by positivity),
    Eventually.of_forall fun j => ?_⟩
  have := hc j
  refine logCard_div_mono (Set.ncard_le_ncard (fun φ hφ => ?_) (Set.toFinite _))
  simp only [topMicrostates, topMicrostatesOn, Set.mem_ofPred_eq] at hφ ⊢
  have hpre : ∀ w ∈ W, ((fun v : G ⧸ c j => ((w : G ⧸ H).out)⁻¹ • v) ⁻¹'
      forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ).ncard =
      (forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ).ncard := fun w _ =>
    Set.ncard_preimage_of_injective_subset_range (MulAction.injective _)
      (fun b _ => ⟨((w : G ⧸ H).out) • b, inv_smul_smul _ b⟩)
  have hcount : (forbiddenPoints (coinducedShift H X) W φ).ncard ≤
      (W.card + 1) * (forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ).ncard := by
    refine (Set.ncard_le_ncard (forbiddenPoints_coinducedShift_subset hX _ W φ)
      (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
    refine (Nat.add_le_add_left (Finset.set_ncard_biUnion_le W _) _).trans ?_
    rw [Finset.sum_congr rfl hpre, Finset.sum_const, smul_eq_mul]
    exact le_of_eq (by ring)
  have hW : (0 : ℝ) < W.card + 1 := by positivity
  calc ((forbiddenPoints (coinducedShift H X) W φ).ncard : ℝ)
      ≤ (W.card + 1) * (forbiddenPoints (Γ := H) X (W.image (cosetOffset H)) φ).ncard := by
        exact_mod_cast hcount
    _ ≤ (W.card + 1) * (δ / (W.card + 1) * Nat.card (G ⧸ c j)) :=
        mul_le_mul_of_nonneg_left hφ hW.le
    _ = δ * Nat.card (G ⧸ c j) := by field_simp

theorem topEntropy_coinducedShift [Finite A] (hc : ∀ j, (c j).FiniteIndex)
    (hX : ∀ h : H, shift h '' X ⊆ X) :
    topEntropy (coinducedShift H X) c = topEntropyOn (Γ := H) (fun j => G ⧸ c j) X :=
  le_antisymm (topEntropy_coinducedShift_le hc) (topEntropyOn_le_topEntropy_coinducedShift hc hX)

end B0135
