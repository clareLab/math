module

public import B0197.Profile.Recenter

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

def ProfileBound (ρ : ℕ → StrongDual ℝ (HorizontalFields k)) (η : ℝ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c L, IsProfile (ρ ∘ ψ) c L → ‖L‖ ≤ η

def ExtractionData (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (η : ℝ)
    (H : (ℕ → ℕ) → (ℕ → Heis k × ℤ) → Prop) {P : ℕ} (φ : ℕ → ℕ)
    (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k)) : Prop :=
  StrictMono φ ∧ (∀ p, IsProfile (Λ ∘ φ) (c p) (L p)) ∧ (∀ p, η < ‖L p‖) ∧
    (∀ p q, p ≠ q → IsOrthogonal (c p) (c q)) ∧ (∀ p, H φ (c p)) ∧
    ∀ p G, Tendsto (fun n => pushforward (coordinateMap (c p n).1 (c p n).2)
      (remainder (Λ ∘ φ) c L n) G) atTop (𝓝 0)

theorem pushforward_zero_apply (τ : Heis k ≃ₜ Heis k) (G : HorizontalFields k) :
    pushforward τ (0 : StrongDual ℝ (HorizontalFields k)) G = 0 := rfl

theorem remainder_snoc (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) {P : ℕ}
    (c : Fin P → ℕ → Heis k × ℤ) (c₁ : ℕ → Heis k × ℤ)
    (L : Fin P → StrongDual ℝ (HorizontalFields k)) (L₁ : StrongDual ℝ (HorizontalFields k))
    (n : ℕ) :
    remainder Λ (Fin.snoc (α := fun _ => ℕ → Heis k × ℤ) c c₁)
      (Fin.snoc (α := fun _ => StrongDual ℝ (HorizontalFields k)) L L₁) n =
      remainder Λ c L n - pushforward (coordinateMap (c₁ n).1 (c₁ n).2).symm L₁ := by
  rw [remainder, remainder, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

theorem tendsto_pushforward_recenter_orthogonal (hk : 0 < k) [Fact (0 < k)]
    {c c' : ℕ → Heis k × ℤ} (h : IsOrthogonal c c') {L : StrongDual ℝ (HorizontalFields k)}
    (hV : ∀ j, layerTransform hk j L = 0) (G : HorizontalFields k) :
    Tendsto (fun n => pushforward (coordinateMap (c' n).1 (c' n).2)
      (pushforward (coordinateMap (c n).1 (c n).2).symm L) G) atTop (𝓝 0) := by
  simp_rw [pushforward_recenter]
  exact tendsto_pushforward_orthogonal hk hV h G

theorem eq_zero_of_comparable [Fact (0 < k)] {ρ : ℕ → StrongDual ℝ (HorizontalFields k)}
    {B : ℝ} (hB : ∀ n, ‖ρ n‖ ≤ B) {c c' : ℕ → Heis k × ℤ} (hcomp : IsComparable c c')
    (hvan : ∀ G, Tendsto (fun n => pushforward (coordinateMap (c n).1 (c n).2) (ρ n) G) atTop
      (𝓝 0)) {L : StrongDual ℝ (HorizontalFields k)} (hL : IsProfile ρ c' L) : L = 0 := by
  obtain ⟨⟨a₀, ha₀⟩, q₀, hq₀⟩ := hcomp
  have hc : (2 : ℝ) ^ a₀ ≠ 0 := zpow_ne_zero a₀ two_ne_zero
  refine ContinuousLinearMap.ext fun G => ?_
  have h1 := tendsto_pushforward_of_comparable (Λ := fun n =>
    pushforward (coordinateMap (c n).1 (c n).2) (ρ n)) (M := B)
    (fun n => (norm_pushforward_le _ _).trans (hB n)) (L := 0) hc hq₀
    (fun G => by simpa only [pushforward_zero_apply, zero_apply] using hvan G) G
  rw [pushforward_zero_apply] at h1
  refine tendsto_nhds_unique (hL G) (h1.congr fun n => ?_)
  have key : ∀ y, affineHomeomorph (relativeCenter c c' n) hc y =
      affineHomeomorph (relativeShift (c n).1 (c' n).1 (c n).2)
        (zpow_ne_zero ((c n).2 - (c' n).2) (two_ne_zero : (2 : ℝ) ≠ 0)) y := fun y => by
    show dilation ((2 : ℝ) ^ a₀) (relativeCenter c c' n * y) =
      dilation ((2 : ℝ) ^ ((c n).2 - (c' n).2)) (relativeCenter c c' n * y)
    rw [show (c n).2 - (c' n).2 = a₀ from ha₀ n]
  rw [pushforward_coordinateMap_eq (c n).1 (c' n).1 (c n).2 (c' n).2, pushforward_congr key]

theorem pushforward_sub_apply (τ : Heis k ≃ₜ Heis k) (A B : StrongDual ℝ (HorizontalFields k))
    (G : HorizontalFields k) : pushforward τ (A - B) G = pushforward τ A G - pushforward τ B G := by
  simp only [pushforward_apply, sub_apply]

theorem extractionData_zero (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (η : ℝ)
    (H : (ℕ → ℕ) → (ℕ → Heis k × ℤ) → Prop) :
    ExtractionData Λ η H (P := 0) (fun n => n) Fin.elim0 Fin.elim0 :=
  ⟨strictMono_id, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0,
    fun p => p.elim0⟩

theorem card_mul_le_of_extractionData (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {η : ℝ} {H : (ℕ → ℕ) → (ℕ → Heis k × ℤ) → Prop} {P : ℕ}
    {φ : ℕ → ℕ} {c : Fin P → ℕ → Heis k × ℤ} {L : Fin P → StrongDual ℝ (HorizontalFields k)}
    (hD : ExtractionData Λ η H φ c L) : (P : ℝ) * η ≤ M := by
  obtain ⟨hφ, hL, hlarge, horth, -, -⟩ := hD
  have hV : ∀ p j, layerTransform hk j (L p) = 0 := fun p j =>
    layerTransform_eq_zero_of_isProfile hk (hE.comp hφ) (hL p) j
  have h := sum_norm_le_of_orthogonal hk (Λ := Λ ∘ φ) (fun n => hM (φ n)) c L hL
    (fun p y => measure_singleton_eq_zero_of_layerTransform hk (hV p) y) horth
  have h2 : ∑ _p : Fin P, η ≤ ∑ p, ‖L p‖ := Finset.sum_le_sum fun p _ => (hlarge p).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

theorem extraction_step (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {η : ℝ} (hη : 0 < η) {H : (ℕ → ℕ) → (ℕ → Heis k × ℤ) → Prop}
    (hH_mono : ∀ φ c (ψ : ℕ → ℕ), StrictMono ψ → H φ c → H (φ ∘ ψ) (c ∘ ψ))
    (hH_ex : ∀ φ c L, StrictMono φ → IsProfile (Λ ∘ φ) c L → L ≠ 0 →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ H (φ ∘ ψ) (c ∘ ψ))
    {P : ℕ} {φ : ℕ → ℕ} {c : Fin P → ℕ → Heis k × ℤ}
    {L : Fin P → StrongDual ℝ (HorizontalFields k)} (hD : ExtractionData Λ η H φ c L)
    (hnot : ¬ ProfileBound (remainder (Λ ∘ φ) c L) η) :
    ∃ (φ' : ℕ → ℕ) (c' : Fin (P + 1) → ℕ → Heis k × ℤ)
      (L' : Fin (P + 1) → StrongDual ℝ (HorizontalFields k)), ExtractionData Λ η H φ' c' L' := by
  obtain ⟨hφ, hL, hlarge, horth, hH, hvan⟩ := hD
  have hV : ∀ p j, layerTransform hk j (L p) = 0 := fun p j =>
    layerTransform_eq_zero_of_isProfile hk (hE.comp hφ) (hL p) j
  have hBρ : ∀ n, ‖remainder (Λ ∘ φ) c L n‖ ≤ M + ∑ p, ‖L p‖ := fun n =>
    (norm_remainder_le _ c L n).trans (add_le_add (hM (φ n)) le_rfl)
  have hρE : EnergyVanishes hk (remainder (Λ ∘ φ) c L) :=
    energyVanishes_remainder (hE.comp hφ) c L hV
  simp only [ProfileBound, not_forall, not_le] at hnot
  obtain ⟨ψ, hψ, c₀, L₀, hP₀, hL₀⟩ := hnot
  obtain ⟨ψ₁, hψ₁, hgood⟩ := exists_subseq_forall_mem (Finset.univ : Finset (Fin P))
    (fun p χ => IsComparable (c p ∘ ψ ∘ χ) (c₀ ∘ χ) ∨ IsOrthogonal (c p ∘ ψ ∘ χ) (c₀ ∘ χ))
    (fun p χ _ => by
      obtain ⟨ψ', hψ', h⟩ := exists_subseq_comparable_or_orthogonal (c p ∘ ψ ∘ χ) (c₀ ∘ χ)
      exact ⟨ψ', hψ', h⟩)
    (fun p χ ψ' hψ' h => h.elim (fun h => Or.inl (h.comp hψ')) (fun h => Or.inr (h.comp hψ')))
  have hψ₂ : StrictMono (ψ ∘ ψ₁) := hψ.comp hψ₁
  have hP₁ : IsProfile (remainder (Λ ∘ φ) c L ∘ (ψ ∘ ψ₁)) (c₀ ∘ ψ₁) L₀ := hP₀.comp hψ₁
  have hL₀ne : L₀ ≠ 0 := fun h => by
    rw [h, ContinuousLinearMap.opNorm_zero] at hL₀
    linarith
  have hV₀ : ∀ j, layerTransform hk j L₀ = 0 :=
    layerTransform_eq_zero_of_isProfile hk (hρE.comp hψ₂) hP₁
  have horth₁ : ∀ p, IsOrthogonal (c p ∘ (ψ ∘ ψ₁)) (c₀ ∘ ψ₁) := by
    intro p
    rcases hgood p (Finset.mem_univ p) with hcomp | horth'
    · exact absurd (eq_zero_of_comparable (ρ := remainder (Λ ∘ φ) c L ∘ (ψ ∘ ψ₁))
        (fun n => hBρ _) hcomp (fun G => (hvan p G).comp hψ₂.tendsto_atTop) hP₁) hL₀ne
    · exact horth'
  have hPΛ : IsProfile (Λ ∘ φ ∘ (ψ ∘ ψ₁)) (c₀ ∘ ψ₁) L₀ := by
    intro G
    have h1 := (hP₁ G).add (tendsto_finsetSum (Finset.univ : Finset (Fin P)) fun p _ =>
      tendsto_pushforward_recenter_orthogonal hk (horth₁ p) (hV p) G)
    rw [Finset.sum_const_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [pushforward_remainder_apply, sub_add_cancel]
    rfl
  obtain ⟨ψ₃, hψ₃, hH₃⟩ := hH_ex (φ ∘ (ψ ∘ ψ₁)) (c₀ ∘ ψ₁) L₀ (hφ.comp hψ₂) hPΛ hL₀ne
  have hχ : StrictMono (ψ ∘ ψ₁ ∘ ψ₃) := hψ₂.comp hψ₃
  refine ⟨φ ∘ (ψ ∘ ψ₁ ∘ ψ₃),
    Fin.snoc (α := fun _ => ℕ → Heis k × ℤ) (fun p => c p ∘ (ψ ∘ ψ₁ ∘ ψ₃)) (c₀ ∘ ψ₁ ∘ ψ₃),
    Fin.snoc (α := fun _ => StrongDual ℝ (HorizontalFields k)) L L₀, hφ.comp hχ,
    fun p => ?_, fun p => ?_, fun p q hpq => ?_, fun p => ?_, fun p G => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) p
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hPΛ.comp hψ₃
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hL i).comp hχ
  · refine Fin.lastCases ?_ (fun i => ?_) p
    · rw [Fin.snoc_last]
      exact hL₀
    · rw [Fin.snoc_castSucc]
      exact hlarge i
  · revert hpq
    refine Fin.lastCases ?_ (fun i => ?_) p <;> refine Fin.lastCases ?_ (fun j => ?_) q <;>
      intro hpq
    · exact absurd rfl hpq
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact ((horth₁ j).comp hψ₃).symm hk
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (horth₁ i).comp hψ₃
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (horth i j fun h => hpq (by rw [h])).comp hχ
  · refine Fin.lastCases ?_ (fun i => ?_) p
    · rw [Fin.snoc_last]
      exact hH₃
    · rw [Fin.snoc_castSucc]
      exact hH_mono φ (c i) _ hχ (hH i)
  · simp_rw [remainder_snoc, pushforward_sub_apply]
    refine Fin.lastCases ?_ (fun i => ?_) p
    · simp only [Fin.snoc_last, pushforward_recenter_self]
      have h1 := (hP₁ G).comp hψ₃.tendsto_atTop
      have h2 := h1.sub (tendsto_const_nhds (x := L₀ G))
      rw [sub_self] at h2
      exact h2
    · simp only [Fin.snoc_castSucc]
      have h1 := (hvan i G).comp hχ.tendsto_atTop
      have h2 := h1.sub (tendsto_pushforward_recenter_orthogonal hk
        (((horth₁ i).comp hψ₃).symm hk) hV₀ G)
      rw [sub_zero] at h2
      exact h2

theorem exists_extraction (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {η : ℝ} (hη : 0 < η) (H : (ℕ → ℕ) → (ℕ → Heis k × ℤ) → Prop)
    (hH_mono : ∀ φ c (ψ : ℕ → ℕ), StrictMono ψ → H φ c → H (φ ∘ ψ) (c ∘ ψ))
    (hH_ex : ∀ φ c L, StrictMono φ → IsProfile (Λ ∘ φ) c L → L ≠ 0 →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ H (φ ∘ ψ) (c ∘ ψ)) :
    ∃ (P : ℕ) (φ : ℕ → ℕ) (c : Fin P → ℕ → Heis k × ℤ)
      (L : Fin P → StrongDual ℝ (HorizontalFields k)),
      ExtractionData Λ η H φ c L ∧ ProfileBound (remainder (Λ ∘ φ) c L) η := by
  have key : ∀ m : ℕ, (∃ (P : ℕ) (φ : ℕ → ℕ) (c : Fin P → ℕ → Heis k × ℤ)
      (L : Fin P → StrongDual ℝ (HorizontalFields k)),
      ExtractionData Λ η H φ c L ∧ ProfileBound (remainder (Λ ∘ φ) c L) η) ∨
      ∃ (φ : ℕ → ℕ) (c : Fin m → ℕ → Heis k × ℤ)
        (L : Fin m → StrongDual ℝ (HorizontalFields k)), ExtractionData Λ η H φ c L := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨fun n => n, Fin.elim0, Fin.elim0, extractionData_zero Λ η H⟩
    | succ m ih =>
      rcases ih with h | ⟨φ, c, L, hD⟩
      · exact Or.inl h
      · by_cases hB : ProfileBound (remainder (Λ ∘ φ) c L) η
        · exact Or.inl ⟨m, φ, c, L, hD, hB⟩
        · exact Or.inr (extraction_step hk hM hE hη hH_mono hH_ex hD hB)
  rcases key (⌊M / η⌋₊ + 1) with h | ⟨φ, c, L, hD⟩
  · exact h
  · exfalso
    have h1 := card_mul_le_of_extractionData hk hM hE hD
    have h2 := Nat.lt_floor_add_one (M / η)
    rw [div_lt_iff₀ hη] at h2
    push_cast at h1
    linarith

end

end B0197
