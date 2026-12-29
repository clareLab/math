module

public import B0189.Petz.RadiusLaws

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder

theorem pos_of_mem_powerTraceValues {q : ℝ} {ι : Type} {R : ι → ι → Prop} [Nonempty ι] {c : ℝ}
    (hc : c ∈ powerTraceValues q R) : 0 < c := by
  obtain ⟨hc0, d, T, B, hd, hT, hB, -, hcB⟩ := hc
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v⟩ := ‹Nonempty ι›
  refine lt_of_le_of_ne hc0 fun h => ?_
  have h1 := hcB v
  rw [← h, zero_mul] at h1
  linarith [re_trace_rpow_pos hT q]

theorem isEmpty_fin_of_eq_zero {n : ℕ} (h : n = 0) : IsEmpty (Fin n) :=
  ⟨fun v => by have := v.2; omega⟩

theorem mem_powerTraceValues_sumRel_inr {q : ℝ} {G H : Graph} (hG : G.n = 0) {c : ℝ}
    (hc : c ∈ powerTraceValues q H.rel) : c ∈ powerTraceValues q (sumRel G H) := by
  have := isEmpty_fin_of_eq_zero hG
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  refine ⟨hc0, d, T, Sum.elim (fun v => isEmptyElim v) B, hd, hT, ?_, ?_, ?_⟩
  · rintro (v | w)
    · exact isEmptyElim v
    · exact hB w
  · rintro (v | w) (v' | w') h
    · exact isEmptyElim v
    · exact isEmptyElim v
    · exact isEmptyElim v'
    · exact hR w w' h
  · rintro (v | w)
    · exact isEmptyElim v
    · exact hcB w

theorem mem_powerTraceValues_sumRel_inl {q : ℝ} {G H : Graph} (hH : H.n = 0) {c : ℝ}
    (hc : c ∈ powerTraceValues q G.rel) : c ∈ powerTraceValues q (sumRel G H) := by
  have := isEmpty_fin_of_eq_zero hH
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  refine ⟨hc0, d, T, Sum.elim B (fun w => isEmptyElim w), hd, hT, ?_, ?_, ?_⟩
  · rintro (v | w)
    · exact hB v
    · exact isEmptyElim w
  · rintro (v | w) (v' | w') h
    · exact hR v v' h
    · exact isEmptyElim w'
    · exact isEmptyElim w
    · exact isEmptyElim w
  · rintro (v | w)
    · exact hcB v
    · exact isEmptyElim w

theorem mem_powerTraceValues_of_sumRel_inl {q : ℝ} {G H : Graph} {c : ℝ}
    (hc : c ∈ powerTraceValues q (sumRel G H)) : c ∈ powerTraceValues q G.rel := by
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  exact ⟨hc0, d, T, fun v => B (.inl v), hd, hT, fun v => hB _, fun v w h => hR _ _ h,
    fun v => hcB _⟩

theorem mem_powerTraceValues_of_sumRel_inr {q : ℝ} {G H : Graph} {c : ℝ}
    (hc : c ∈ powerTraceValues q (sumRel G H)) : c ∈ powerTraceValues q H.rel := by
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  exact ⟨hc0, d, T, fun v => B (.inr v), hd, hT, fun v => hB _, fun v w h => hR _ _ h,
    fun v => hcB _⟩

section Scaling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem re_trace_rpow_smul {T : Matrix ι ι ℂ} (hT : T.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    (cfc (fun r : ℝ => r ^ q) (s • T)).trace.re =
      s ^ q * (cfc (fun r : ℝ => r ^ q) T).trace.re := by
  rw [cfc_rpow_smul hT hs, trace_smul, Complex.smul_re, smul_eq_mul]

theorem re_trace_rpow_fromBlocks {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ}
    {D : Matrix κ κ ℂ} (hA : A.IsHermitian) (hD : D.IsHermitian) (q : ℝ) :
    (cfc (fun r : ℝ => r ^ q) (fromBlocks A 0 0 D)).trace.re =
      (cfc (fun r : ℝ => r ^ q) A).trace.re + (cfc (fun r : ℝ => r ^ q) D).trace.re := by
  rw [cfc_fromBlocks hA hD, trace_fromBlocks, Complex.add_re]

end Scaling

theorem add_mem_powerTraceValues_sumRel {q : ℝ} (hq : 0 < q) (G H : Graph) {c₁ c₂ : ℝ}
    (h₁ : c₁ ∈ powerTraceValues q G.rel) (h₂ : c₂ ∈ powerTraceValues q H.rel) :
    c₁ + c₂ ∈ powerTraceValues q (sumRel G H) := by
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · exact mem_powerTraceValues_of_le (mem_powerTraceValues_sumRel_inr hG h₂)
      (by linarith [h₁.1])
  rcases Nat.eq_zero_or_pos H.n with hH | hH
  · exact mem_powerTraceValues_of_le (mem_powerTraceValues_sumRel_inl hH h₁)
      (by linarith [h₂.1])
  have : Nonempty (Fin G.n) := ⟨⟨0, hG⟩⟩
  have : Nonempty (Fin H.n) := ⟨⟨0, hH⟩⟩
  have hc₁ := pos_of_mem_powerTraceValues h₁
  have hc₂ := pos_of_mem_powerTraceValues h₂
  obtain ⟨-, d₁, T₁, B₁, hd₁, hT₁, hB₁, hR₁, hcB₁⟩ := h₁
  obtain ⟨-, d₂, T₂, B₂, hd₂, hT₂, hB₂, hR₂, hcB₂⟩ := h₂
  have : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  have : Nonempty (Fin d₂) := ⟨⟨0, hd₂⟩⟩
  have ht₁ := re_trace_rpow_pos hT₁ q
  have ht₂ := re_trace_rpow_pos hT₂ q
  set t₁ := (cfc (fun r : ℝ => r ^ q) T₁).trace.re
  set t₂ := (cfc (fun r : ℝ => r ^ q) T₂).trace.re
  set s₁ := (c₁ / t₁) ^ q⁻¹ with hs₁
  set s₂ := (c₂ / t₂) ^ q⁻¹ with hs₂
  have hs₁0 : 0 < s₁ := Real.rpow_pos_of_pos (div_pos hc₁ ht₁) _
  have hs₂0 : 0 < s₂ := Real.rpow_pos_of_pos (div_pos hc₂ ht₂) _
  have hs₁q : s₁ ^ q = c₁ / t₁ := by
    rw [hs₁, ← Real.rpow_mul (div_pos hc₁ ht₁).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hs₂q : s₂ ^ q = c₂ / t₂ := by
    rw [hs₂, ← Real.rpow_mul (div_pos hc₂ ht₂).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hsub : ∀ (X Y : Matrix (Fin d₁) (Fin d₁) ℂ) (Z : Matrix (Fin d₂) (Fin d₂) ℂ),
      fromBlocks X 0 0 Z - fromBlocks Y 0 0 0 = fromBlocks (X - Y) 0 0 Z := fun X Y Z => by
    rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hsub' : ∀ (X : Matrix (Fin d₁) (Fin d₁) ℂ) (Y Z : Matrix (Fin d₂) (Fin d₂) ℂ),
      fromBlocks X 0 0 Z - fromBlocks 0 0 0 Y = fromBlocks X 0 0 (Z - Y) := fun X Y Z => by
    rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hT : (fromBlocks (s₁ • T₁) 0 0 (s₂ • T₂)).PosDef :=
    posDef_fromBlocks (posDef_smul_of_pos hT₁ hs₁0) (posDef_smul_of_pos hT₂ hs₂0)
  have hval : (cfc (fun r : ℝ => r ^ q) (fromBlocks (s₁ • T₁) 0 0 (s₂ • T₂))).trace.re =
      c₁ + c₂ := by
    rw [re_trace_rpow_fromBlocks (posDef_smul_of_pos hT₁ hs₁0).1
      (posDef_smul_of_pos hT₂ hs₂0).1, re_trace_rpow_smul hT₁.posSemidef hs₁0.le,
      re_trace_rpow_smul hT₂.posSemidef hs₂0.le, hs₁q, hs₂q, div_mul_cancel₀ _ ht₁.ne',
      div_mul_cancel₀ _ ht₂.ne']
  have hc0 : 0 ≤ c₁ + c₂ := by linarith
  refine mem_powerTraceValues_of_witness hc0 (fromBlocks (s₁ • T₁) 0 0 (s₂ • T₂))
    (Sum.elim (fun v => fromBlocks (s₁ • B₁ v) 0 0 0) (fun w => fromBlocks 0 0 0 (s₂ • B₂ w)))
    hT ?_ ?_ ?_
  · rintro (v | w)
    · refine ⟨posSemidef_fromBlocks (posSemidef_smul_of_nonneg (hB₁ v).1 hs₁0.le)
        PosSemidef.zero, ?_⟩
      simp only [Sum.elim_inl]
      rw [hsub, ← smul_sub]
      exact posSemidef_fromBlocks (posSemidef_smul_of_nonneg (hB₁ v).2 hs₁0.le)
        (posSemidef_smul_of_nonneg hT₂.posSemidef hs₂0.le)
    · refine ⟨posSemidef_fromBlocks PosSemidef.zero
        (posSemidef_smul_of_nonneg (hB₂ w).1 hs₂0.le), ?_⟩
      simp only [Sum.elim_inr]
      rw [hsub', ← smul_sub]
      exact posSemidef_fromBlocks (posSemidef_smul_of_nonneg hT₁.posSemidef hs₁0.le)
        (posSemidef_smul_of_nonneg (hB₂ w).2 hs₂0.le)
  · rintro (v | w) (v' | w') h
    · simp only [Sum.elim_inl, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, smul_mul_smul_comm, hR₁ v v' h, smul_zero, fromBlocks_zero]
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · simp only [Sum.elim_inr, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, smul_mul_smul_comm, hR₂ w w' h, smul_zero, fromBlocks_zero]
  · rintro (v | w)
    · simp only [Sum.elim_inl]
      rw [hval, re_trace_rpow_fromBlocks (posSemidef_smul_of_nonneg (hB₁ v).1 hs₁0.le).1
        isHermitian_zero, cfc_rpow_zero_matrix hq, trace_zero, Complex.zero_re, add_zero,
        re_trace_rpow_smul (hB₁ v).1 hs₁0.le, hs₁q]
      have h1 : 1 ≤ c₁ / t₁ * (cfc (fun r : ℝ => r ^ q) (B₁ v)).trace.re := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht₁, one_mul]
        exact hcB₁ v
      nlinarith
    · simp only [Sum.elim_inr]
      rw [hval, re_trace_rpow_fromBlocks isHermitian_zero
        (posSemidef_smul_of_nonneg (hB₂ w).1 hs₂0.le).1, cfc_rpow_zero_matrix hq, trace_zero,
        Complex.zero_re, zero_add, re_trace_rpow_smul (hB₂ w).1 hs₂0.le, hs₂q]
      have h1 : 1 ≤ c₂ / t₂ * (cfc (fun r : ℝ => r ^ q) (B₂ w)).trace.re := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht₂, one_mul]
        exact hcB₂ w
      nlinarith

end B0189

end
