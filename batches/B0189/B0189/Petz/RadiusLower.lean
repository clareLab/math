module

public import B0189.Petz.RadiusSum

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

section Shorted

variable {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}

theorem mul_le_re_trace_rpow_shortedOperator {q : ℝ} (hq : 0 < q) (hT : T.PosDef)
    {ι : Type} {R : ι → ι → Prop} [Nonempty (Fin d)] {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : IsSelfAdjoint Q) (B : ι → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ y, (B y).PosSemidef)
    (hBT : ∀ y, (T - B y).PosSemidef) (hQB : ∀ y, Q * B y = B y)
    (hR : ∀ y z, ¬ R y z → B y * B z = 0) {m : ℝ} (hm : 0 < m)
    (hmB : ∀ y, m ≤ (cfc (fun r : ℝ => r ^ q) (B y)).trace.re) :
    sInf (powerTraceValues q R) * m ≤
      (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re := by
  have hX := re_trace_rpow_nonneg (posSemidef_shortedOperator hT hQ) q
  refine le_of_forall_pos_le_add_rpow (K := d) (Nat.cast_nonneg d) hq fun ε hε => ?_
  set N := (cfc (fun r : ℝ => r ^ q) (shortedOperator T Q)).trace.re + d * ε ^ q with hN
  have hN0 : 0 ≤ N := by
    have := Real.rpow_nonneg hε.le q
    positivity
  have hmem := mem_powerTraceValues_of_shortedOperator hT hQ (R := R) B hB hBT hQB hR hq hε
    (div_nonneg hN0 hm.le) (c := N / m) fun y => by
      rw [Fintype.card_fin]
      calc N = N / m * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ N / m * (cfc (fun r : ℝ => r ^ q) (B y)).trace.re :=
          mul_le_mul_of_nonneg_left (hmB y) (div_nonneg hN0 hm.le)
  have h := csInf_le (powerTraceValues_bddBelow q R) hmem
  rwa [le_div_iff₀ hm] at h

end Shorted

theorem le_of_mem_powerTraceValues_sumRel {q : ℝ} (hq : 0 < q) (G H : Graph) {c : ℝ}
    (hc : c ∈ powerTraceValues q (sumRel G H)) :
    sInf (powerTraceValues q G.rel) + sInf (powerTraceValues q H.rel) ≤ c := by
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · have := isEmpty_fin_of_eq_zero hG
    rw [sInf_powerTraceValues_of_isEmpty, zero_add]
    exact csInf_le (powerTraceValues_bddBelow _ _) (mem_powerTraceValues_of_sumRel_inr hc)
  rcases Nat.eq_zero_or_pos H.n with hH | hH
  · have := isEmpty_fin_of_eq_zero hH
    rw [sInf_powerTraceValues_of_isEmpty H.rel, add_zero]
    exact csInf_le (powerTraceValues_bddBelow _ _) (mem_powerTraceValues_of_sumRel_inl hc)
  have : Nonempty (Fin G.n ⊕ Fin H.n) := ⟨.inl ⟨0, hG⟩⟩
  have hcpos := pos_of_mem_powerTraceValues hc
  obtain ⟨-, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ht := re_trace_rpow_pos hT q
  set t := (cfc (fun r : ℝ => r ^ q) T).trace.re with htdef
  set m := t / c with hmdef
  have hm : 0 < m := div_pos ht hcpos
  have hmB : ∀ x, m ≤ (cfc (fun r : ℝ => r ^ q) (B x)).trace.re := fun x => by
    rw [hmdef, div_le_iff₀ hcpos, mul_comm]
    exact hcB x
  have hS₁ : (∑ v, B (.inl v)).PosSemidef := posSemidef_sum _ fun v _ => (hB _).1
  have hS₂ : (∑ w, B (.inr w)).PosSemidef := posSemidef_sum _ fun w _ => (hB _).1
  set Q₁ := supportProjection (∑ v, B (.inl v)) with hQ₁def
  set Q₂ := supportProjection (∑ w, B (.inr w)) with hQ₂def
  have hQ₁ : IsSelfAdjoint Q₁ := isSelfAdjoint_supportProjection _
  have hQ₂ : IsSelfAdjoint Q₂ := isSelfAdjoint_supportProjection _
  have hQ₁Q₁ : Q₁ * Q₁ = Q₁ := supportProjection_mul_self hS₁.1
  have hQ₂Q₂ : Q₂ * Q₂ = Q₂ := supportProjection_mul_self hS₂.1
  have hQ₁₂ : Q₁ * Q₂ = 0 := supportProjection_mul_supportProjection_eq_zero hS₁.1 hS₂.1 (by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
      hR _ _ (by simp [sumRel]))
  have h₁ := mul_le_re_trace_rpow_shortedOperator hq hT (R := G.rel) hQ₁ (fun v => B (.inl v))
    (fun v => (hB _).1) (fun v => (hB _).2)
    (fun v => supportProjection_sum_mul (fun v => (hB (.inl v)).1) v) (fun v w h => hR _ _ h) hm
    fun v => hmB _
  have h₂ := mul_le_re_trace_rpow_shortedOperator hq hT (R := H.rel) hQ₂ (fun w => B (.inr w))
    (fun w => (hB _).1) (fun w => (hB _).2)
    (fun w => supportProjection_sum_mul (fun w => (hB (.inr w)).1) w) (fun v w h => hR _ _ h) hm
    fun w => hmB _
  have k₁ := re_trace_rpow_shortedOperator_le hT hQ₁ hQ₁Q₁ hq
  have k₂ := re_trace_rpow_shortedOperator_le hT hQ₂ hQ₂Q₂ hq
  set P₁ := supportProjection (Q₁ * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q₁) with hP₁
  set P₂ := supportProjection (Q₂ * cfc (fun r : ℝ => r ^ (-1 : ℝ)) T * Q₂) with hP₂
  have hM₁ := posSemidef_compression_inv hT hQ₁
  have hM₂ := posSemidef_compression_inv hT hQ₂
  have hP₁₂ : P₁ * P₂ = 0 := supportProjection_mul_supportProjection_eq_zero hM₁.1 hM₂.1 (by
    rw [show ∀ A B C D E F : Matrix (Fin d) (Fin d) ℂ, A * B * C * (D * E * F) =
        A * B * (C * D) * E * F from fun A B C D E F => by simp only [Matrix.mul_assoc], hQ₁₂,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul])
  have hP₂₁ : P₂ * P₁ = 0 := by
    have h := congrArg conjTranspose hP₁₂
    rwa [conjTranspose_mul, show P₂ᴴ = P₂ from isSelfAdjoint_supportProjection _,
      show P₁ᴴ = P₁ from isSelfAdjoint_supportProjection _, conjTranspose_zero] at h
  have hP₁P₁ : P₁ * P₁ = P₁ := supportProjection_mul_self hM₁.1
  have hP₂P₂ : P₂ * P₂ = P₂ := supportProjection_mul_self hM₂.1
  have hPc : (1 - (P₁ + P₂)).PosSemidef := posSemidef_of_isSelfAdjoint_of_idempotent
    (IsSelfAdjoint.sub (IsSelfAdjoint.one _) ((isSelfAdjoint_supportProjection _).add
      (isSelfAdjoint_supportProjection _))) (by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hP₁P₁, hP₂P₂, hP₁₂, hP₂₁, add_zero, zero_add]
        abel)
  have hk := re_trace_mul_nonneg (posSemidef_cfc hT.1 (f := fun r : ℝ => r ^ q) fun k =>
    Real.rpow_nonneg (hT.eigenvalues_pos k).le q) hPc
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, trace_sub, trace_add, Complex.sub_re,
    Complex.add_re, sub_nonneg] at hk
  have hsum : (sInf (powerTraceValues q G.rel) + sInf (powerTraceValues q H.rel)) * m ≤ c * m := by
    rw [hmdef, mul_div_cancel₀ _ hcpos.ne']
    linarith
  exact le_of_mul_le_mul_right hsum hm

theorem le_of_mem_powerTraceValues_prod {q : ℝ} (hq : 0 < q) (G H : Graph) {c : ℝ}
    (hc : c ∈ powerTraceValues q (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2)) :
    sInf (powerTraceValues q G.rel) * sInf (powerTraceValues q H.rel) ≤ c := by
  have hc0 := hc.1
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · have := isEmpty_fin_of_eq_zero hG
    rw [sInf_powerTraceValues_of_isEmpty, zero_mul]
    exact hc0
  rcases Nat.eq_zero_or_pos H.n with hH | hH
  · have := isEmpty_fin_of_eq_zero hH
    rw [sInf_powerTraceValues_of_isEmpty H.rel, mul_zero]
    exact hc0
  have : Nonempty (Fin G.n × Fin H.n) := ⟨(⟨0, hG⟩, ⟨0, hH⟩)⟩
  have hcpos := pos_of_mem_powerTraceValues hc
  obtain ⟨-, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ht := re_trace_rpow_pos hT q
  set t := (cfc (fun r : ℝ => r ^ q) T).trace.re with htdef
  set m := t / c with hmdef
  have hm : 0 < m := div_pos ht hcpos
  have hmB : ∀ x, m ≤ (cfc (fun r : ℝ => r ^ q) (B x)).trace.re := fun x => by
    rw [hmdef, div_le_iff₀ hcpos, mul_comm]
    exact hcB x
  have hS : ∀ v, (∑ y, B (v, y)).PosSemidef := fun v => posSemidef_sum _ fun y _ => (hB _).1
  set Q : Fin G.n → Matrix (Fin d) (Fin d) ℂ := fun v => supportProjection (∑ y, B (v, y))
    with hQdef
  have hQ : ∀ v, IsSelfAdjoint (Q v) := fun v => isSelfAdjoint_supportProjection _
  have hQQ : ∀ v, Q v * Q v = Q v := fun v => supportProjection_mul_self (hS v).1
  have hrow : ∀ v, sInf (powerTraceValues q H.rel) * m ≤
      (cfc (fun r : ℝ => r ^ q) (shortedOperator T (Q v))).trace.re := fun v =>
    mul_le_re_trace_rpow_shortedOperator hq hT (R := H.rel) (hQ v) (fun y => B (v, y))
      (fun y => (hB _).1) (fun y => (hB _).2)
      (fun y => supportProjection_sum_mul (fun y => (hB (v, y)).1) y)
      (fun y z h => hR _ _ fun h' => h h'.2) hm fun y => hmB _
  set θ := sInf (powerTraceValues q H.rel) with hθ
  have hθ0 : 0 ≤ θ := sInf_powerTraceValues_nonneg q H.rel
  rcases hθ0.lt_or_eq with hθpos | hθ0
  swap
  · rw [← hθ0, mul_zero]
    exact hcpos.le
  have hmem : c / θ ∈ powerTraceValues q G.rel := by
    refine mem_powerTraceValues_of_witness (div_nonneg hcpos.le hθpos.le) T
      (fun v => shortedOperator T (Q v)) hT
      (fun v => ⟨posSemidef_shortedOperator hT (hQ v),
        posSemidef_sub_shortedOperator hT (hQ v) (hQQ v)⟩) (fun v w h => ?_) fun v => ?_
    · refine shortedOperator_mul_shortedOperator_eq_zero hT (hQ v) (hQ w)
        (supportProjection_mul_supportProjection_eq_zero (hS v).1 (hS w).1 ?_)
      rw [Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ =>
        hR _ _ fun h' => h h'.1
    · calc t = c / θ * (θ * m) := by
            rw [hmdef]
            field_simp
        _ ≤ c / θ * (cfc (fun r : ℝ => r ^ q) (shortedOperator T (Q v))).trace.re :=
            mul_le_mul_of_nonneg_left (hrow v) (div_nonneg hcpos.le hθpos.le)
  have h := csInf_le (powerTraceValues_bddBelow q G.rel) hmem
  rwa [le_div_iff₀ hθpos] at h

theorem powerTraceValues_subset_of_entanglementAssisted {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {G H : Graph} (h : EntanglementAssisted G H) :
    powerTraceValues q H.rel ⊆ powerTraceValues q G.rel := by
  intro c hc
  obtain ⟨d, hd, W, hW, E, hE, hEs, hEo⟩ := h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases Nat.eq_zero_or_pos H.n with hH | hH
  · have hG : G.n = 0 := by
      by_contra hG'
      have hv := hEs ⟨0, Nat.pos_of_ne_zero hG'⟩
      have := isEmpty_fin_of_eq_zero hH
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hv
      have h0 := re_trace_pos_of_posDef hW
      rw [← hv, trace_zero, Complex.zero_re] at h0
      exact lt_irrefl 0 h0
    have := isEmpty_fin_of_eq_zero hG
    exact powerTraceValues_of_isEmpty _ hc.1
  have : Nonempty (Fin H.n) := ⟨⟨0, hH⟩⟩
  have hcpos := pos_of_mem_powerTraceValues hc
  obtain ⟨hc0, e, T, B, he, hT, hB, hR, hcB⟩ := hc
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have ht := re_trace_rpow_pos hT q
  set t := (cfc (fun r : ℝ => r ^ q) T).trace.re with htdef
  set m := t / c with hmdef
  have hmB : ∀ y, m ≤ (cfc (fun r : ℝ => r ^ q) (B y)).trace.re := fun y => by
    rw [hmdef, div_le_iff₀ hcpos, mul_comm]
    exact hcB y
  refine mem_powerTraceValues_of_witness hc0 (W ⊗ₖ T) (fun v => ∑ y, E v y ⊗ₖ B y)
    (hW.kronecker hT) (fun v => ⟨posSemidef_sum _ fun y _ => (hE v y).kronecker (hB y).1, ?_⟩)
    (fun v w h => ?_) fun v => ?_
  · rw [← hEs v, kronecker_sum_left, ← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun y _ => ?_
    rw [show E v y ⊗ₖ T - E v y ⊗ₖ B y = E v y ⊗ₖ (T - B y) by
      rw [eq_comm, eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel]]
    exact (hE v y).kronecker (hB y).2
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    rw [← mul_kronecker_mul]
    by_cases hyz : H.rel y z
    · rw [hEo v w y z h hyz, zero_kronecker]
    · rw [hR y z hyz, kronecker_zero]
  · rw [cfc_rpow_kronecker hW.posSemidef hT.posSemidef,
      re_trace_kronecker_of_isSelfAdjoint (cfc_predicate _ _) (cfc_predicate _ _)]
    have h2 := le_re_trace_rpow_sum_kronecker (A := E v) (B := B) (hE v)
      (fun y => (hB y).1) hq0 hq1 hmB
    rw [hEs v] at h2
    calc (cfc (fun r : ℝ => r ^ q) W).trace.re * t
        = c * (m * (cfc (fun r : ℝ => r ^ q) W).trace.re) := by
          rw [hmdef]
          field_simp
      _ ≤ c * (cfc (fun r : ℝ => r ^ q) (∑ y, E v y ⊗ₖ B y)).trace.re :=
          mul_le_mul_of_nonneg_left h2 hcpos.le
    exact le_rfl

end B0189

end
