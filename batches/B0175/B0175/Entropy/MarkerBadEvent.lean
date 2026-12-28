module

public import B0175.Entropy.MarkerCylinderLaw

@[expose] public section

namespace B0175

section Bad

variable {p : ℕ} [Fact p.Prime]

theorem card_filter_val_mod_eq_zero_le (j J : ℕ) (hJ : J ≤ j) :
    (Finset.univ.filter fun r : ZMod (p ^ (2 * j)) => r.val % (p ^ 2) ^ J = 0).card ≤
      (p ^ 2) ^ (j - J) := by
  classical
  have hb : 0 < (p ^ 2) ^ J := pow_pos (pow_pos (Fact.out : p.Prime).pos 2) J
  have hpow : p ^ (2 * j) = (p ^ 2) ^ (j - J) * (p ^ 2) ^ J := by
    rw [← pow_add, Nat.sub_add_cancel hJ, ← pow_mul]
  calc (Finset.univ.filter fun r : ZMod (p ^ (2 * j)) => r.val % (p ^ 2) ^ J = 0).card
      ≤ (Finset.range ((p ^ 2) ^ (j - J))).card := by
        refine Finset.card_le_card_of_injOn (fun r => r.val / (p ^ 2) ^ J) (fun r _ => ?_) ?_
        · refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
          rw [Nat.div_lt_iff_lt_mul hb, ← hpow]
          exact ZMod.val_lt r
        · intro r hr r' hr' h
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).2
          apply ZMod.val_injective
          rw [← Nat.div_add_mod r.val ((p ^ 2) ^ J), ← Nat.div_add_mod r'.val ((p ^ 2) ^ J), h1,
            h2]
          simp only at h
          rw [h]
    _ = (p ^ 2) ^ (j - J) := Finset.card_range _

variable {Γ : Type*} [Group Γ] {M : Subgroup Γ} (ψ : M →* Multiplicative ℤ) (N : Subgroup Γ)
  (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ} (L : Λ → MarkerClass p → Subgroup Γ)
  (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)) (J : ℕ)

omit [Fintype Λ] in
theorem linePhase_eq_data [N.Normal]
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    {W : Finset Γ} (e : MarkerRandomness M N j L C J) (v : Γ ⧸ N) (w : W) :
    linePhase ψ N j e.1 ((w : Γ)⁻¹ • v) =
      (microData M N j L C J (W := W) v e + microOffset ψ N j J v).1 (blockOf M w) +
        psiResidue ψ j (cosetOffset M w) := by
  rw [inv_smul_eq_cosetOffset M N (w : Γ) v, linePhase_inv_smul hψN]
  rfl

open Classical in
theorem card_filter_not_goodData_le [N.Normal] [Fintype (MarkerRandomness M N j L C J)]
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0) (hJ : J ≤ j)
    {W : Finset Γ} (v : Γ ⧸ N) :
    ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        ¬ goodData ψ j J (microData M N j L C J (W := W) v e + microOffset ψ N j J v)).card :
          ℝ) ≤ W.card * (Fintype.card (MarkerRandomness M N j L C J) : ℝ) / (p ^ 2) ^ J := by
  classical
  have hsub : (Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
      ¬ goodData ψ j J (microData M N j L C J (W := W) v e + microOffset ψ N j J v)) ⊆
      (Finset.univ : Finset W).biUnion fun w =>
        Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        (linePhase ψ N j e.1 ((w : Γ)⁻¹ • v)).val % (p ^ 2) ^ J = 0 := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    unfold goodData at he'
    push Not at he'
    obtain ⟨w, hw⟩ := he'
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩
    rw [linePhase_eq_data ψ N j L C J hψN e v w]
    exact hw
  have hw : ∀ w : W, ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
      (linePhase ψ N j e.1 ((w : Γ)⁻¹ • v)).val % (p ^ 2) ^ J = 0).card : ℝ) ≤
        (Fintype.card (MarkerRandomness M N j L C J) : ℝ) / (p ^ 2) ^ J := by
    intro w
    set u := (w : Γ)⁻¹ • v
    let τ : MarkerRandomness M N j L C J →+ ZMod (p ^ (2 * j)) :=
      (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (2 * j))) (Quotient.mk _ u)).comp
        (AddMonoidHom.fst _ _)
    have himage : Finset.univ.image τ = Finset.univ := by
      refine Finset.eq_univ_of_forall fun r => Finset.mem_image.mpr ⟨(fun _ => r, 0),
        Finset.mem_univ _, rfl⟩
    have hb : psiResidue ψ j (orbitElement (L := M) u) ∈ Finset.univ.image τ := by
      rw [himage]
      exact Finset.mem_univ _
    have h := card_filter_add_mem_mul_card_image τ hb
      (Finset.univ.filter fun r : ZMod (p ^ (2 * j)) => r.val % (p ^ 2) ^ J = 0)
    rw [himage, Finset.inter_univ, Finset.card_univ, ZMod.card] at h
    have e1 : (Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        (linePhase ψ N j e.1 u).val % (p ^ 2) ^ J = 0) =
        Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
          τ e + psiResidue ψ j (orbitElement (L := M) u) ∈
          Finset.univ.filter fun r : ZMod (p ^ (2 * j)) => r.val % (p ^ 2) ^ J = 0 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [e1]
    have hc := card_filter_val_mod_eq_zero_le (p := p) j J hJ
    have hpow : ((p ^ (2 * j) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ (j - J) * ((p : ℝ) ^ 2) ^ J := by
      rw [← pow_add, Nat.sub_add_cancel hJ, ← pow_mul]
      push_cast
      ring
    have hpos : (0 : ℝ) < ((p : ℝ) ^ 2) ^ J := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have hpos' : (0 : ℝ) < ((p : ℝ) ^ 2) ^ (j - J) := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have hc' : ((Finset.univ.filter fun r : ZMod (p ^ (2 * j)) =>
        r.val % (p ^ 2) ^ J = 0).card : ℝ) ≤ ((p : ℝ) ^ 2) ^ (j - J) := by
      exact_mod_cast hc
    rw [hpow] at h
    rw [le_div_iff₀ hpos]
    have h2 := mul_le_mul_of_nonneg_left hc'
      (Nat.cast_nonneg (Fintype.card (MarkerRandomness M N j L C J)))
    have h3 : (((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
          τ e + psiResidue ψ j (orbitElement (L := M) u) ∈
          Finset.univ.filter fun r : ZMod (p ^ (2 * j)) => r.val % (p ^ 2) ^ J = 0).card : ℝ) *
            ((p : ℝ) ^ 2) ^ J) * ((p : ℝ) ^ 2) ^ (j - J) ≤
        (Fintype.card (MarkerRandomness M N j L C J) : ℝ) * ((p : ℝ) ^ 2) ^ (j - J) := by
      calc _ = _ := by rw [mul_assoc, mul_comm (((p : ℝ) ^ 2) ^ J)]
        _ = _ := h
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right h3 hpos'
  calc _ ≤ ((Finset.univ.biUnion fun w : W =>
        Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        (linePhase ψ N j e.1 ((w : Γ)⁻¹ • v)).val % (p ^ 2) ^ J = 0).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ w : W, ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        (linePhase ψ N j e.1 ((w : Γ)⁻¹ • v)).val % (p ^ 2) ^ J = 0).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _w : W, (Fintype.card (MarkerRandomness M N j L C J) : ℝ) / (p ^ 2) ^ J :=
        Finset.sum_le_sum fun w _ => hw w
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_assoc]

end Bad

end B0175
