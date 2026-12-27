module

public import B0165.Shape.ThirdShape

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω S₁ S₂ S₃ : Type} [Fintype Ω]

theorem entropy_pair_comm {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S₁) (g : Ω → S₂) :
    entropy μ (fun ω => (f ω, g ω)) = entropy μ (fun ω => (g ω, f ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by
    simp only [Prod.mk.injEq]
    tauto

theorem entropy_triple_rotate {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S₁) (g : Ω → S₂)
    (h : Ω → S₃) :
    entropy μ (fun ω => (h ω, f ω, g ω)) = entropy μ (fun ω => (f ω, g ω, h ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by
    simp only [Prod.mk.injEq]
    tauto

theorem entropy_triple_swap {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S₁) (g : Ω → S₂)
    (h : Ω → S₃) :
    entropy μ (fun ω => (h ω, g ω, f ω)) = entropy μ (fun ω => (f ω, g ω, h ω)) :=
  entropy_congr hμ fun ω ω' _ _ => by
    simp only [Prod.mk.injEq]
    tauto

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}
  {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

omit [Fintype L] [Fintype R] in
theorem entanglement_eq (hμ : IsLaw μ) (W : Ω → S₁) :
    condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X =
      -3 * (entropy μ (fun ω => (X ω, Y ω, W ω)) + entropy μ W / 3 -
        2 / 3 * entropy μ (fun ω => (X ω, W ω)) - 2 / 3 * entropy μ (fun ω => (Y ω, W ω))) +
      2 * entropy μ (fun ω => (X ω, Y ω)) - entropy μ X - entropy μ Y := by
  unfold condMutualInfo
  rw [entropy_pair_comm hμ.1 W Y, entropy_pair_comm hμ.1 W X, entropy_pair_comm hμ.1 Y X,
    entropy_triple_rotate hμ.1 X Y W, entropy_triple_swap hμ.1 X Y W]
  ring

theorem spectral_entanglement (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (W : Ω → S₁) :
    -3 * log (exp (-mutualInfo μ X Y / 3) +
        (singularValue E 1 / singularValue E 0) ^ (2 / 3 : ℝ)) ≤
      condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X ∧
    min (mutualInfo μ X Y) (2 * log (singularValue E 0 / singularValue E 1)) - 3 * log 2 ≤
      condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X := by
  have hN := hE.edgeCount_pos hμ
  have hN1 := edgeCount_of_isBiregular hb
  have hN2 := edgeCount_of_isBiregular' hb
  have hNr : (0 : ℝ) < edgeCount E := by exact_mod_cast hN
  have hm : (0 : ℝ) < Fintype.card L := by
    rcases (Nat.cast_nonneg (Fintype.card L) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, zero_mul] at hN1
      linarith
    · exact h
  have hn : (0 : ℝ) < Fintype.card R := by
    rcases (Nat.cast_nonneg (Fintype.card R) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, zero_mul] at hN2
      linarith
    · exact h
  have hd1 : (0 : ℝ) < d₁ := by
    rcases (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, mul_zero] at hN1
      linarith
    · exact h
  have hd2 : (0 : ℝ) < d₂ := by
    rcases (Nat.cast_nonneg d₂ : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, mul_zero] at hN2
      linarith
    · exact h
  have : Nonempty L := Fintype.card_pos_iff.1 (by exact_mod_cast hm)
  have : Nonempty R := Fintype.card_pos_iff.1 (by exact_mod_cast hn)
  have hd2n : 0 < d₂ := by exact_mod_cast hd2
  set σ₁ := singularValue E 0 with hσ₁
  set σ₂ := singularValue E 1 with hσ₂
  have hσ₁sq : σ₁ ^ 2 = d₁ * d₂ := singularValue_zero_sq hb
  have hσ₁0 : 0 ≤ σ₁ := (gramMap E).singularValues_nonneg 0
  have hσ₂0 : 0 ≤ σ₂ := (gramMap E).singularValues_nonneg 1
  have hσ₁pos : 0 < σ₁ := by
    rcases hσ₁0.eq_or_lt with h | h
    · rw [← h] at hσ₁sq
      nlinarith
    · exact h
  have hX := hE.entropy_fst hμ hb
  have hY := hE.entropy_snd hμ hb
  have hXY := hE.entropy_pair hμ
  have hI : mutualInfo μ X Y = log (Fintype.card L) + log (Fintype.card R) - log (edgeCount E) := by
    rw [mutualInfo, hX, hY, hXY]
  have hT := entanglement_eq (X := X) (Y := Y) hμ W
  have hshape := third_shape_le hb hμ (fun ω hω => hE.edge hμ.1 hω) W
  set I := mutualInfo μ X Y with hIdef
  set e := exp (-I / 3) with hedef
  set r := (σ₂ / σ₁) ^ (2 / 3 : ℝ) with hrdef
  have he : 0 < e := exp_pos _
  have hr : 0 ≤ r := rpow_nonneg (div_nonneg hσ₂0 hσ₁0) _
  have hB : shapeBound E d₂ = σ₁ ^ (2 / 3 : ℝ) * (e + r) := by
    have h1 : σ₁ ^ (2 / 3 : ℝ) * r = σ₂ ^ (2 / 3 : ℝ) := by
      rw [hrdef, div_rpow hσ₂0 hσ₁0, mul_div_cancel₀ _ (rpow_pos_of_pos hσ₁pos _).ne']
    have h2 : σ₁ ^ (2 / 3 : ℝ) * e = d₂ / Fintype.card L * (Fintype.card L : ℝ) ^ (1 / 3 : ℝ) *
        (Fintype.card R : ℝ) ^ (1 / 3 : ℝ) := by
      have hl : log σ₁ = (log d₁ + log d₂) / 2 := by
        have := congrArg log hσ₁sq
        rw [log_pow, log_mul hd1.ne' hd2.ne'] at this
        push_cast at this
        linarith
      have hNm : log (edgeCount E) = log (Fintype.card L) + log d₁ := by
        rw [hN1, log_mul hm.ne' hd1.ne']
      have hNn : log (edgeCount E) = log (Fintype.card R) + log d₂ := by
        rw [hN2, log_mul hn.ne' hd2.ne']
      refine log_injOn_pos (Set.mem_Ioi.2 (mul_pos (rpow_pos_of_pos hσ₁pos _) he))
        (Set.mem_Ioi.2 (mul_pos (mul_pos (div_pos hd2 hm) (rpow_pos_of_pos hm _))
          (rpow_pos_of_pos hn _))) ?_
      rw [log_mul (rpow_pos_of_pos hσ₁pos _).ne' he.ne', log_rpow hσ₁pos, hedef, log_exp,
        log_mul (mul_pos (div_pos hd2 hm) (rpow_pos_of_pos hm _)).ne' (rpow_pos_of_pos hn _).ne',
        log_mul (div_pos hd2 hm).ne' (rpow_pos_of_pos hm _).ne', log_div hd2.ne' hm.ne',
        log_rpow hm, log_rpow hn, hl, hI]
      linarith
    unfold shapeBound
    rw [← h1, ← h2]
    ring
  have hlogB : log (shapeBound E d₂) = 2 / 3 * log σ₁ + log (e + r) := by
    rw [hB, log_mul (rpow_pos_of_pos hσ₁pos _).ne' (by positivity), log_rpow hσ₁pos]
  have hfirst : -3 * log (e + r) ≤
      condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X := by
    rw [hT]
    have hl : 2 * log σ₁ = log d₁ + log d₂ := by
      have := congrArg log hσ₁sq
      rw [log_pow, log_mul hd1.ne' hd2.ne'] at this
      push_cast at this
      linarith
    have hNm : log (edgeCount E) = log (Fintype.card L) + log d₁ := by
      rw [hN1, log_mul hm.ne' hd1.ne']
    have hNn : log (edgeCount E) = log (Fintype.card R) + log d₂ := by
      rw [hN2, log_mul hn.ne' hd2.ne']
    rw [hX, hY, hXY]
    rw [hlogB] at hshape
    linarith
  refine ⟨hfirst, le_trans ?_ hfirst⟩
  have hI0 : 0 ≤ I := mutualInfo_nonneg hμ X Y
  have hl2 : 0 ≤ log 2 := log_nonneg one_le_two
  rcases hσ₂0.eq_or_lt with h0 | h0
  · have hr0 : r = 0 := by
      rw [hrdef, ← h0, zero_div, zero_rpow (by norm_num)]
    rw [hr0, add_zero, hedef, log_exp]
    have := min_le_left I (2 * log (σ₁ / σ₂))
    linarith
  · have hlr : log r = -(2 / 3 * log (σ₁ / σ₂)) := by
      rw [hrdef, log_rpow (div_pos h0 hσ₁pos), log_div h0.ne' hσ₁pos.ne',
        log_div hσ₁pos.ne' h0.ne']
      ring
    have hrpos : 0 < r := rpow_pos_of_pos (div_pos h0 hσ₁pos) _
    rcases le_total e r with her | her
    · have h1 : log (e + r) ≤ log 2 + log r := by
        rw [← log_mul two_ne_zero hrpos.ne']
        exact log_le_log (by positivity) (by linarith)
      have := min_le_right I (2 * log (σ₁ / σ₂))
      linarith
    · have h1 : log (e + r) ≤ log 2 + log e := by
        rw [← log_mul two_ne_zero he.ne']
        exact log_le_log (by positivity) (by linarith)
      rw [hedef, log_exp] at h1
      have := min_le_left I (2 * log (σ₁ / σ₂))
      linarith

theorem spectral_entanglement_bound : SpectralEntanglementBound := by
  intro L R _ _ E d₁ d₂ hb Ω S _ μ X Y W hμ hE
  exact ⟨(spectral_entanglement hb hμ hE W).1, fun _ => (spectral_entanglement hb hμ hE W).2⟩

end

end B0165
