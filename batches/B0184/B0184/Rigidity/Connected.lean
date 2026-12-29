module

public import B0184.Rigidity.Bounds
public import B0184.Extraction.Zero

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Independence

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] {μ : Ω → ℝ}

theorem costEOf_of_indep (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    (h : mutualInfo μ W (fun ω => (X ω, Y ω)) = 0) : costEOf μ X Y W = mutualInfo μ X Y := by
  let v : Fin 3 → Ω → ℕ := ![fun ω => code (W ω), fun ω => code (X ω), fun ω => code (Y ω)]
  have d0 : Determines v {0} W := determines_code fun _ => rfl
  have d1 : Determines v {1} X := determines_code fun _ => rfl
  have d2 : Determines v {2} Y := determines_code fun _ => rfl
  have d12 : Determines v {1, 2} (fun ω => (X ω, Y ω)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  rw [mi_sets hμ.1 d0 d12 {0, 1, 2}] at h
  have n1 := cmi_sets_nonneg hμ v {0} {2} {1} {0, 1} {1, 2} {0, 1, 2}
  have n2 := cmi_sets_nonneg hμ v {0} {1} {2} {0, 2} {1, 2} {0, 1, 2}
  have n3 := cmi_sets_nonneg hμ v {0} {1} ∅ {0} {1} {0, 1}
  have n4 := cmi_sets_nonneg hμ v {0} {2} ∅ {0} {2} {0, 2}
  have e0 : setEntropy μ v ∅ = 0 := by
    have := entropy_sets hμ.1 (f := fun _ : Ω => ()) (v := v) (s := ∅) fun _ _ => by simp
    rw [← this, entropy_const hμ]
  rw [e0] at n3 n4
  simp only [costEOf]
  rw [cmi_sets hμ.1 d1 d2 d0 {0, 1} {0, 2} {0, 1, 2},
    cmi_sets hμ.1 d0 d1 d2 {0, 2} {1, 2} {0, 1, 2},
    cmi_sets hμ.1 d0 d2 d1 {0, 1} {1, 2} {0, 1, 2}, mi_sets hμ.1 d1 d2 {1, 2}]
  linarith

end Independence

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem exists_fullChannel (hP : IsLaw P) (hc : ConnectedSupport P) :
    ∃ (V : Type) (_ : Fintype V) (K : A × B → V → ℝ) (κ : ℝ), FullChannel P K κ := by
  obtain ⟨-, -, ⟨r, hr, -⟩, -⟩ := optimal_auxiliary P hP
  obtain ⟨κ, hd⟩ := channelData_optimal hP hc r hr
  exact ⟨Letter r, inferInstance, optimalChannel r, κ, hd.channel, hd.pos,
    fun z w hz => hd.lower z w hz (optimal_positive hP hc r hr hz w), optimal_cost hP r hr⟩

variable {V : Type} [Fintype V] {K : A × B → V → ℝ} {κ : ℝ}

theorem exists_block (hP : IsLaw P) (h : FullChannel P K κ) (hEq : E P + Tinf P = M P) {ε : ℝ}
    (hε : 0 < ε) : ∃ (m : ℕ) (r : Extension (power P (m + 1))),
      blockGap r K r.C r.D ≤ (m + 1 : ℕ) * ε := by
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (f := fun n : ℕ => rate P (n + 1))
    (lt_add_of_pos_right (Tinf P) (half_pos hε))
  have := nonempty_extension (isLaw_power hP (n + 1))
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  obtain ⟨r, hr⟩ := exists_costT_lt (P := power P (n + 1)) (mul_pos hn1 (half_pos hε))
  refine ⟨n, r, ?_⟩
  have hT : T (power P (n + 1)) < (n + 1 : ℕ) * (Tinf P + ε / 2) := by
    have := hn
    simp only [rate] at this
    rwa [div_lt_iff₀ hn1, mul_comm] at this
  unfold blockGap
  rw [h.optimal, ← Extension.costT_eq]
  have h0 : ((n + 1 : ℕ) : ℝ) * (E P + Tinf P - M P) = 0 := by
    rw [show E P + Tinf P - M P = 0 by linarith, mul_zero]
  linarith

end B0184
